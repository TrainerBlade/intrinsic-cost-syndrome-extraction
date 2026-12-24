// Minimum logical weight for the CSS matrices supplied by check_distances.py.
// Read binary rows H (opposite type) and S (same type) in qubit order.
// An X or Z logical operator has support in ker(H) outside the span of S.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
using Word = bitset<300>;
using Syndrome = array<uint64_t, 3>;

struct Test {
    int n = 0;
    array<int, 3> degree{};
    int max_weight = 0;
    uint64_t nodes = 0;
    array<Word, 300> pivots{};
    array<Syndrome, 300> column{};
    vector<vector<int>> support;
    Word path;

    bool in_span(Word v, bool add = false) {
        for (int j = n - 1; j >= 0; --j)
            if (v[j]) {
                if (pivots[j].none()) {
                    if (add)
                        pivots[j] = v;
                    return false;
                }
                v ^= pivots[j];
            }
        return true;
    }
    bool visit(Syndrome s, Word free, int remaining) {
        ++nodes;
        // Each remaining qubit can flip at most degree[i] checks in word i.
        int first = -1, peak = 0, total = 0;
        for (int i = 0; i < 3; i++) {
            int count = __builtin_popcountll(s[i]);
            total += count;
            if (count > remaining * degree[i])
                return false;
            if (count > peak) {
                peak = count;
                first = 64 * i + __builtin_ctzll(s[i]);
            }
        }
        if (total > remaining * max_weight)
            return false;
        // A minimum logical support cannot contain a nonempty stabilizer.
        if (first < 0)
            return !in_span(path);
        // Branch on the first still available qubit of a completion in this row.
        // Exclude earlier siblings from the later branches to avoid duplicates.
        for (int q : support[first])
            if (free[q]) {
                free.reset(q);
                path.set(q);
                auto t = s;
                for (int i = 0; i < 3; i++)
                    t[i] ^= column[q][i];
                if (visit(t, free, remaining - 1))
                    return true;
                path.reset(q);
            }
        return false;
    }
    bool run(int radius, const vector<int> &roots) {
        nodes = 0;
        if (radius < 1)
            return false;
        Word free;
        free.set();
        for (int q : roots) {
            free.reset(q);
            path.set(q);
            if (visit(column[q], free, radius - 1))
                return true;
            path.reset(q);
        }
        return false;
    }
};

int main() {
    string name;
    while (cin >> name) {
        Test test;
        int h, m, r, d;
        cin >> test.n >> h >> m >> r >> d;
        if (!cin || test.n > 300 || h > 192 || h < 1 || m < 1 || r < 1 || d <= 0 || test.n < d ||
            r > test.n)
            return 2;
        vector<int> roots(r);
        for (int &q : roots)
            if (!(cin >> q) || q < 0 || q >= test.n)
                return 2;
        test.support.resize(h);
        vector<int> weight(test.n);

        for (int i = 0; i < h + m; i++) {
            string bits;
            if (!(cin >> bits) || bits.size() != size_t(test.n) ||
                bits.find_first_not_of("01") != string::npos)
                return 3;
            Word row;
            for (int j = 0; j < test.n; j++)
                if (bits[j] == '1') {
                    row.set(j);
                    if (i < h) {
                        test.column[j][i / 64] |= uint64_t(1) << (i % 64);
                        test.support[i].push_back(j);
                        test.max_weight = max(test.max_weight, ++weight[j]);
                        test.degree[i / 64] =
                            max(test.degree[i / 64], __builtin_popcountll(test.column[j][i / 64]));
                    }
                }
            if (i >= h)
                test.in_span(row, true);
        }
        cout << name << flush;
        bool below = test.run(d - 1, roots);
        cout << "  nodes through weight " << d - 1 << ": " << test.nodes << flush;
        if (below)
            cerr << "Found a logical operator below the claimed distance.\n";
        if (!below && !test.run(d, roots))
            return 4;
        cout << "  witness of weight " << test.path.count() << "  support";
        for (int j = 0; j < test.n; j++)
            if (test.path[j])
                cout << " " << j;
        cout << endl;
        if (below || test.path.count() != size_t(d))
            return 5;
    }
}
