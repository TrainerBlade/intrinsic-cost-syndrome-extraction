// Exclude three layers using only the checks incident on a left strip.
// c++ -std=c++17 -O3 verify_strips.cpp -o strips && ./strips
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask = unsigned;
int weight(Mask a) { return __builtin_popcount(a); }

int rank_on(const vector<Mask>& rows, Mask region) {
    Mask pivot[32] = {};
    int rank = 0;
    for (Mask v : rows) {
        v &= region;
        while (v) {
            int i = __builtin_ctz(v);
            if (!pivot[i]) { pivot[i] = v; ++rank; break; }
            v ^= pivot[i];
        }
    }
    return rank;
}

// A triple of single-bit masks. Zero denotes an idle check.
struct Triple {
    Mask f, m, l;
    int extra(Mask a, Mask b) const {
        if (!m) return f && l && (bool(f & a) != bool(l & b));
        int ones = bool(f & a) + bool(m & a) + bool(m & b) + bool(l & b);
        return min(ones, 2 + bool(f) + bool(l) - ones) - bool(m & (a ^ b));
    }
};
struct Test { Mask a, b; int need; };
struct Choice { Triple t; vector<unsigned char> loss; };
struct Search {
    vector<vector<Choice>> domains;
    vector<Test> tests;
    vector<int> room;
    vector<int> order;
    vector<const Choice*> path;
    vector<uint64_t> visited;

    // room = sum of separate maxima minus need. A choice spends the
    // difference between that check's maximum and its actual contribution.
    bool extend(size_t j, Mask f, Mask m, Mask l) {
        ++visited[j];
        if (j == domains.size()) return true;
        for (const auto& choice : domains[j]) {
            auto t = choice.t;
            if ((t.f & f) || (t.m & m) || (t.l & l)) continue;
            path[j] = &choice;
            size_t i = 0;
            for (; i < order.size(); ++i) {
                int k = order[i], rest = room[k];
                for (size_t u = 0; u <= j && rest >= 0; ++u) rest -= path[u]->loss[k];
                if (rest < 0) {
                    swap(order[i],order[i/2]);  // try this cut earlier next time
                    break;
                }
            }
            if (i == order.size() && extend(j+1,f|t.f,m|t.m,l|t.l)) return true;
        }
        return false;
    }
    void run(int h, int s, int width, bool control = false) {
        const int b = h == 3 ? 3 : 2;
        const int n = b*h;
        const Mask whole = (1u << n) - 1;
        vector<Mask> xrows, zrows;
        // The strip has b columns. We represent one more data column, if
        // present, solely to distinguish collisions just outside the strip.
        for (int col = -1; col < b; ++col) {
            for (int row = -1; row < h; ++row) {
                bool x = (row + col + s + 2) % 2;
                bool side = col < 0 || col == width-1;
                bool end = row < 0 || row == h-1;
                if ((side && x) || (end && !x)) continue;
                vector<Mask> neighbors{0};
                Mask support = 0;
                for (int c : {col,col+1}) for (int r : {row,row+1}) {
                    if (c < 0 || c >= width || r < 0 || r >= h) continue;
                    Mask bit = 1u << (c*h+r);
                    neighbors.push_back(bit);
                    support |= bit;
                }
                auto& rows = x ? xrows : zrows;
                rows.push_back(support & whole);
                rows.push_back((support & whole) << n);
                domains.emplace_back();
                for (Mask f : neighbors) for (Mask m : neighbors) for (Mask l : neighbors)
                    domains.back().push_back({{f,m,l},{}});
            }
        }
        Mask row = 0;
        for (int c = 0; c < b; ++c) row |= 1u << (c*h);
        zrows.push_back(row | (row << n));
        if (b == width) {
            Mask col = (1u << h)-1;
            xrows.push_back(col | (col << n));
        }
        // Entropy from restricted stabilizer ranks on the selected legs.
        for (Mask a = 0; a <= whole; ++a) for (Mask d = 0; d <= whole; ++d) {
            if (weight(d) > (control ? 0 : (h == 3 ? 2 : 1))) continue;
            Mask out = a ^ d, selected = a | (out << n);
            int demand = rank_on(xrows,selected) + rank_on(zrows,selected)
                       - weight(selected) - weight(d);
            if (demand > 0) tests.push_back({a,out,demand});
        }
        for (size_t k = 0; k < tests.size(); ++k) {
            auto t = tests[k];
            int slack = -t.need;
            for (auto& domain : domains) {
                int best = 0;
                for (auto& v : domain) best = max(best,v.t.extra(t.a,t.b));
                slack += best;
                for (auto& v : domain) v.loss.push_back(best-v.t.extra(t.a,t.b));
            }
            room.push_back(slack);
            order.push_back(k);
        }
        path.resize(domains.size());
        visited.resize(domains.size()+1);
        cout << "h=" << h << " s=" << s << " w" << (width==b ? "=" : ">=") << width
             << " tests=" << tests.size() << " checks=" << domains.size() << endl;
        bool found = extend(0,0,0,0);
        if (found != control) throw runtime_error("unexpected feasibility");
        cout << (control ? "equal-set control survives: " : "excluded: ");
        for (auto v : visited) cout << v << ' ';
        cout << endl;
    }
};
int main() {
    Search{}.run(3,0,3,true);  // equal input and output sets alone must allow a schedule
    for (int s : {0,1}) {
        Search{}.run(3,s,3);
        Search{}.run(3,s,4);
    }
    for (int s : {0,1}) Search{}.run(4,s,4);
}
