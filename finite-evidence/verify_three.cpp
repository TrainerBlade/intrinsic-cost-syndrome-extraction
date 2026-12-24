// Exhaustive temporal tensor-cut obstruction for the 17-site rotated patch.
// Build with a C++17 compiler, e.g. c++ -O3 -std=c++17 verify_three.cpp -o verify_three.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
constexpr int idle = 9;
using Matching = std::array<int, 8>;
// Zero-indexed row-major coordinates.  Bit q indicates contact with data q.
constexpr Matching support = {3, 27, 54, 36, 72, 216, 432, 384};
constexpr int terminal_bits = 18;
constexpr int full = (1 << terminal_bits) - 1;
using Count = std::uint64_t;

void extend(Matching& current, int a, int used, std::vector<Matching>& matchings) {
    if (a == 8) {
        for (int b = 0; b < 8; ++b) {
            if (current[b] == idle && (support[b] & ~used)) return;
        }
        matchings.push_back(current);
        return;
    }
    for (int q = 0; q <= idle; ++q) {
        if (q != idle && !(support[a] & ~used & (1 << q))) continue;
        current[a] = q;
        extend(current, a + 1, used | (1 << q), matchings);
    }
}

// The Choi vector has the X and Z checks on each copy, plus the two
// logical Bell checks. Their binary supports separate into two CSS sectors.
int rank_on(std::array<int, 4> checks, int logical, int mask) {
    std::array<int, terminal_bits> pivots{};
    int rank = 0;
    auto insert = [&](int row) {
        row &= mask;
        for (int col = 0; col < terminal_bits && row; ++col) {
            if (!(row & (1 << col))) continue;
            if (pivots[col] == 0) {
                pivots[col] = row;
                ++rank;
                return;
            }
            row ^= pivots[col];
        }
    };
    for (int check : checks) {
        insert(check);
        insert(check << 9);
    }
    insert(logical | (logical << 9));
    return rank;
}

int weight(int bits) {
    int result = 0;
    for (; bits; bits &= bits - 1) ++result;
    return result;
}

int entropy(int inputs, int outputs) {
    const int complement = full ^ (inputs | (outputs << 9));
    const int rx = rank_on({3, 54, 216, 384}, 73, complement);
    const int rz = rank_on({27, 36, 72, 432}, 7, complement);
    return rx + rz + weight(inputs) + weight(outputs) - terminal_bits;
}

int bit(int mask, int q) {
    return (mask >> q) & 1;  // mask has no bit 9
}

int extra(int x, int y, int first, int middle, int last) {
    if (middle == idle) {
        if (first == idle || last == idle) return 0;
        return bit(x, first) ^ bit(y, last);
    }
    int ones = bit(x, middle) + bit(y, middle) + bit(x, first) + bit(y, last);
    int degree = 2 + (first != idle) + (last != idle);
    return std::min(ones, degree - ones) - (bit(x, middle) ^ bit(y, middle));
}

struct Cut {
    int need;
    std::array<unsigned char, 1000> cost{};
};

Cut make_cut(int x, int y) {
    // The bare data paths cost one unit per mismatched terminal pair.
    // A middle contact replaces that contribution by its star minimum.
    Cut cut{entropy(x, y) - weight(x ^ y)};
    for (int id = 0; id < 1000; ++id)
        cut.cost[id] = extra(x, y, id / 100, id / 10 % 10, id % 10);
    return cut;
}

void hardest_first(std::vector<Cut>& cuts) {
    std::stable_sort(cuts.begin(), cuts.end(), [](const Cut& x, const Cut& y) {
        return x.need > y.need;
    });
}

bool survives(const Matching& codes, const std::vector<Cut>& cuts) {
    for (const auto& cut : cuts) {
        int total = 0;
        for (int triple : codes) total += cut.cost[triple];
        if (total < cut.need) return false;
    }
    return true;
}
}

int main() {
    Matching current{};
    std::vector<Matching> matchings;
    extend(current, 0, 0, matchings);
    std::vector<Cut> equal, unequal, small;
    // The complement of each equal mask fixes the same partition.
    for (int x = 1; x < 256; ++x) equal.push_back(make_cut(x, x));
    for (int x = 0; x < 512; ++x) {
        if (weight(x) != 4) continue;
        for (int flip = 0; flip < 9; ++flip) {
            int y = x | (1 << flip);
            if (x != y) unequal.push_back(make_cut(x, y));
        }
    }
    hardest_first(equal);
    hardest_first(unequal);
    // An alternative short list after the equal-mask controls.
    constexpr std::array<std::array<int, 2>, 8> pairs = {{
        {456, 457}, {432, 436}, {420, 484}, {216, 472},
        {75, 79}, {54, 55}, {39, 295}, {27, 91}
    }};
    for (const auto& [x, y] : pairs) {
        if (entropy(x, y) != 4 || weight(x ^ y) != 1) return 1;
        small.push_back(make_cut(x, y));
    }

    Count tested = 0, passed_equal = 0, symmetric = 0, passed_both = 0, passed_unequal = 0;
    for (const auto& first : matchings) {
        for (const auto& middle : matchings) {
            for (const auto& last : matchings) {
                ++tested;
                Matching codes;
                for (int a = 0; a < 8; ++a)
                    codes[a] = 100 * first[a] + 10 * middle[a] + last[a];
                if (survives(codes, unequal)) ++passed_unequal;
                if (!survives(codes, equal)) continue;
                ++passed_equal;
                if (first == last) ++symmetric;
                if (survives(codes, small)) ++passed_both;
            }
        }
    }
    std::cout << matchings.size() << " maximal matchings, " << tested << " ordered triples\n"
              << equal.size() << " equal cuts: " << passed_equal << " survivors, "
              << symmetric << " fixed by time reversal\n"
              << "Equal cuts and eight extra cuts: " << passed_both << " survivors\n"
              << unequal.size() << " unequal cuts alone: " << passed_unequal << " survivors\n";
    const bool verified = matchings.size() == 361 && tested == 47045881 &&
        equal.size() == 255 && passed_equal == 104 && symmetric == 0 &&
        passed_both == 0 && unequal.size() == 630 && passed_unequal == 0;
    return verified ? 0 : 1;
}
