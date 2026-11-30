// Recompute the alternating greedy table using only integer divisors and ratios.
// Usage: census LIMIT [published-prefix]. Every reported target is at most LIMIT.
#include <algorithm>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Axis {
    explicit Axis(int limit) : contains(limit + 1), multiples(limit + 1) {}
    std::vector<unsigned char> contains;
    std::vector<std::vector<int>> multiples;
    std::vector<int> entries;

    void append(int value, const std::vector<int>& divisors) {
        entries.push_back(value);
        contains[value] = 1;
        for (int d : divisors) multiples[d].push_back(value / d);
    }
};

// A collision m*b_low = a_old*b_high requires a_old<m. Cancelling the
// ratio gives m=g*u, a_old=g*v, b_low=d*v, b_high=d*u, with v<u.
bool blocked(int m, const Axis& side, const Axis& other, const std::vector<int>& divisors) {
    for (int u : divisors) {
        if (u == 1 || other.multiples[u].empty()) continue;
        int g = m / u;
        const auto& rows = side.multiples[g];
        if (rows.empty()) continue;
        for (int d : other.multiples[u]) {
            const auto& cols = other.multiples[d];
            if (rows.size() <= cols.size()) {
                for (int v : rows) {
                    if (v >= u) break;
                    if (other.contains[d*v]) return true;
                }
            } else {
                for (int v : cols) {
                    if (v >= u) break;
                    if (side.contains[g*v]) return true;
                }
            }
        }
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) return 2;
    const int limit = std::stoi(argv[1]);
    if (limit < 2 || limit > 5000000) return 2;
    // Once one axis would pass the limit, stop. The smaller frontier is a
    // rigorous coverage window, and the opposite side never needs a larger value.
    std::vector<std::vector<int>> divisors(limit+1);
    for (int d=1; d<=limit; ++d)
        for (int v=d; v<=limit; v+=d) divisors[v].push_back(d);
    Axis row(limit), col(limit);
    row.append(1,divisors[1]);
    col.append(1,divisors[1]);
    bool turn_row = true;
    while (true) {
        Axis& side = turn_row ? row : col;
        const Axis& other = turn_row ? col : row;
        int m = side.entries.back()+1;
        while (m <= limit && blocked(m,side,other,divisors[m])) ++m;
        if (m > limit) break;
        side.append(m,divisors[m]);
        turn_row = !turn_row;
    }
    if (argc == 3) {
        std::ifstream file(argv[2]);
        if (!file) return 2;
        int i,value,count=0;
        while (file >> i >> value) {
            if (i != ++count || (i%2?row:col).entries.at((i-1)/2) != value)
                throw std::runtime_error("published prefix differs");
        }
        std::cout << "matched " << count << " published terms\n";
    }
    int frontier = std::min(row.entries.back(),col.entries.back());
    std::vector<unsigned char> seen(frontier+1);
    for (int a : row.entries)
        for (int b : col.entries) {
            if (b > frontier/a) break;
            if (++seen[a*b] != 1) throw std::runtime_error("repeated product");
        }
    for (int m=1; m<=frontier; ++m)
        if (!seen[m]) { std::cout << "unrepresented " << m << '\n'; return 1; }
    std::cout << row.entries.size() << " rows ending at " << row.entries.back() << ", "
              << col.entries.size() << " columns ending at " << col.entries.back()
              << "; all products 1.." << frontier << " occur exactly once\n";
    for (int p : {2,3,5,7}) {
        const int radix = p==2 ? 3 : 2;
        const Axis& digit = (p==2 || p==7) ? row : col;
        const Axis& plain = (p==2 || p==7) ? col : row;
        auto residue = [=](int x) {
            int e=0;
            while (x%p==0) {++e; x/=p;}
            return e%radix;
        };
        for (int x : plain.entries)
            if (residue(x)) throw std::runtime_error("unexpected digit on other axis");
        for (int x : digit.entries) {
            int base=x;
            for (int i=0; i<residue(x); ++i) base/=p;
            for (int i=0; i<radix && base<=digit.entries.back(); ++i) {
                if (!digit.contains[base]) throw std::runtime_error("incomplete digit block");
                base*=p;
            }
        }
        std::cout << "digit test passed at prime " << p << '\n';
    }
}
