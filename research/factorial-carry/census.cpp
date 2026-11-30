// Enumerate the factorial-base stages of OEIS A279732, including every zero.
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using UInt = std::uint64_t;

UInt triangle(UInt b) { return b * (b + 1) / 2; }
UInt triangular_root(UInt x) {
    UInt b = static_cast<UInt>((std::sqrt(8.0L * x + 1) - 1) / 2);
    while (triangle(b) > x) --b;
    while (triangle(b + 1) <= x) ++b;
    return b;
}
struct LowerBlocks { UInt positive_terms = 0, cost = 0, depth = 0; };

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const UInt limit = std::stoull(argv[1]);
    if (limit > 1000000000ULL) return 2;
    std::vector<LowerBlocks> lower(triangular_root(limit) + 1);
    for (UInt x = 1; x < lower.size(); ++x) {
        const UInt b = triangular_root(x);
        const auto tail = lower[x - triangle(b)];
        lower[x] = {b + tail.positive_terms,
                    b + tail.cost + tail.positive_terms, 1 + tail.depth};
    }
    UInt r = 0, n = 0, h = 0;
    std::cout << "stage,factorial_index,partial_sum_index\n";
    for (UInt j = 1; j <= limit; ++j) {
        const auto block = lower.at(r);
        if (triangle(block.depth) + block.cost > j) return 1;
        const UInt budget = j - block.cost;
        while (triangle(h + 1) <= budget) ++h;
        while (triangle(h) > budget) --h;
        r = budget - triangle(h);
        n += h + block.positive_terms;
        if (r == 0) std::cout << j << ',' << j + 1 << ',' << n << '\n';
    }
}
