// Verify the ordered k=1 representations on n = 1 (mod 4).
// Build: c++ -O3 -std=c++17 search.cpp -o search
#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using u64 = std::uint64_t;

u64 isqrt(u64 n) {
    u64 r = static_cast<u64>(std::sqrt(static_cast<double>(n)));
    while ((r + 1) * (r + 1) <= n) ++r;
    while (r * r > n) --r;
    return r;
}

class TwoSquares {
public:
    explicit TwoSquares(u64 limit) : bits(limit / 64 + 2) {
        for (u64 x = 0; 2 * x * x <= limit; ++x) {
            for (u64 y = x; x * x + y * y <= limit; ++y) {
                const u64 s = x * x + y * y;
                bits[s / 64] |= u64{1} << (s % 64);
            }
        }
    }

    // Return membership for the 64 consecutive integers starting at s.
    u64 window(u64 s) const {
        const auto shift = s % 64;
        const auto i = s / 64;
        if (shift == 0) return bits[i];
        return (bits[i] >> shift) | (bits[i + 1] << (64 - shift));
    }

private:
    std::vector<u64> bits;
};

// Exact fallback, including cases where order must be checked individually.
bool has_k1(u64 n) {
    for (u64 z = 1; 4 + z * z <= n; z += 2) {
        const u64 s = (n - 4 - z * z) / 4;
        if (s > 2 * z * z) continue;
        for (u64 x = 0; 2 * x * x <= s; ++x) {
            const u64 rest = s - x * x;
            const u64 y = isqrt(rest);
            if (y <= z && y * y == rest) return true;
        }
    }
    return false;
}

bool has_k0(u64 n) {
    u64 m = n - 1;
    if (m == 0) return true;
    while (m % 4 == 0) m /= 4;
    return m % 8 != 7;
}

int main(int argc, char** argv) {
    u64 bound = 0;
    const std::string_view arg = argc == 2 ? argv[1] : "";
    const auto parsed = std::from_chars(arg.data(), arg.data() + arg.size(), bound);
    if (parsed.ec != std::errc{} || parsed.ptr != arg.data() + arg.size() ||
        bound < 1 || bound > 1'000'000'000'000ULL) {
        std::cerr << "usage: search BOUND (1 through 1000000000000 inclusive)\n";
        return 2;
    }
    const u64 last = (bound - 1) / 4;
    const u64 limit = std::min(last, 128 * isqrt(bound) + 64);
    const TwoSquares sums(limit);
    std::vector<u64> misses;
    u64 fallbacks = 0;
    u64 top = 0;
    for (u64 first = 0; first <= last; first += 64) {
        // With n=4h+1, z=2j+1, the required sum is h-(1+j(j+1)).
        while (1 + (top + 1) * (top + 2) <= first) ++top;
        const u64 width = std::min<u64>(64, last - first + 1);
        u64 unresolved = width == 64 ? ~u64{0} : (u64{1} << width) - 1;
        for (u64 j = top; unresolved != 0 && first > 0; --j) {
            const u64 offset = first - (1 + j * (j + 1));
            const u64 z = 2 * j + 1;
            // All marked pairs have y <= sqrt(s) <= z. Decreasing j only
            // increases s and decreases z, so subsequent windows also fail this test.
            if (offset + width - 1 > std::min(limit, z * z)) break;
            unresolved &= ~sums.window(offset);
            if (j == 0) break;
        }
        while (unresolved != 0) {
            const unsigned bit = __builtin_ctzll(unresolved);
            const u64 n = 4 * (first + bit) + 1;
            ++fallbacks;
            if (!has_k1(n)) misses.push_back(n);
            unresolved &= unresolved - 1;
        }
    }
    std::cout << "inclusive upper bound " << bound << "\ninputs congruent to 1 mod 4 checked "
              << last + 1 << "\nexact fallback calls " << fallbacks << "\nk=1 exceptions";
    for (auto n : misses) std::cout << ' ' << n;
    std::cout << "\nodd inputs missing both k=0 and k=1";
    for (auto n : misses) if (!has_k0(n)) std::cout << ' ' << n;
    std::cout << '\n';
}
