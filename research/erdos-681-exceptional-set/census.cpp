// Enumerate A389680 exactly using its covering intervals. Pass a positive limit
// up to 10^12. The segmented sieve stores only odd candidates and prime factors.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

using UInt = std::uint64_t;

UInt isqrt(UInt x) {
    UInt r = static_cast<UInt>(std::sqrt(static_cast<long double>(x)));
    while ((r + 1) * (r + 1) <= x) ++r;
    while (r * r > x) --r;
    return r;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const UInt limit = std::stoull(argv[1]);
    if (limit < 1 || limit > 1000000000000ULL) return 2;
    UInt cut = 2;
    while (cut * cut * cut * cut - cut < limit) ++cut;
    const UInt top = limit + cut;
    const UInt root = isqrt(top);
    std::vector<bool> composite(root + 1);
    std::vector<unsigned> primes;
    for (UInt p = 3; p <= root; p += 2) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (UInt j = p * p; j <= root; j += 2 * p) composite[j] = true;
    }
    std::vector<unsigned> radius(root + 1);
    for (auto p : primes) radius[p] = isqrt(p - 1);
    constexpr UInt block = 1u << 19;
    std::vector<unsigned> spf(block / 2);
    std::vector<UInt> cuts;
    for (UInt x = 1; x <= limit; x *= 10) cuts.push_back(x);
    if (cuts.back() != limit) cuts.push_back(limit);
    std::vector<UInt> counts(cuts.size()), largest(cuts.size());
    UInt earliest = std::numeric_limits<UInt>::max();
    // Each composite m with least prime p covers precisely [m-floor(sqrt(p-1)),m-2].
    // When processing m=n+2 all previously processed intervals end at or above n.
    for (UInt b = top / block + 1; b-- > 0;) {
        const UInt lo = b * block;
        const UInt hi = std::min(top, lo + block - 1);
        std::fill(spf.begin(), spf.end(), 0);
        for (auto p : primes) {
            if (UInt(p) * p > hi) break;
            UInt first = std::max(UInt(p) * p, ((lo + p - 1) / p) * p);
            if (first % 2 == 0) first += p;
            for (UInt j = first; j <= hi; j += 2 * p) {
                auto& least = spf[(j - lo) / 2];
                if (least == 0) least = p;
            }
        }
        for (UInt m = hi + 1; m-- > std::max(lo, UInt(3));) {
            if (m % 2) {
                auto p = spf[(m - lo) / 2];
                if (p >= 5) earliest = std::min(earliest, m - radius[p]);
            }
            const UInt n = m - 2;
            if (n > limit || earliest <= n) continue;
            const auto i = std::lower_bound(cuts.begin(), cuts.end(), n) - cuts.begin();
            if (counts[i]++ == 0) largest[i] = n;
        }
    }
    std::cout << "limit,count,last_exception\n";
    UInt count = 0, last = 0;
    for (std::size_t i = 0; i < cuts.size(); ++i) {
        count += counts[i];
        last = std::max(last, largest[i]);
        std::cout << cuts[i] << ',' << count << ',' << last << '\n';
    }
}
