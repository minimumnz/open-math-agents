#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>
// Enumerate least witnesses for OEIS A333457. The exhaustion and pruning
// arguments are in the accompanying README.
using UInt = std::uint64_t;
using KernelCount = std::pair<UInt, unsigned>;
static std::array<unsigned, 10000> digit{};
unsigned sum(UInt x) {
    unsigned s = 0;
    while (x) {
        s += digit[x % 10000];
        x /= 10000;
    }
    return s;
}
// Enumerate the LCMs of subsets, discarding only values above the bound.
std::vector<UInt> closure(std::vector<UInt> atoms, UInt limit) {
    std::vector<UInt> values{1};
    std::unordered_set<UInt> seen{1};
    for (UInt a : atoms) {
        auto size = values.size();
        for (size_t i = 0; i < size; ++i) {
            UInt v = values[i], factor = a / std::gcd(v, a);
            if (v <= limit / factor && seen.insert(v * factor).second) {
                values.push_back(v * factor);
            }
        }
    }
    std::sort(values.begin(), values.end());
    return values;
}
struct Hit {
    unsigned prime_index, count;
};
struct Search {
    UInt limit;
    unsigned target;
    std::vector<UInt> primes;
    std::vector<std::vector<unsigned>> eligible;
    std::vector<unsigned> prefix_max;
    std::array<UInt, 256> first{};
    void record(UInt k, unsigned count) {
        if (count >= first.size()) {
            std::abort();
        }
        if (count >= target && (!first[count] || k < first[count])) {
            first[count] = k;
        }
    }
    // Choose increasing, distinct large prime quotients. All their eligible
    // cofactors divide the fixed smooth kernel, so their counts add.
    void select(UInt k, unsigned count, size_t start, const std::vector<Hit> &hits,
                unsigned max_weight) {
        record(k, count);
        for (size_t j = start; j < hits.size(); ++j) {
            UInt p = primes[hits[j].prime_index];
            if (p > limit / k) {
                break;
            }
            UInt remaining = limit / k;
            unsigned slots = 0;
            while (remaining >= p) {
                ++slots;
                remaining /= p;
            }
            if (count + slots * max_weight < target) {
                break;
            }
            select(k * p, count + hits[j].count, j + 1, hits, max_weight);
        }
    }
};
int main(int argc, char **argv) {
    if (argc != 3 && argc != 4) {
        return 1;
    }
    Search search{};
    search.limit = std::stoull(argv[1]);
    search.target = std::stoul(argv[2]);
    if (!search.limit || search.limit > 1000000000000000ULL || !search.target ||
        search.target >= 256) {
        return 1;
    }
    for (unsigned i = 1; i < digit.size(); ++i) {
        digit[i] = digit[i / 10] + i % 10;
    }
    const UInt bound = search.limit;
    const unsigned digit_bound = 9 * std::to_string(bound).size();
    const unsigned split = argc == 4 ? std::stoul(argv[3]) : digit_bound;
    if (split < digit_bound || split > 500) {
        return 1;
    }
    auto isprime = [](UInt p) {
        if (p < 2) {
            return false;
        }
        for (UInt j = 2; j * j <= p; ++j) {
            if (p % j == 0) {
                return false;
            }
        }
        return true;
    };
    std::vector<UInt> atoms;
    for (unsigned p = 2; p <= split; ++p) {
        if (isprime(p)) {
            for (unsigned s = 1; s <= digit_bound; ++s) {
                if (sum(s * p) == s) {
                    atoms.push_back(s * p);
                }
            }
        }
    }
    std::sort(atoms.begin(), atoms.end());
    auto small_count = [&](UInt u) {
        unsigned small_total = 0;
        for (UInt d : atoms) {
            if (u % d == 0) {
                ++small_total;
            }
        }
        return small_total;
    };
    auto pure = closure(atoms, bound);
    for (UInt k : pure) {
        search.record(k, small_count(k));
    }
    std::cerr << "Pure candidates " << pure.size() << '\n';
    std::vector<UInt> mixed_atoms = atoms;
    for (unsigned s = 2; s <= digit_bound; ++s) {
        mixed_atoms.push_back(s);
    }
    auto kernels = closure(mixed_atoms, bound / (split + 1));
    // Before allocating the prime sieve, bound the largest possible prime
    // factor from the number of available digit-sum cofactors of the kernel.
    std::vector<KernelCount> feasible;
    UInt prime_limit = 0;
    for (UInt u : kernels) {
        unsigned small_total = small_count(u), cofactor_count = 0;
        for (unsigned s = 2; s <= digit_bound; ++s) {
            if (u % s == 0) {
                ++cofactor_count;
            }
        }
        if (!cofactor_count) {
            continue;
        }
        UInt remaining = bound / u;
        for (unsigned t = 1; remaining > split; ++t, remaining /= (split + 1)) {
            if (small_total + t * cofactor_count >= search.target) {
                feasible.emplace_back(u, small_total);
                prime_limit = std::max(prime_limit, remaining);
                break;
            }
        }
    }
    std::cerr << "Mixed kernels " << kernels.size() << ", feasible " << feasible.size()
              << ", prime limit " << prime_limit << '\n';
    std::vector<bool> composite(prime_limit + 1);
    for (UInt i = 2; i * i <= prime_limit; ++i) {
        if (!composite[i]) {
            for (UInt j = i * i; j <= prime_limit; j += i) {
                composite[j] = true;
            }
        }
    }
    search.prefix_max.push_back(0);
    for (UInt p = split + 1; p <= prime_limit; ++p) {
        if (!composite[p]) {
            std::vector<unsigned> cofactors;
            for (unsigned s = 2; s <= digit_bound; ++s) {
                if (sum(p * s) == s) {
                    cofactors.push_back(s);
                }
            }
            if (cofactors.empty()) {
                continue;
            }
            search.primes.push_back(p);
            search.prefix_max.push_back(
                std::max<unsigned>(search.prefix_max.back(), cofactors.size()));
            search.eligible.push_back(std::move(cofactors));
        }
    }
    for (auto [u, small_total] : feasible) {
        unsigned cofactor_count = 0;
        for (unsigned s = 2; s <= digit_bound; ++s) {
            if (u % s == 0) {
                ++cofactor_count;
            }
        }
        UInt remaining = bound / u, upper = 0;
        for (unsigned t = 1; remaining > split; ++t, remaining /= (split + 1)) {
            auto end = std::upper_bound(search.primes.begin(), search.primes.end(), remaining) -
                       search.primes.begin();
            if (small_total + t * std::min(cofactor_count, search.prefix_max[end]) >=
                search.target) {
                upper = remaining;
                break;
            }
        }
        if (!upper) {
            continue;
        }
        std::vector<Hit> hits;
        unsigned max_weight = 0;
        for (unsigned j = 0; j < search.primes.size() && search.primes[j] <= upper; ++j) {
            unsigned weight = 0;
            for (unsigned s : search.eligible[j]) {
                if (u % s == 0) {
                    ++weight;
                }
            }
            if (weight) {
                hits.push_back({j, weight});
                max_weight = std::max(max_weight, weight);
            }
        }
        search.select(u, small_total, 0, hits, max_weight);
    }
    for (unsigned n = search.target; n < search.first.size(); ++n) {
        if (search.first[n]) {
            std::cout << n << ' ' << search.first[n] << '\n';
        }
    }
}
