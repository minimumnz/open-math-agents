// Search centers that are positive multiples of a fixed stride.
// Build: c++ -O3 -std=c++17 -fopenmp search.cpp -o search
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::int64_t;

struct SievePrime {
    int prime;
    int inverse; // Inverse of the stride modulo prime, or zero if prime divides it.
};

int modular_inverse(int value, int modulus) {
    Integer current = value, previous = modulus;
    Integer coefficient = 1, previous_coefficient = 0;
    while (current != 0) {
        Integer quotient = previous / current;
        Integer remainder = previous % current;
        previous = current;
        current = remainder;
        Integer next_coefficient = previous_coefficient - quotient * coefficient;
        previous_coefficient = coefficient;
        coefficient = next_coefficient;
    }
    return (previous_coefficient % modulus + modulus) % modulus;
}

std::vector<SievePrime> sieve_primes(Integer stride, Integer maximum) {
    Integer limit = std::sqrt(static_cast<long double>(maximum));
    while (limit + 1 <= maximum / (limit + 1)) ++limit;
    while (limit > maximum / limit) --limit;
    if (limit >= std::numeric_limits<int>::max())
        throw std::invalid_argument("The requested sieve exceeds the supported prime range.");

    std::vector<bool> composite(limit + 1);
    std::vector<SievePrime> primes;
    for (Integer p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        for (Integer i = p * p; i <= limit; i += p) composite[i] = true;
        primes.push_back({static_cast<int>(p), modular_inverse(stride % p, p)});
    }
    return primes;
}

std::vector<int> divisor_counts(Integer stride, Integer start, int size, int offset,
                                const std::vector<int>& active, const std::vector<bool>& alive,
                                const std::vector<SievePrime>& primes) {
    std::vector<Integer> remaining(size);
    std::vector<int> counts(size, 1);
    for (int i : active) remaining[i] = stride * (start + i) + offset;

    Integer largest = stride * (start + active.back()) + offset;
    for (auto [p, inverse] : primes) {
        if (Integer(p) * p > largest) break;
        Integer first = 0, step = 1;
        if (inverse == 0) {
            if (offset % p != 0) continue;
        } else {
            // Solve stride * (start + i) + offset = 0 modulo p.
            Integer residue = (-Integer(offset) * inverse) % p;
            first = (residue - start % p + 2LL * p) % p;
            step = p;
        }
        for (Integer i = first; i < size; i += step) {
            if (!alive[i]) continue;
            int exponent = 0;
            do {
                remaining[i] /= p;
                ++exponent;
            } while (remaining[i] % p == 0);
            counts[i] *= exponent + 1;
        }
    }
    for (int i : active)
        if (remaining[i] > 1) counts[i] *= 2;
    return counts;
}

void search_block(Integer stride, Integer start, int size, int radius,
                  const std::vector<SievePrime>& primes) {
    std::vector<bool> alive(size, true);
    std::vector<int> active(size);
    std::iota(active.begin(), active.end(), 0);
    for (int offset = 1; offset <= radius && !active.empty(); ++offset) {
        auto left = divisor_counts(stride, start, size, -offset, active, alive, primes);
        auto right = divisor_counts(stride, start, size, offset, active, alive, primes);
        for (int i : active) alive[i] = left[i] == right[i];
        active.erase(std::remove_if(active.begin(), active.end(),
                                    [&](int i) { return !alive[i]; }), active.end());
    }
    for (int i : active) {
        #pragma omp critical
        std::cout << stride * (start + i) << '\n';
    }
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "usage: search STRIDE FIRST_MULTIPLIER LAST_MULTIPLIER MIN_RADIUS\n";
        return 2;
    }
    try {
        Integer stride = std::stoll(argv[1]), first = std::stoll(argv[2]), last = std::stoll(argv[3]);
        int radius = std::stoi(argv[4]);
        if (stride < 1 || first < 1 || first > last || radius < 1 ||
            last > (std::numeric_limits<Integer>::max() - radius) / stride ||
            stride * first <= radius)
            throw std::invalid_argument("Use positive centers larger than the radius, within int64 range.");

        auto primes = sieve_primes(stride, stride * last + radius);
        constexpr int block_size = 131072;
        Integer blocks = (last - first) / block_size + 1;
        #pragma omp parallel for schedule(dynamic)
        for (Integer block = 0; block < blocks; ++block) {
            Integer start = first + block * block_size;
            int size = std::min<Integer>(block_size, last - start + 1);
            search_block(stride, start, size, radius, primes);
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
