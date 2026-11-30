#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
constexpr std::array<U, 16> primes{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};

U power_mod(U a, U b, U modulus) {
    U value = 1;
    while (b) {
        if (b & 1) value = Wide(value) * a % modulus;
        a = Wide(a) * a % modulus;
        b >>= 1;
    }
    return value;
}

bool prime(U n) {
    if (n < 2) return false;
    for (U p : primes) if (n % p == 0) return n == p;
    U d = n - 1;
    unsigned s = 0;
    while (!(d & 1)) { d >>= 1; ++s; }
    // Sorenson and Webster's lower bound for the first twelve prime bases
    // exceeds 2^64. The remaining four bases above are trial divisors only.
    for (unsigned i = 0; i < 12; ++i) {
        U v = power_mod(primes[i], d, n);
        if (v == 1 || v == n-1) continue;
        bool strong = false;
        for (unsigned j = 1; j < s; ++j) {
            v = Wide(v) * v % n;
            if (v == n-1) { strong = true; break; }
        }
        if (!strong) return false;
    }
    return true;
}

void enumerate(unsigned i, U x, U limit, std::vector<U>& out) {
    if (i == primes.size()) return;
    U p = primes[i];
    while (x <= limit / p) {
        x *= p;
        out.push_back(x);
        enumerate(i+1, x, limit, out);
    }
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    U bound = std::stoull(argv[1]);

    std::vector<U> values;
    enumerate(0, 1, bound, values);
    std::sort(values.begin(), values.end());
    if (std::adjacent_find(values.begin(),values.end()) != values.end()) return 1;
    std::cout << "prime-complete integers " << values.size() << std::endl;
    U repeated = 0, triples = 0, previous_prime = 0, previous_value = 0;
    unsigned run = 0;
    for (U x : values) {
        if (x >= previous_prime) {
            U p = x + 1;
            while (!prime(p)) {
                if (p > std::numeric_limits<U>::max() - 2) {
                    throw std::overflow_error("next prime exceeds the verified integer range");
                }
                p += 2;
            }
            previous_prime = p;
            run = 0;
        }
        if (++run == 2) {
            ++repeated;
            std::cout << "double " << previous_value << " " << x << " next prime " << previous_prime << '\n';
        }
        if (run == 3) ++triples;
        previous_value = x;
    }
    if (!values.empty()) std::cout << "last " << values.back() << " next prime " << previous_prime << '\n';
    std::cout << "doubles " << repeated << " triples " << triples << '\n';
}
