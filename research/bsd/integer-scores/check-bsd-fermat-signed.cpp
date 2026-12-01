// Signed second-moment and central-value checks for y^2 = x^3 + 16*d^3.
// Build with g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all.
// The computation uses about 1.25 GB of memory.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using Integer = std::int64_t;
using Wide = __int128_t;

constexpr int small_prime = 31;
constexpr int large_prime = 340939;
constexpr int twist = small_prime * large_prime;
constexpr int cutoff = 310000000;
constexpr Integer precision = Integer(1) << 40;
constexpr Integer central_precision = Integer(1) << 52;
constexpr Integer delta_lower = 515251582, delta_upper = 515251642;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

template<class T> T floor_div(T x, T y) {
    return x / y - (x % y < 0);
}
template<class T> T ceil_div(T x, T y) {
    return -floor_div(-x, y);
}

std::vector<int> characters(int prime) {
    std::vector<int> values(prime, -1);
    values[0] = 0;
    for (Integer x = 1; x < prime; ++x) values[x*x % prime] = 1;
    return values;
}

std::vector<int> coefficients(const std::vector<int>& chi, const std::vector<int>& psi) {
    int radius = 0;
    while (Integer(3) * (radius + 1) * (radius + 1) <= Integer(4) * cutoff) ++radius;
    require(radius == 20330, "Unexpected lattice radius");
    std::vector<int> result(cutoff + 1);
    for (int x = -radius + (1 + radius) % 3; x <= radius; x += 3) {
        for (int y = -radius + radius % 3; y <= radius; y += 3) {
            Integer norm = Integer(x)*x - Integer(x)*y + Integer(y)*y;
            if (norm <= cutoff) result[norm] += x;
        }
    }
    for (int n = 1; n <= cutoff; ++n)
        result[n] *= chi[n % small_prime] * psi[n % large_prime];
    return result;
}

// Check every coefficient against the local Euler recurrences. At a good
// split prime the untwisted trace satisfies 4p = t^2 + 27m^2, t = 2 mod 3.
void check_euler(const std::vector<int>& a, const std::vector<int>& chi, const std::vector<int>& psi) {
    std::vector<int> primes;
    for (int p = 2; Integer(p)*p <= cutoff; ++p) {
        bool prime = true;
        for (int q : primes) {
            if (q*q > p) break;
            if (p % q == 0) { prime = false; break; }
        }
        if (prime) primes.push_back(p);
    }
    constexpr int size = 1 << 20;
    std::vector<int> factor(size);
    require(a[1] == 1, "Wrong leading coefficient");
    for (int start = 2; start <= cutoff; start += size) {
        int end = std::min(start + size, cutoff + 1);
        std::fill(factor.begin(), factor.end(), 0);
        for (int p : primes) {
            if (p*p >= end) break;
            int first = std::max(p*p, ((start+p-1)/p)*p);
            for (int n = first; n < end; n += p) factor[n-start] = p;
        }
        for (int n = start; n < end; ++n) {
            int p = factor[n-start];
            if (p) {
                int m = n/p;
                Integer expected = Integer(a[p])*a[m];
                if (m%p == 0 && p != 3 && p != small_prime && p != large_prime)
                    expected -= Integer(p)*a[m/p];
                require(expected == a[n], "Composite Euler coefficient mismatch");
            } else if (n%3 != 1 || n == small_prime || n == large_prime) {
                require(a[n] == 0, "Wrong inert or bad prime coefficient");
            } else {
                Integer trace = a[n] * chi[n%small_prime] * psi[n%large_prime];
                Integer rem = 4*Integer(n) - trace*trace;
                require((trace%3 + 3)%3 == 2 && rem >= 0 && rem%27 == 0, "Wrong split trace");
                Integer root = Integer(std::sqrt(double(rem/27)));
                require(27*root*root == rem, "Split trace norm mismatch");
            }
        }
    }
}

void signed_moment(const std::vector<int>& a) {
    Integer mass = 0, linear = 0, value = 0;
    std::array<Integer, 3> minima;
    minima.fill(std::numeric_limits<Integer>::max());
    for (int n = 1; n <= cutoff; ++n) {
        mass += floor_div(precision * a[n], Integer(n));
        auto move = [n](Integer z) { return floor_div(z, n + Integer(z >= 0)); };
        Integer increment = move(mass);
        Integer u = 2 * move(linear), v = move(increment);
        int band = n <= 1000 ? 0 : n <= 10*twist ? 1 : 2;
        Integer lower = value + std::min(Integer(0), u) + std::min(Integer(0), v);
        minima[band] = std::min(minima[band], lower);
        value += u + v;
        linear += increment;
    }
    require(minima[0] >= 0 && minima[1] >= precision && minima[2] >= -precision, "Signed interval failed");
    require(2*std::max(Integer(0), -linear) + std::max(Integer(0), -mass) <= precision, "Endpoint failed");
    std::cout << "Profile lower numerators: " << minima[0] << ", " << minima[1] << ", " << minima[2]
              << " over " << precision << "\nEndpoint mass, linear, value: " << mass << ", " << linear << ", " << value << '\n';
}

void central_sum(const std::vector<int>& a) {
    Wide P = central_precision;
    Wide upper = ceil_div(3*P*P, Wide(delta_lower));
    Wide lower = -upper;
    for (int n = cutoff; n >= 1; --n) {
        Wide term = P*a[n];
        lower += -ceil_div(lower*(lower >= 0 ? delta_upper : delta_lower), P) + floor_div(term, Wide(n));
        upper += -floor_div(upper*(upper >= 0 ? delta_lower : delta_upper), P) + ceil_div(term, Wide(n));
    }
    require(-138000000 <= lower && lower <= upper && upper <= 138000000, "Central gap failed");
    std::cout << "Normalized Horner interval: [" << Integer(lower) << ", " << Integer(upper)
              << "] / " << central_precision << '\n';
}

// Independently evaluate the integer modular symbol from the cusp recursion.
// A shift multiplies by a cube root of unity. Inversion at a nonzero cusp
// sends its value z to 1-z. Only the three coefficients of 1, zeta, zeta^2
// are needed.
std::array<int, 3> cusp(Integer numerator, Integer denominator) {
    Integer x = 3*numerator;
    bool large = false;
    int phase = 0, sign = 1;
    std::array<int, 3> result{};
    for (;;) {
        Integer modulus = large ? 3*denominator : denominator;
        Integer k = floor_div(2*x + modulus, 2*modulus);
        Integer remainder = x - k*modulus;
        phase = (phase + k%3 + 3) % 3;
        result[phase] += sign;
        if (!remainder) return result;
        sign = -sign;
        x = remainder < 0 ? denominator : -denominator;
        denominator = std::abs(remainder);
        large = !large;
    }
}

void modular_symbol(const std::vector<int>& chi, const std::vector<int>& psi) {
    Integer real = 0, imag = 0;
    for (int i = 1; i < small_prime; ++i) {
        for (int j = 1; j < large_prime; ++j) {
            auto v = cusp(Integer(i)*large_prime + Integer(j)*small_prime, twist);
            real += chi[i]*psi[j]*(v[0] - v[2]);
            imag += chi[i]*psi[j]*(v[1] - v[2]);
        }
    }
    require(real == 0 && imag == 0, "Nonzero modular symbol");
    std::cout << "Exact Eisenstein modular symbol: (" << real << ", " << imag << ")\n";
}

int main() {
    auto chi = characters(small_prime), psi = characters(large_prime);
    auto a = coefficients(chi, psi);
    check_euler(a, chi, psi);
    signed_moment(a);
    central_sum(a);
    modular_symbol(chi, psi);
}
