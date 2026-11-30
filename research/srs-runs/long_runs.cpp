#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using U = std::uint64_t;

U root(U n) {
  U a = std::sqrt(static_cast<long double>(n));
  while ((a + 1) * (a + 1) <= n)
    ++a;
  while (a * a > n)
    --a;
  return a;
}

std::vector<U> primes_to(U bound) {
  std::vector<bool> composite(bound + 1);
  std::vector<U> primes;
  for (U p = 2; p <= bound; ++p)
    if (!composite[p]) {
      primes.push_back(p);
      for (U q = p * p; q <= bound; q += p)
        composite[q] = true;
    }
  return primes;
}

bool odd_parts(U n, const std::vector<U> &primes) {
  if (!n)
    return false;
  std::vector<U> divisors{1};
  U left = n;
  for (U p : primes) {
    if (p * p > left)
      break;
    if (left % p)
      continue;
    const auto before = divisors.size();
    U power = 1;
    do {
      power *= p;
      left /= p;
      for (std::size_t i = 0; i < before; ++i)
        divisors.push_back(divisors[i] * power);
    } while (left % p == 0);
  }
  if (left > 1) {
    const auto before = divisors.size();
    for (std::size_t i = 0; i < before; ++i)
      divisors.push_back(divisors[i] * left);
  }
  for (U d : divisors)
    if (d <= n / d && n / d <= 2 * d)
      return true;
  return false;
}

// Find all runs of length >= minLength with starts in [first,stop).
// Each such run contains floor(minLength/2) consecutive marked odd indices.
int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  U first = std::stoull(argv[1]), stop = std::stoull(argv[2]),
    minLength = std::stoull(argv[3]);
  if (first < 1 || stop <= first || stop > 100000000000000ULL ||
      minLength < 4 || minLength > 64)
    return 2;
  const auto primes = primes_to(root(stop + 65) + 1);
  const U width = 1ULL << 23, half = minLength / 2,
          initial = (first / width) * width;
  const U blocks = (stop - initial + width - 1) / width;
  std::array<U, 65> earliest{};
#pragma omp parallel for schedule(dynamic)
  for (U j = 0; j < blocks; ++j) {
    U base = initial + j * width, top = std::min(stop, base + width),
      hi = top + 2 * half, lo = base + 1;
    std::vector<U> bits((hi - lo) / 128 + 3);
    // Every candidate odd product a*b has a <= b <= 2*a.
    U a = std::max<U>(1, root(lo / 2)) | 1;
    for (; a * a <= hi; a += 2) {
      U b = std::max(a, (lo + a - 1) / a) | 1, end = std::min(2 * a, hi / a);
      for (U n = a * b; b <= end; b += 2, n += 2 * a) {
        U i = (n - lo) / 2;
        bits[i / 64] |= U(1) << (i % 64);
      }
    }
    for (U w = 0; w + 1 < bits.size(); ++w) {
      // Align the next half-1 bits, including bits in the following word.
      U current = bits[w], next = bits[w + 1], starts = current;
      for (U d = 1; d < half && starts; ++d)
        starts &= (current >> d) | (next << (64 - d));
      while (starts) {
        U odd = lo + 2 * (64 * w + std::countr_zero(starts));
        starts &= starts - 1;
        // The first odd row is either the start or the row after the start.
        for (U n : {odd - 1, odd}) {
          if (n < first || n < base || n >= top || odd_parts(n - 1, primes))
            continue;
          U len = 0;
          while (len < 65 && odd_parts(n + len, primes))
            ++len;
          if (len < minLength)
            continue;
#pragma omp critical
          {
            if (len >= earliest.size()) {
              std::cerr << "large run " << len << " " << n << "\n";
              std::abort();
            }
            if (!earliest[len] || n < earliest[len])
              earliest[len] = n;
          }
        }
      }
    }
  }
  for (U n = minLength; n < earliest.size(); ++n)
    if (earliest[n])
      std::cout << n << " " << earliest[n] << "\n";
}
