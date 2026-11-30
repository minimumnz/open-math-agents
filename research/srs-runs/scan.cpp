#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using U = std::uint64_t;

// Set exactly the numbers 2^v*a*b with odd a <= b < 2^(v+1)*a.
int main(int argc, char **argv) {
  const U limit = argc > 1 ? std::stoull(argv[1]) : 1000000000;
  const U block = 1ULL << 22;
  std::vector<unsigned char> marked(block);
  std::vector<U> first(1);
  U run = 0;
  for (U base = 0; base <= limit; base += block) {
    const U end = std::min(base + block - 1, limit);
    std::fill(marked.begin(), marked.end(), 0);
    for (U power = 1; power <= end; power *= 2) {
      U minA = 1;
      // A necessary condition to hit the block is base < 2*(power*a)^2.
      while (2 * (static_cast<__uint128_t>(power) * minA) *
                 (static_cast<__uint128_t>(power) * minA) <=
             base)
        minA += 2;
      for (U a = minA; a <= (end / power) / a; a += 2) {
        U step = power * a;
        U lo = std::max(a, (base + step - 1) / step) | 1ULL;
        U hi = std::min(2 * step - 1, end / step);
        for (U b = lo; b <= hi; b += 2)
          marked[step * b - base] = 1;
      }
    }
    for (U i = std::max<U>(base, 1); i <= end; ++i) {
      if (marked[i - base]) {
        ++run;
        continue;
      }
      if (run) {
        if (first.size() <= run)
          first.resize(run + 1);
        if (!first[run]) {
          first[run] = i - run;
          std::cout << "first " << run << " " << first[run] << std::endl;
          if (run >= 3 && !first[run - 1])
            std::cout << "skipped " << run - 1 << " before " << first[run]
                      << std::endl;
        }
        run = 0;
      }
    }
    if ((base / block + 1) % 256 == 0)
      std::cerr << "through " << end << std::endl;
    if (end == limit)
      break;
  }
}
