// Directed integer Horner enclosures for finite Fourier sums on the rank-four twist.
// check-bsd-fermat-jump.py supplies verified ranges for 1-exp(-u) and the Fourier tails.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Wide = __int128_t;
constexpr Wide scale = Wide(1) << 45;
constexpr int shift = 62;

struct Node {
    int terms;
    std::int64_t delta_lo;
    std::int64_t delta_hi;
};

std::vector<int> character_table(int p) {
    std::vector<int> chi(p, -1);
    chi[0] = 0;
    for (std::int64_t x = 1; x < p; ++x) chi[x*x%p] = 1;
    return chi;
}

std::vector<int> coefficients(int limit) {
    int radius = 0;
    while (3LL*(radius+1)*(radius+1) <= 4LL*limit) ++radius;
    std::vector<int> a(limit + 1, 0);
    for (int x = -radius + (radius+1)%3; x <= radius; x += 3) {
        for (int y = -radius + radius%3; y <= radius; y += 3) {
            const auto n = 1LL*x*x-1LL*x*y+1LL*y*y;
            if (n <= limit) a[n] += x;
        }
    }
    const auto chi = character_table(1423);
    const auto psi = character_table(3331);
    for (int n = 1; n <= limit; ++n) a[n] *= chi[n%1423]*psi[n%3331];
    return a;
}

std::string decimal(Wide x) {
    if (x < 0) return "-" + decimal(-x);
    std::string s;
    do {
        s.push_back(char('0' + x%10));
        x /= 10;
    } while (x);
    std::reverse(s.begin(), s.end());
    return s;
}

int main() {
    std::vector<Node> nodes;
    Node node{};
    int limit = 0;
    while (std::cin >> node.terms >> node.delta_lo >> node.delta_hi) {
        if (node.terms < 1 || node.delta_lo < 0 || node.delta_hi < node.delta_lo ||
            node.delta_hi > (std::int64_t(1) << shift))
            throw std::runtime_error("Invalid Fourier node");
        limit = std::max(limit, node.terms);
        nodes.push_back(node);
    }
    const auto a = coefficients(limit);
    for (const auto [terms, dl, du] : nodes) {
        Wide low = 0, high = 0;
        for (int n = terms; n >= 1; --n) {
            const Wide term = scale*a[n];
            low += term;
            high += term;
            // q*w = w - delta*w. In C++20 signed right shift rounds down.
            low += (-(low*(low >= 0 ? du : dl))) >> shift;
            high -= (high*(high >= 0 ? dl : du)) >> shift;
        }
        if (low > high) throw std::runtime_error("Inconsistent endpoints");
        std::cout << decimal(low) << ' ' << decimal(high) << '\n';
    }
}
