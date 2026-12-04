#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

bool square(int64_t n) {
    int64_t s = std::sqrt(static_cast<double>(n));
    return s * s == n || (s + 1) * (s + 1) == n;
}
int main() {
    constexpr int limit = 100000000;
    constexpr int initial_cap = 100000;
    std::vector<bool> prime(limit + 1, true);
    prime[0] = prime[1] = false;
    for (int p = 2; p * p <= limit; ++p)
        if (prime[p]) for (int m = p * p; m <= limit; m += p) prime[m] = false;
    std::vector<bool> squarefree(initial_cap + 1, true);
    for (int p = 2; p*p <= initial_cap; ++p)
        if (prime[p]) for (int m = p*p; m <= initial_cap; m += p*p) squarefree[m] = false;
    std::vector<int> terms;
    for (int q = 3; 2*q + 1 < initial_cap; q += 4) {
        int p = 2*q+1;
        if (prime[p] && squarefree[q] && !square(4LL*p-q) && !square(q+1))
            terms.push_back(p);
    }
    int largest_first = 0;
    int unmatched = 0;
    for (int e = 48; e <= limit; e += 2) {
        bool found = false;
        for (int p : terms) {
            if (p > 2*e) break;
            int d = std::abs(p-e);
            if (d == 1 || prime[d]) { found = true; largest_first = std::max(largest_first,p); break; }
        }
        if (!found) {
            ++unmatched;
            std::cout << (2*e < initial_cap ? "exception " : "unresolved ") << e << '\n';
        }
    }
    std::cout << "inclusive limit " << limit << ", unmatched " << unmatched
              << ", largest first witness " << largest_first << '\n';
}
