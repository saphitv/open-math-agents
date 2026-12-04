#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>

constexpr std::array<std::pair<int, int>, 18> pairs = {{{1,2},{1,3},{1,4},{1,6},
    {2,2},{2,3},{2,4},{2,5},{2,6},{2,7},{2,20},{2,21},{2,34},
    {3,3},{3,4},{3,5},{3,6},{4,10}}};

struct Candidate {
    int n, pairIndex, count;
};

static bool smallerNormalizedCount(Candidate a, Candidate b) {
    return std::int64_t(a.count) * a.count * b.n < std::int64_t(b.count) * b.count * a.n;
}

static double majorSum(int n, int b, int c) {
    using Complex = std::complex<double>;
    const std::int64_t mod = 4LL * n + 1;
    const std::int64_t log = std::ilogb(n);
    const std::int64_t radius = log * mod / n;
    const double angle = 2 * std::acos(-1.0) / mod;
    std::set<std::int64_t> frequencies;
    for (std::int64_t q = 1; q <= log; ++q) {
        for (std::int64_t a = 0; a <= q && 2 * a <= q + 1; ++a) {
            const auto low = std::max<std::int64_t>(0, (a * mod - radius + q - 1) / q);
            const auto high = std::min(mod / 2, (a * mod + radius) / q);
            for (auto j = low; j <= high; ++j)
                frequencies.insert(j);
        }
    }
    std::vector<Complex> roots(mod);
    for (std::int64_t i = 0; i < mod; ++i) roots[i] = std::polar(1.0, angle * i);
    double result = 0;
    for (auto j : frequencies) {
        Complex triangular = 0;
        for (std::int64_t w = 1, t; (t = w * (w + 1) / 2) <= n; ++w)
            triangular += roots[t * j % mod];
        const auto cubic = [&roots, j, mod, n](std::int64_t weight) {
            Complex s = 0;
            for (std::int64_t x = 0, t; (t = weight * x * x * x) <= n; ++x)
                s += roots[t * j % mod];
            return s;
        };
        result += (j == 0 ? 1 : 2) *
            (triangular * cubic(1) * cubic(b) * cubic(c) * std::conj(roots[n * j % mod])).real();
    }
    return result;
}

int main() {
    constexpr int bound = 400000, first = 20001, keep = 10;
    std::array<std::vector<Candidate>, 20> candidates;
    for (int k = 0; k < static_cast<int>(pairs.size()); ++k) {
        auto [b,c] = pairs[k];
        std::vector<int> count(bound + 1);
        for (int w = 1, t; (t = w * (w + 1) / 2) <= bound; ++w)
            for (int x = 0, s; (s = t + x*x*x) <= bound; ++x)
                for (int y = 0, u; (u = s + b*y*y*y) <= bound; ++y)
                    for (int z = 0, n; (n = u + c*z*z*z) <= bound; ++z)
                        ++count[n];
        for (int n = first; n <= bound; ++n) {
            if (count[n] == 0) {
                std::cout << "EXACT ZERO " << n << " " << b << " " << c << '\n';
                return 1;
            }
            auto &bucket = candidates[std::ilogb(n)];
            Candidate item{n, k, count[n]};
            const auto at = std::lower_bound(bucket.begin(), bucket.end(), item, smallerNormalizedCount);
            if (bucket.size() < keep || at != bucket.end()) {
                bucket.insert(at, item);
                if (bucket.size() > keep) bucket.pop_back();
            }
        }
    }
    for (const auto &bucket : candidates) {
        if (bucket.empty()) continue;
        double worst = -INFINITY;
        Candidate peak{};
        for (auto item : bucket) {
            const auto [b,c] = pairs[item.pairIndex];
            const double cancel = majorSum(item.n,b,c) / ((4.0 * item.n + 1) * item.count) - 1;
            if (cancel > worst) { worst = cancel; peak = item; }
        }
        const auto low = bucket.front();
        std::cout << "bin floor(log2 n)=" << std::ilogb(low.n)
            << " minimum count/sqrt(n)=" << low.count / std::sqrt(low.n)
            << " at n=" << low.n << " ratio max among " << bucket.size()
            << " candidates=" << worst << " at n=" << peak.n << '\n';
    }
}
