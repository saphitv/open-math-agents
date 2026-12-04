#include <array>
#include <cmath>
#include <complex>
#include <iostream>
#include <vector>

int main() {
    const std::array<std::pair<int,int>,18> pairs = {{{1,2},{1,3},{1,4},{1,6},{2,2},{2,3},{2,4},{2,5},{2,6},{2,7},{2,20},{2,21},{2,34},{3,3},{3,4},{3,5},{3,6},{4,10}}};
    using Complex = std::complex<double>;
    constexpr int bound = 20000;
    std::array<std::vector<int>,18> counts;
    for (size_t k = 0; k < pairs.size(); ++k) {
        const auto [b,c] = pairs[k];
        counts[k].resize(bound+1);
        for (int w = 1, t; (t=w*(w+1)/2) <= bound; ++w)
            for (int x = 0; t+x*x*x <= bound; ++x)
                for (int y = 0; t+x*x*x+b*y*y*y <= bound; ++y)
                    for (int z = 0, n; (n=t+x*x*x+b*y*y*y+c*z*z*z) <= bound; ++z)
                        ++counts[k][n];
    }
    double minRatio = INFINITY, worstCancellation = 0.;
    int minN = 0, minB = 0, minC = 0, worstN = 0, worstB = 0, worstC = 0;
    for (int n = 61; n <= bound; ++n) {
        const int modulus = 4*n+1, limit = std::ilogb(n);
        std::vector<Complex> roots(modulus);
        for (int i = 0; i < modulus; ++i) roots[i] = std::polar(1., 2*std::acos(-1.)*i/modulus);
        std::array<double,18> major{};
        for (int j = 0; j <= modulus/2; ++j) {
            bool isMajor = false;
            for (int q = 1; q <= limit && !isMajor; ++q) {
                const int r = j*q % modulus;
                isMajor = std::min(r,modulus-r)*n <= limit*modulus;
            }
            if (!isMajor) continue;
            Complex triangular = 0.;
            for (int w = 1; w*(w+1)/2 <= n; ++w) triangular += roots[(w*(w+1)/2*j)%modulus];
            std::array<Complex,35> cubic{};
            for (int c : {1,2,3,4,5,6,7,10,20,21,34})
                for (int x = 0; c*x*x*x <= n; ++x) cubic[c] += roots[(c*x*x*x*j)%modulus];
            const Complex common = (j == 0 ? 1. : 2.)*triangular*cubic[1]*std::conj(roots[n*j%modulus]);
            for (size_t k = 0; k < pairs.size(); ++k) {
                const auto [b,c] = pairs[k];
                major[k] += (common*cubic[b]*cubic[c]).real();
            }
        }
        for (size_t k = 0; k < pairs.size(); ++k) {
            const auto [b,c] = pairs[k];
            if (major[k] <= 0.) {
                std::cout << "negative major " << n << " " << b << " " << c << " " << major[k] << "\n";
                return 0;
            }
            double ratio = major[k]/(modulus*std::sqrt(n));
            if (ratio < minRatio) {
                minRatio = ratio;
                minN = n; minB = b; minC = c;
            }
            if (counts[k][n] == 0) {
                std::cout << "exact counterexample " << n << " " << b << " " << c << "\n";
                return 0;
            }
            const double cancellation = major[k] / (modulus * counts[k][n]) - 1.;
            if (cancellation > worstCancellation) {
                worstCancellation = cancellation;
                worstN = n; worstB = b; worstC = c;
            }
        }
    }
    std::cout << "range 61.." << bound << "\n"
              << "minimum major / ((4n+1) sqrt(n)): " << minRatio << " at " << minN << " (" << minB << "," << minC << ")\n"
              << "maximum -minor / (major+minor): " << worstCancellation << " at " << worstN << " (" << worstB << "," << worstC << ")\n";
}
