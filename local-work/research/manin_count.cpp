#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

template<int N, int Q>
class Count {
    static_assert(Q == 2 || Q == 3);
    static constexpr int entries = N * N;
    using Matrix = std::array<int, entries>;
    using Relation = std::array<int, 3 * entries>;
    using Commutators = std::array<Matrix, entries>;

    std::array<std::uint64_t, 2 * entries + 1> powers{};

    static int mod(int x) { return (x % Q + Q) % Q; }

    static int encode(const Matrix &a) {
        int index = 0;
        for (int i = entries - 1; i >= 0; --i)
            index = Q * index + a[i];
        return index;
    }

    static Matrix decode(int index) {
        Matrix a{};
        for (int &x : a) {
            x = index % Q;
            index /= Q;
        }
        return a;
    }

    static Commutators commutators(const Matrix &a) {
        Commutators cols{};
        for (int u = 0; u < N; ++u) {
            for (int v = 0; v < N; ++v) {
                Matrix &column = cols[u * N + v];
                for (int i = 0; i < N; ++i) {
                    column[i * N + v] += a[i * N + u];
                    column[u * N + i] -= a[v * N + i];
                }
                for (int &x : column)
                    x = mod(x);
            }
        }
        return cols;
    }

    // Conjugate by a row swap, a row addition, or a row scaling.
    static std::vector<Matrix> conjugates(const Matrix &a) {
        std::vector<Matrix> images;
        for (int i = 0; i < N; ++i) {
            for (int j = i + 1; j < N; ++j) {
                Matrix b = a;
                for (int k = 0; k < N; ++k)
                    std::swap(b[i * N + k], b[j * N + k]);
                for (int k = 0; k < N; ++k)
                    std::swap(b[k * N + i], b[k * N + j]);
                images.push_back(b);

                b = a;
                for (int k = 0; k < N; ++k)
                    b[i * N + k] = mod(b[i * N + k] + b[j * N + k]);
                for (int k = 0; k < N; ++k)
                    b[k * N + j] = mod(b[k * N + j] - b[k * N + i]);
                images.push_back(b);
            }
            if constexpr (Q == 3) {
                Matrix b = a;
                for (int k = 0; k < N; ++k) {
                    b[i * N + k] = mod(-b[i * N + k]);
                    b[k * N + i] = mod(-b[k * N + i]);
                }
                images.push_back(b);
            }
        }
        return images;
    }

    static int nullity(const Commutators &a, const Commutators &b) {
        std::array<Relation, 3 * entries> basis{};
        int rank = 0;
        for (int v = 0; v < 2 * entries; ++v) {
            Relation col{};
            const int j = v % entries;
            if (v < entries) {
                std::copy(a[j].begin(), a[j].end(), col.begin());
                std::copy(b[j].begin(), b[j].end(), col.begin() + 2 * entries);
            } else {
                std::copy(b[j].begin(), b[j].end(), col.begin() + entries);
                std::copy(a[j].begin(), a[j].end(), col.begin() + 2 * entries);
            }
            for (int i = 0; i < 3 * entries; ++i) {
                if (col[i] == 0)
                    continue;
                if (basis[i][i] == 0) {
                    basis[i] = col;
                    ++rank;
                    break;
                }
                // Nonzero elements are their own inverse in F_2 and F_3.
                const int factor = mod(col[i] * basis[i][i]);
                for (int k = i; k < 3 * entries; ++k)
                    col[k] = mod(col[k] - factor * basis[i][k]);
            }
        }
        return 2 * entries - rank;
    }

public:
    std::uint64_t run() {
        powers[0] = 1;
        for (int i = 1; i <= 2 * entries; ++i)
            powers[i] = Q * powers[i - 1];
        const int size = static_cast<int>(powers[entries]);
        std::vector<Commutators> all;
        all.reserve(size);
        for (int i = 0; i < size; ++i)
            all.push_back(commutators(decode(i)));

        std::vector<bool> visited(size);
        std::uint64_t total = 0;
        for (int i = 0; i < size; ++i) {
            if (visited[i])
                continue;
            std::vector<int> orbit{i};
            visited[i] = true;
            for (std::size_t k = 0; k < orbit.size(); ++k) {
                for (const Matrix &image : conjugates(decode(orbit[k]))) {
                    const int j = encode(image);
                    if (!visited[j]) {
                        visited[j] = true;
                        orbit.push_back(j);
                    }
                }
            }
            std::uint64_t subtotal = 0;
            for (const Commutators &b : all)
                subtotal += powers[nullity(all[i], b)];
            total += orbit.size() * subtotal;
        }
        return total;
    }
};

int main() {
    std::cout << "n=2 q=2: " << Count<2, 2>().run() << '\n';
    std::cout << "n=2 q=3: " << Count<2, 3>().run() << '\n';
    std::cout << "n=3 q=2: " << Count<3, 2>().run() << '\n';
    std::cout << "n=3 q=3: " << Count<3, 3>().run() << '\n';
}
