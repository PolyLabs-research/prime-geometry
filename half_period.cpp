// Compare upper bounds for discarded candidates with lower-bound witnesses
// for retained candidates. See HALF.md. One (height, surplus) per invocation.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int max_height = 40;
constexpr int span = max_height * (max_height + 2);
using Row = std::array<int, max_height + 1>;

struct Power {
    int prime;
    int value;
};

int valuation(int n, int p) {
    int e = 0;
    while (n % p == 0) {
        ++e;
        n /= p;
    }
    return e;  // callers supply strictly positive n
}

struct Check {
    int k, r, minimum;
    Row h{}, v{}, x{}, gap{}, odd{};
    int candidates = 0, removed = 0;
    std::array<std::vector<Power>, span + 1> powers;
    std::array<int, span + 1> upper{}, witnessed{};

    Check(int height, int extra) : k(height), r(extra), minimum((k+1)/2) {
        // Precompute maximal prime powers dividing each possible distance.
        int bound = k*k + 2*r;
        for (int p = 2; p <= bound; ++p) {
            if (!powers[p].empty()) continue;
            for (int d = p; d <= bound; d += p) {
                int power = 1;
                for (int z = d; z % p == 0; z /= p) power *= p;
                powers[d].push_back({p, power});
            }
        }
        witnessed.fill(1);
    }

    // Read from the final zero towards the top. An arc has successive
    // odd drops increasing by two when read in the forward direction.
    int build() {
        int active = 0, previous = 0, run = 1, longest = 1;
        for (int d = 1; d <= k; ++d) active += v[d];
        for (int i = k-1; i >= 0; --i) {
            gap[i] = 1 + h[i+1];
            odd[i] = 2*i+1 + 2*active;
            int drop = gap[i] * odd[i]; // a raise and an active repeat cannot coincide
            x[i] = x[i+1] + drop;
            active -= v[k-i];
            run = drop % 2 == 0 ? 1 : (previous == drop+2 ? run+1 : 2);
            longest = std::max(longest, run);
            previous = drop;
        }
        return longest;
    }

    // Direct gcd-product valuation. A zero can be capped at 32 since
    // twice the largest possible distance valuation is at most 20 here.
    int exponent(int n, int p) const {
        int sum = 0, prev = 0, save = 0;
        for (int i = 0; i <= k; ++i) {
            int w = n == x[i] ? 32 : valuation(std::abs(n-x[i]), p);
            sum += w;
            save = std::max(save, i ? w + prev - valuation(gap[i-1], p) : w);
            prev = w;
        }
        return sum - save;
    }

    // A change at a shift p^(e-1) forces p^e in the local period.
    // Failure of a trial never certifies that a power can be dropped.
    void try_shifts(int p, int power, int i) {
        int base = exponent(x[i], p);
        if (!base) return;
        for (; power > witnessed[p]; power /= p) {
            int step = power/p;
            if (exponent(x[i]+step, p) != base || exponent(x[i]-step, p) != base) {
                witnessed[p] = power;
                break;
            }
        }
    }

    void compare() {
        ++candidates;
        bool discard = build() < minimum;
        removed += discard;
        // First bound: a pair distance, including neighbouring pairs.
        for (int i = 0; i <= k; ++i) {
            for (int j = i+1; j <= k; ++j) {
                for (auto [p, power] : powers[x[i]-x[j]]) {
                    if (discard) {
                        upper[p] = std::max(upper[p], power);
                    } else {
                        if (power > witnessed[p]) try_shifts(p, power, i);
                        if (power > witnessed[p]) try_shifts(p, power, j);
                    }
                }
            }
        }
        // Only primes dividing the odd multiplier left after removing
        // the size gap can exceed the first bound.
        for (int j = 0; j < k; ++j) {
            for (auto factor : powers[odd[j]]) {
                int p = factor.prime;
                for (int i = 0; i <= k; ++i) {
                    if (i == j || i == j+1) continue;
                    int d = std::abs(x[i]-x[j]);
                    if (d % p) continue;
                    int a = std::max(i ? valuation(odd[i-1], p) : 0,
                                     i < k ? valuation(odd[i], p) : 0);
                    int e = valuation(d, p) + valuation(std::abs(x[i]-x[j+1]), p)
                          - valuation(gap[j], p) - a;
                    int power = 1;
                    for (int l = 0; l < e; ++l) power *= p;
                    if (discard) upper[p] = std::max(upper[p], power);
                    else if (power > witnessed[p]) try_shifts(p, power, i);
                }
            }
        }
    }

    // Generate both partitions in decreasing order, with zeros omitted.
    void vertical(int rem, int largest) {
        if (!rem) {
            compare();
            return;
        }
        for (int d = 1; d <= std::min(rem, largest); ++d) {
            ++v[d];
            vertical(rem-d, d);
            --v[d];
        }
    }

    void horizontal(int rem, int largest) {
        vertical(rem, rem);
        for (int a = 1; a <= std::min(rem, largest); ++a) {
            ++h[a];
            horizontal(rem-a, a);
            --h[a];
        }
    }

    bool report() const {
        int tested = 0, largest = 1;
        for (int p = 2; p <= span; ++p) {
            if (upper[p] <= 1) continue;
            if (upper[p] > witnessed[p]) {
                std::cerr << "Inconclusive at k=" << k << " r=" << r << " p=" << p
                          << " upper=" << upper[p] << " witnessed=" << witnessed[p] << '\n';
                return false;
            }
            ++tested;
            largest = std::max(largest, upper[p]);
        }
        std::cout << k*(k+1)/2+r << ',' << k << ',' << r << ',' << minimum << ','
                  << candidates << ',' << removed << ',' << tested << ',' << largest << '\n';
        return true;
    }
};
} // namespace

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int k = std::stoi(argv[1]), r = std::stoi(argv[2]);
    if (k < 1 || k > max_height || r < 0 || r > k) return 2;
    Check test(k,r);
    test.horizontal(r,r);
    return test.report() ? 0 : 1;
}
