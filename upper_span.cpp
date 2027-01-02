// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv -fopenmp upper_span.cpp -o /tmp/upper-span
// /tmp/upper-span > /tmp/upper-spans.csv
// Directed samples for the half-period interval test in UpperSpan.lean.
// No width coefficient is applied. Endpoints are in billionths.
#define UPPER_SPAN
#include "upper_scan.cpp"

namespace {
using namespace mix_log;

// Scatter each complete pair to its unique offset in [1,u]. With
// y=u-(t mod u), (t+y)/u-1 equals floor(t/u). Each quotient occurs at
// most once across the entire half-period, so the same size bounds apply.
std::vector<Bounds> scatter(const Bands& bands, int start, int m, int u) {
    std::vector<Bounds> terms(u+1);
    for (int a = start; a+u < m; a += 2*u) {
        const int end = std::min(a+u, m-u);
        for (int t = a; t < end; ++t) {
            const int y = u-t%u, sign = t/u%2 ? -1 : 1;
            terms[y] += bands.hit(t, sign);
            terms[y] += bands.hit(t+u, -sign);
        }
    }
    return terms;
}

void test_periods() {
    constexpr int m = 31, start = 2;
    const Bands bands(m, start);
    for (int u = 1; u <= m+1; ++u) {
        auto terms = scatter(bands, start, m, u);
        for (int y = 1; y <= 2*u; ++y) {
            const Bounds check = Step{}.add(bands, start, m, y, u, 1);
            Bounds b = y <= u ? terms[y] : terms[y-u];
            if (y > u) b = {-b.hi, -b.lo};
            require(check.lo == b.lo && check.hi == b.hi, "period mismatch");
        }
    }
}

void scan(int m, int start, const std::vector<int>& widths) {
    const Bands bands(m, start);
    for (int u : widths) {
        auto p = scatter(bands, start, m, u);
        for (int y : {1, u/2, u}) {
            const Bounds check = Step{}.add(bands, start, m, y, u, 1);
            require(check.lo == p[y].lo && check.hi == p[y].hi, "sample mismatch");
        }
        int low = 0, high = 0;
        for (int y = 1; y <= u; ++y) {
            p[y] += p[y-1];
            if (p[y].hi < p[low].hi) low = y;
            if (p[y].lo > p[high].lo) high = y;
        }
        // Strict separation certifies both witnesses for the real prefixes.
        for (int y = 0; y <= u; ++y) {
            require(y == low || p[low].hi < p[y].lo, "unresolved minimum");
            require(y == high || p[high].lo > p[y].hi, "unresolved maximum");
        }
        const Bounds span{p[high].lo-p[low].hi, p[high].hi-p[low].lo};
        std::cout << m << ',' << start << ',' << u << ',' << std::min(low, high)
                  << ',' << std::max(low, high) << ',' << (low < high ? 1 : -1);
        span.print();
        std::cout << '\n' << std::flush;
    }
}
} // namespace

int main() try {
    omp_set_num_threads(std::min(16, omp_get_max_threads()));
    mix_log::init_table();
    self_test();
    test_periods();
    std::cout << "m,start,u,l,h,sign,span_lo,span_hi\n";
    // Min, upper median, Qd, Qe and max active width, checked in Python.
    scan(69694507, 81510, {285, 64600, 81225, 81510, 161880});
    scan(87931248, 91485, {285, 74226, 91200, 91485, 181830});
    mix_log::require(std::cout.good(), "CSV write failed");
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
