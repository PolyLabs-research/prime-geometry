// g++ -std=c++17 -O3 -Wall -Wextra row_scan.cpp -o /tmp/row-scan
// /tmp/row-scan < direct-scan.csv > /tmp/row-scan.csv
//
// Store one prefix per prime power, plus j=1 for the area and the two
// correction coefficients. Only the two coefficients use floating point.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
using R = long double;

struct Sum {
    R total = 0, extra = 0;
    void add(R x) {
        R s = total + x;
        extra += std::abs(total) >= std::abs(x) ? (total-s)+x : (x-s)+total;
        total = s;
    }
    R value() const { return total + extra; }
};

struct Table {
    int D;
    R alpha, beta;
    std::vector<int> M;

    explicit Table(int last) : D(last), M(D+1,2) {
        // A linear sieve. The sentinel 2 marks untouched candidates.
        M[0] = 0;
        M[1] = 1;
        std::vector<int> primes;
        for (int d=2; d<=D; ++d) {
            if (M[d]==2) {
                M[d] = -1;
                primes.push_back(d);
            }
            for (I p : primes) {
                if (d*p>D) break;
                if (d%p==0) { M[d*p]=0; break; }
                M[d*p] = -M[d];
            }
        }
        R h = D+1;
        Sum A,L;
        L.add(-1);
        for (int d=1; d<=D; ++d) {
            if (M[d]) {
                R w = R(M[d])/d;
                A.add(w);
                L.add(w*std::log(h/d));
            }
            M[d] += M[d-1];
        }
        alpha = h*A.value();
        beta = h*L.value()/std::log(2.L);
    }

    I prefix(I t) const {
        if (t<=D) return 0;
        // Split dr <= t at d = floor(sqrt(t)). For larger d sum by r.
        int x = std::min<I>(I(std::sqrt(R(t))),D);
        I c = -1;
        for (int d=1; d<=x; ++d) c += (M[d]-M[d-1])*(t/d);
        if (x<D)
            for (I r=1; r<=t/(x+1); ++r)
                c += M[std::min<I>(D,t/r)]-M[x];
        return c;
    }

    void rows(I n) const {
        I J = n/(D+1);
        std::cout << n << ",1," << prefix(n) << ',' << alpha << ',' << beta << '\n';
        std::vector<bool> composite(J+1), power(J+1);
        for (I p=2; p<=J; ++p) if (!composite[p]) {
            for (I j=p*p; j<=J; j+=p) composite[j]=true;
            for (I j=p; j<=J; j*=p) power[j]=true;
        }
        for (I j=2; j<=J; ++j) if (power[j])
            std::cout << n << ',' << j << ',' << prefix(n/j) << ",,\n";
    }
};

int main() try {
    std::string line;
    if (!std::getline(std::cin,line) || line.rfind("m,n,D,rows,",0)!=0)
        throw std::runtime_error("expected direct-scan.csv on standard input");
    std::cout << std::fixed << std::setprecision(14) << "n,j,prefix,alpha,beta\n";
    Table table(1);
    while (std::getline(std::cin,line)) {
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream row(line);
        I m,n,D,J;
        if (!(row>>m>>n>>D>>J) || n<1 || n>1000000000000LL || D<1 ||
            D>50000000 || J!=n/(D+1) || J>1000000)
            throw std::runtime_error("invalid row or unsupported sample size");
        if (table.D!=D) table = Table(int(D));
        table.rows(n);
    }
    std::cout.flush();
    if (!std::cout) throw std::runtime_error("CSV write failed");
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
