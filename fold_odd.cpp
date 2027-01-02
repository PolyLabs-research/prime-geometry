// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv fold_odd.cpp -o /tmp/fold-odd
// /tmp/fold-odd < fold-scan.csv > /tmp/fold_odd.csv
// python3 fold_odd_checks.py /tmp/fold_odd.csv --scanner /tmp/fold-odd
//
// The prime-power sums use integer prefixes obtained by splitting the
// region of odd products. The area uses reciprocals and harmonic numbers.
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
constexpr R gamma0 = 0.57721566490153286060651209008240243L;

struct Sum {
    R total = 0, lost = 0;
    void add(R x) {
        R y=x-lost, next=total+y;
        lost=(next-total)-y;
        total=next;
    }
};

struct Harmonic {
    std::vector<R> table{0};
    Sum H;
    R operator()(I k) {
        if (k>1000000) {
            R z=1.L/k;
            return std::log(R(k))+gamma0+z/2-z*z*(1.L/12-z*z/120);
        }
        while (I(table.size())<=k) {
            H.add(1.L/table.size());
            table.push_back(H.total);
        }
        return table[k];
    }
};

I odd_count(I t, I d) { return (t/d+1)/2; }

struct Table {
    int D;
    I H;
    R a,b;
    // M[i] is the sum of mu at the first i positive odd numbers.
    std::vector<int> M;
    explicit Table(int cutoff) : D(cutoff), H(2*D+1), M((D+1)/2+1,1) {
        M[0]=0;
        std::vector<bool> composite(M.size());
        for (I p=3; p<=D; p+=2) if (!composite[(p+1)/2]) {
            for (I d=p; d<=D; d+=2*p) {
                M[(d+1)/2]*=-1;
                composite[(d+1)/2]=true;
            }
            for (I d=p*p; d<=D; d+=2*p*p) M[(d+1)/2]=0;
        }
        Sum s,z;
        z.add(-2);
        for (I i=1; i<I(M.size()); ++i) {
            if (M[i]) {
                R d=2*i-1, weight=M[i]/d;
                s.add(weight);
                z.add(weight*std::log(H/d));
            }
            M[i]+=M[i-1];
        }
        R v=z.total/std::log(3.L);
        a=H*(s.total+v);
        b=-3*H*v;
    }
    int mu(I d) const { return M[(d+1)/2]-M[d/2]; }

    I prefix(I t) const {
        if (t<=D) return 0;
        I x=std::min<I>(D,I(std::sqrt(R(t))));
        I result=-1;
        for (I d=1; d<=x; d+=2) result+=mu(d)*odd_count(t,d);
        if (x<D)
            for (I j=1; j<=t/(x+1); j+=2)
                result+=M[(std::min<I>(t/j,D)+1)/2]-M[(x+1)/2];
        return result;
    }

    R area(I n, Harmonic& harmonic) const {
        Sum sum;
        sum.add(-1);
        for (I d=1; d<=D && d<=n; d+=2) if (mu(d)) {
            I q=n/d;
            R all=harmonic(q), even=harmonic(q/2);
            sum.add(R(mu(d))/d*(all-even/2));
        }
        return n*sum.total-(1+gamma0)*prefix(n);
    }

    void scan(I m, I n, R tail, Harmonic& harmonic) const {
        I L=I(std::log(R(m)))+1, J=n/(D+1);
        std::vector<bool> composite(J+1);
        Sum all,early,even,kept;
        int count=0;
        for (I p=2; p<=J; ++p) if (!composite[p]) {
            for (I j=p*p; j<=J; j+=p) composite[j]=true;
            R logp=std::log(R(p));
            for (I j=p; j<=J; j*=p) {
                I t=n/j;
                R term=logp*(prefix(t)-a*odd_count(t,H)-b*odd_count(t,3*H));
                all.add(term);
                if (j<=L) early.add(term);
                else if (j%2==0) even.add(term);
                else { kept.add(term); ++count; }
            }
        }
        auto logs=[&](I d) {
            return std::lgamma(R(n/d)+1)-std::lgamma(R(n/(2*d))+1);
        };
        R A=area(n,harmonic);
        R residual=all.total-tail-A+a*logs(H)+b*logs(3*H);
        if (!std::isfinite(residual) || std::abs(residual)>0.001L)
            throw std::runtime_error("odd row sum and factorial formula disagree");
        std::cout << m << ',' << n << ',' << D << ',' << L << ',' << J << ',' << count
                  << ',' << a << ',' << b << ',' << A << ',' << all.total << ','
                  << early.total << ',' << even.total << ',' << kept.total
                  << ',' << residual << '\n';
    }
};

int main() try {
    std::string line;
    if (!std::getline(std::cin,line) ||
        line.rfind("m,n,D,tail,mult2,mult3,mult6,odd,",0)!=0)
        throw std::runtime_error("expected fold-scan.csv on standard input");
    std::cout << std::fixed << std::setprecision(12)
              << "m,n,D,L,J,retained_powers,a,b,odd_area,all_rows,early,even_after_L,kept,residual\n";
    Harmonic harmonic;
    Table t(1);
    while (std::getline(std::cin,line)) {
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream row(line);
        I m,n;
        int D;
        R tail,t2,t3,t6,odd;
        if (!(row>>m>>n>>D>>tail>>t2>>t3>>t6>>odd) || m<1 || n<1 || n>1000000000000LL ||
            D<1 || D>50000000 || n/(D+1)>1000000)
            throw std::runtime_error("invalid row or unsupported sample size");
        if (D!=t.D) t=Table(D);
        t.scan(m,n,odd,harmonic);
    }
    std::cout.flush();
    if (!std::cout) throw std::runtime_error("CSV write failed");
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
