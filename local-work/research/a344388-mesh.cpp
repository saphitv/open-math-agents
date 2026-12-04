#include <cmath>
#include <vector>
#include <cstdio>
using std::vector;
double cdf(double z) { return std::erfc(-z / std::sqrt(2.0)) / 2; }
void evaluate(int N) {
    const double pi = std::acos(-1.0);
    vector<double> theta(N+1), edge(N+1), slope(N), weight(N), amp(N+1);
    for (int j=0;j<=N;++j) {
        theta[j] = (double(j)/N - .5)*pi;
        edge[j] = j==0 ? -INFINITY : j==N ? INFINITY : std::tan(theta[j]);
    }
    for (int j=0;j<N;++j) {
        slope[j]=std::tan((theta[j]+theta[j+1])/2);
        weight[j]=cdf(edge[j+1])-cdf(edge[j]);
    }
    vector<double> A(N*N), rho(N,1.0/N), next(N);
    for (int i=0;i<N;++i) {
        double p=0;
        for (int j=0;j<N;++j) {
            double top=cdf((edge[j+1]-1)*std::abs(slope[i]));
            A[i*N+j]=top-p; p=top;
        }
    }
    for (int k=0;k<90;++k) {
        std::fill(next.begin(),next.end(),0.);
        for (int i=0;i<N;++i)
            for (int j=0;j<N;++j) next[j]+=rho[i]*A[i*N+j];
        rho.swap(next);
    }
    for (int i=0;i<=N;++i)
        for (int j=0;j<N;++j)
            amp[i]+=weight[j]*std::log(std::hypot(std::sin(theta[i]),slope[j]*std::cos(theta[i])+std::sin(theta[i])));
    double low=0,high=0, left=0,right=0;
    for(int i=0;i<N;++i) {
        low+=rho[i]*std::min(amp[i],amp[i+1]);
        high+=rho[i]*std::max(amp[i],amp[i+1]);
        left+=rho[i]*amp[i];
        right+=rho[i]*amp[i+1];
    }
    std::printf("%d avglogs %.14f avgexp %.14f endpoints-exp %.14f\n",N,std::exp((low+high)/2),(std::exp(low)+std::exp(high))/2,(std::exp(left)+std::exp(right))/2);
}
int main(){for(int n: {32,64,128,256,512,1024,2048,4096}) evaluate(n);}
