// Independent brute-force check for A215174 (no Gaussian integers, no candidate enumeration).
// usage: check m   -> factorises m by trial division and lists every x<=y with x^2+y^2=m, flagging prime pairs.
// m is valid for a(n) iff omega = n and "prime pairs" = 1. Takes about sqrt(m/2) steps (minutes for m ~ 10^20).
#include "pt.h"
int main(int argc,char**argv){ u128 m=0; for(const char*s=argv[1];*s;s++) m=m*10+(*s-'0');
  printf("m=%s\nfactorization:",argv[1]); int om=0; u128 t=m;
  for(u64 p=2;(u128)p*p<=t;p++) if(t%p==0){ int e=0; while(t%p==0){t/=p;e++;} printf(" %llu^%d",(unsigned long long)p,e); om++; }
  if(t>1){ if(t>>64){ printf(" [cofactor too large]"); } else printf(" %llu^1",(unsigned long long)t); om++; }
  printf("\nomega=%d\n",om); int np=0;
  for(u64 x=0;(u128)2*x*x<=m;x++){ u128 r=m-(u128)x*x; u64 y=(u64)__builtin_sqrtl((long double)r); while((u128)y*y>r)y--; while((u128)(y+1)*(y+1)<=r)y++;
    if((u128)y*y==r){ int pp=mr(x)&&mr(y); np+=pp; printf("%llu^2 + %llu^2%s\n",(unsigned long long)x,(unsigned long long)y,pp?"  PRIME PAIR":""); } }
  printf("prime pairs=%d\n",np); return 0; }
