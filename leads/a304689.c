#include "common.h"
int main(int argc,char**argv){ u64 N=atoll(argv[1]); u64 nw=N/64+2; u64*sf=malloc(nw*8); memset(sf,0xff,nw*8); sf[0]&=~1ULL;
 u64 r=(u64)sqrt((double)N)+2; unsigned char*sm=sieve(r); u64 seg=1ULL<<24;
 for(u64 lo=0;lo<=N;lo+=seg){ u64 hi=lo+seg; for(u64 p=2;p<=r&&p*p<hi;p++){ if(!sm[p])continue; u64 q=p*p; u64 st=(lo+q-1)/q*q; if(st==0)st=q; for(u64 i=st;i<hi&&i<nw*64;i+=q) sf[i>>6]&=~(1ULL<<(i&63)); } }
 u64 P[100]; int nk=0; { u64 a=0,b=1; for(;;){ u128 pr=(u128)a*b; if(pr>=N)break; P[nk++]=(u64)pr; u64 t=a+b;a=b;b=t; } } printf("products %d:",nk); for(int i=0;i<8;i++)printf(" %llu",P[i]); printf("\n");
 #define SFB(x) ((sf[(x)>>6]>>((x)&63))&1)
 printf("first:"); for(u64 n=1;n<=20;n++){ int a=0; for(int k=0;k<nk&&P[k]<n;k++) a+=SFB(n-P[k]); printf(" %d",a);} printf("\n");
 u64 cnt=0; int mnTop=1<<30; u64 am=0;
 for(u64 w=0;w*64<=N;w++){ u64 one=0,two=0; u64 base=w*64; for(int k=0;k<nk;k++){ u64 pk=P[k]; if(pk>=base+64)break; u64 v; if(base>=pk){ u64 o=base-pk; u64 wi=o>>6; int sh=o&63; v=sf[wi]>>sh; if(sh) v|=sf[wi+1]<<(64-sh); } else { u64 d=pk-base; /* bits n>=pk only: n-pk = bit-d */ v=sf[0]<<d; } two|=one&v; one|=v; }
   u64 bad=~two; while(bad){ int b=__builtin_ctzll(bad); bad&=bad-1; u64 n=base+b; if(n<1||n>N)continue; int a=0; for(int k=0;k<nk&&P[k]<n;k++) a+=SFB(n-P[k]); if(a<=1){ printf(" a(%llu)=%d\n",n,a); cnt++; } } }
 for(u64 n=N-N/100;n<=N;n++){ int a=0; for(int k=0;k<nk&&P[k]<n;k++) a+=SFB(n-P[k]); if(a<mnTop){mnTop=a;am=n;} }
 printf("[A304689] n=1..%llu: #n with a(n)<=1: %llu ; min a(n) over last 1%% = %d at %llu\n",N,cnt,mnTop,am); return 0; }
