#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64; typedef long long i64; typedef unsigned __int128 u128;
/* stats on count array c[lo..N] (generic via macro) */
#define STATS(name,c,lo,N) do{ i64 _N=(N),_lo=(lo); printf("[%s] range n=%lld..%lld\n first:",name,_lo,_N); \
 for(i64 i=_lo;i<_lo+20&&i<=_N;i++)printf(" %d",(int)c[i]); printf("\n zeros:"); int _k=0; \
 for(i64 i=_lo;i<=_N;i++) if(c[i]==0){ if(_k<60)printf(" %lld",i); _k++; } printf(" (total %d)\n ones:",_k); _k=0; \
 for(i64 i=_lo;i<=_N;i++) if(c[i]==1){ if(_k<80)printf(" %lld",i); _k++; } printf(" (total %d)\n",_k); \
 int _mn=1<<30; i64 _am=0; i64 _small=0; for(i64 i=_N/2;i<=_N;i++){ if(c[i]<_mn){_mn=c[i];_am=i;} if(c[i]<=3)_small++; } \
 printf(" min over last half = %d at n=%lld ; #n in last half with a<=3: %lld\n",_mn,_am,_small); \
 _mn=1<<30; for(i64 i=_N-_N/10;i<=_N;i++){ if(c[i]<_mn){_mn=c[i];_am=i;} } printf(" min over last tenth = %d at n=%lld\n",_mn,_am); fflush(stdout);}while(0)
static inline u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static inline u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static inline int isprime64(u64 n){ if(n<2)return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(int i=0;i<12;i++){ if(n%sp[i]==0) return n==sp[i]; }
 u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
 for(int i=0;i<12;i++){ u64 a=sp[i]; u64 x=powmod(a,d,n); if(x==1||x==n-1)continue; int comp=1; for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){comp=0;break;} } if(comp)return 0; } return 1; }
/* byte sieve: returns array isp[0..L] */
static unsigned char* sieve(u64 L){ unsigned char*s=malloc(L+1); memset(s,1,L+1); s[0]=0; if(L>=1)s[1]=0; for(u64 i=2;i*i<=L;i++) if(s[i]) for(u64 j=i*i;j<=L;j+=i)s[j]=0; return s; }
static inline i64 isqrt64(i64 v){ i64 r=(i64)sqrt((double)v); while(r*r>v)r--; while((r+1)*(r+1)<=v)r++; return r; }
#define STATS16(c,N) do{ i64 _N=(N); int _mn=1<<30; i64 _am=0; for(i64 i=_N/2;i<=_N;i++) if((i&15)&&c[i]<_mn){_mn=c[i];_am=i;} printf(" min over last half among n not divisible by 16 = %d at n=%lld\n",_mn,_am); \
 printf(" n in last half with a<=2:"); for(i64 i=_N/2;i<=_N;i++) if(c[i]<=2) printf(" %lld(=%d)",i,(int)c[i]); printf("\n"); }while(0)
