#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64; typedef int64_t i64; typedef uint8_t u8; typedef uint32_t u32; typedef unsigned __int128 u128;
static u64 *PB; static u32 *PC; static u64 PX;
// odd-only bitmap: bit i <-> 2i+1
static void sieve(u64 X){ PX=X; u64 nb=X/2+1, nw=nb/64+2; PB=malloc(nw*8); memset(PB,0xff,nw*8); PB[0]&=~1ULL;
  for(u64 i=1;(2*i+1)*(2*i+1)<=X;i++) if(PB[i>>6]>>(i&63)&1){ u64 p=2*i+1; for(u64 j=(p*p-1)/2;j<nb;j+=p) PB[j>>6]&=~(1ULL<<(j&63)); }
  for(u64 j=nb;j<nw*64;j++) PB[j>>6]&=~(1ULL<<(j&63));
  PC=malloc(nw*4); u32 c=0; for(u64 w=0;w<nw;w++){ PC[w]=c; c+=__builtin_popcountll(PB[w]); } }
static inline int isp(u64 x){ if(x<2)return 0; if(x==2)return 1; if(!(x&1))return 0; u64 i=x>>1; return PB[i>>6]>>(i&63)&1; }
static inline u64 ppi(u64 x){ if(x<2)return 0; u64 i=(x-1)>>1; /* odd numbers <=x have index <=i */ u64 w=i>>6; unsigned r=i&63; u64 m= r==63? ~0ULL : ((1ULL<<(r+1))-1); return 1+PC[w]+__builtin_popcountll(PB[w]&m); }
static inline u64 mulmod(u64 a,u64 b,u64 m){ return (u128)a*b%m; }
static u64 powmod(u64 a,u64 e,u64 m){ u64 r=1; a%=m; while(e){ if(e&1)r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1;} return r; }
static int mr(u64 n){ if(n<2)return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37}; for(int i=0;i<12;i++){ if(n%sp[i]==0) return n==sp[i]; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){ u64 x=powmod(sp[i],d,n); if(x==1||x==n-1)continue; int ok=0; for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){ok=1;break;} } if(!ok)return 0; } return 1; }
