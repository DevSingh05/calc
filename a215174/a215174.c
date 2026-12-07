// A215174: least m = p^2+q^2 (p<=q primes) in exactly one way, with exactly n distinct prime divisors (n>=3).
// Candidates are (i) m=2k, k odd, all primes of k == 1 mod 4, omega(k)=n-1 (p,q odd, distinct), tested by running
// through all 2^(n-2) primitive representations k=u^2+v^2 (m=(u+v)^2+(u-v)^2) built from Gaussian factors, or
// (ii) m=4+q^2 odd (p=2), all primes == 1 mod 4, omega(m)=n (the representation is then automatically unique).
// 128-bit arithmetic. usage: a215174 n HI [LO] [count]  -> tests every candidate m with LO < m <= HI.
// Prints "VALID m=... mod10=..." at once for each valid m (not in increasing order), then a summary line with the
// least valid m of the slice, then "SLICE COMPLETE LO HI". With a 4th argument, only counts the candidates.
#include "pt.h"
typedef __int128 i128;
static u64 *pl; static int npl; static i64 *ga,*gb;
static int n, countonly=0; static u128 X, XL=0; static u128 best1=0,best2=0,best5=0,bestno5=0; static u64 cand1=0,cand2=0,valid1=0,valid2=0,validno5=0;
static i128 A[40],B[40]; static int slots; static int cnt;
static u128 parse(const char*s){ u128 v=0; while(*s){ v=v*10+(*s-'0'); s++; } return v; }
static void pr128(u128 v){ char b[50]; int i=49; b[i]=0; if(!v)b[--i]='0'; while(v){ b[--i]='0'+(int)(v%10); v/=10; } printf("%s",b+i); }
static u64 isqrt128(u128 v){ u64 r=(u64)__builtin_sqrtl((long double)v); while((u128)r*r>v)r--; while((u128)(r+1)*(r+1)<=v)r++; return r; }
static u64 isqrt(u64 v){ u64 r=(u64)__builtin_sqrtl((long double)v); while(r*r>v)r--; while((r+1)*(r+1)<=v)r++; return r; }
static void combos(int d,i128 u,i128 v){ if(cnt>1)return; if(d==slots){ i128 x=u+v,y=u-v; if(x<0)x=-x; if(y<0)y=-y; if(mr((u64)x)&&mr((u64)y))cnt++; return; }
  combos(d+1,u*A[d]-v*B[d],u*B[d]+v*A[d]); combos(d+1,u*A[d]+v*B[d],-u*B[d]+v*A[d]); }
static void upd(u128*b,u128 m){ if(*b==0||m<*b)*b=m; }
static void dfs1(int idx,u128 prod,int d,u128 lim){
  if(d==slots){ if(2*prod<=XL)return; cand1++; if(countonly)return; cnt=0; combos(1,A[0],B[0]); if(cnt==1){ valid1++; u128 m=2*prod; printf("VALID m="); pr128(m); printf(" mod10=%d\n",(int)(m%10)); fflush(stdout); upd(&best1,m); if(m%5==0) upd(&best5,m); else { validno5++; upd(&bestno5,m);} } return; }
  for(int i=idx;i<npl;i++){ u128 need=prod; int ok=1; for(int j=0;j<slots-d;j++){ if(i+j>=npl){ fprintf(stderr,"prime table too small\n"); exit(1);} if(need>lim/pl[i+j]){ok=0;break;} need*=pl[i+j]; } if(!ok)break;
    u128 pp=prod; i128 a=1,b=0; for(;;){ if(pp>lim/pl[i])break; pp*=pl[i]; i128 na=a*ga[i]-b*gb[i], nb=a*gb[i]+b*ga[i]; a=na;b=nb;
      u128 nd=pp; int ok2=1; for(int j=1;j<slots-d;j++){ if(nd>lim/pl[i+j]){ok2=0;break;} nd*=pl[i+j]; } if(!ok2)break;
      A[d]=a;B[d]=b; dfs1(i+1,pp,d+1,lim); } } }
static void dfs2(int idx,u128 prod,int d,u128 lim){ if(d==n){ if(prod<=XL)return; cand2++; if(countonly)return; if(prod>4){ u64 q=isqrt128(prod-4); if((u128)q*q==prod-4&&mr(q)){ valid2++; printf("VALID m="); pr128(prod); printf(" mod10=%d (type ii)\n",(int)(prod%10)); fflush(stdout); upd(&best2,prod); } } return; }
  for(int i=idx;i<npl;i++){ u128 need=prod; int ok=1; for(int j=0;j<n-d;j++){ if(i+j>=npl){ fprintf(stderr,"prime table too small (2)\n"); exit(1);} if(need>lim/pl[i+j]){ok=0;break;} need*=pl[i+j]; } if(!ok)break;
    u128 pp=prod; for(;;){ if(pp>lim/pl[i])break; pp*=pl[i]; u128 nd=pp; int ok2=1; for(int j=1;j<n-d;j++){ if(nd>lim/pl[i+j]){ok2=0;break;} nd*=pl[i+j]; } if(!ok2)break; dfs2(i+1,pp,d+1,lim); } } }
int main(int argc,char**argv){ n=atoi(argv[1]); X=parse(argv[2]); u64 PL=20000000; if(argc>3)XL=parse(argv[3]); if(argc>4)countonly=1; sieve(PL);
  pl=malloc(8*(PL/8+100)); ga=malloc(8*(PL/8+100)); gb=malloc(8*(PL/8+100));
  for(u64 p=5;p<=PL;p+=4) if(isp(p)){ pl[npl]=p; for(u64 a=1;a*a<p;a++){ u64 b=isqrt(p-a*a); if(b*b==p-a*a){ga[npl]=a;gb[npl]=b;break;} } npl++; }
  slots=n-1; u128 mn=1; for(int j=0;j<slots-1;j++)mn*=pl[j]; if(X/2/mn+10>PL){ fprintf(stderr,"need larger PL\n"); return 1; }
  dfs1(0,1,0,X/2); u128 mn2=1; for(int j=0;j<n-1;j++)mn2*=pl[j]; if(X/mn2+10>PL){ fprintf(stderr,"type2 need larger PL\n"); return 1; } dfs2(0,1,0,X);
  u128 best=best1; if(best2&&(best==0||best2<best))best=best2;
  printf("n=%d LO=",n); pr128(XL); printf(" HI="); pr128(X); printf("%s: type(i) candidates=%llu valid=%llu (of which 5-free: %llu) least=",countonly?" COUNT ONLY":"",(unsigned long long)cand1,(unsigned long long)valid1,(unsigned long long)validno5); pr128(best1); printf(" | least with 5|m: "); pr128(best5); printf(", least 5-free: "); pr128(bestno5);
  printf(" | type(ii) candidates=%llu valid=%llu least=",(unsigned long long)cand2,(unsigned long long)valid2); pr128(best2); printf(" | a(n)="); pr128(best); printf(" (mod 10 = %d)\n",(int)(best%10));
  printf("SLICE COMPLETE "); pr128(XL); printf(" "); pr128(X); printf("\n"); return 0; }
