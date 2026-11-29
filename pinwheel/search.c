// Pinwheel schedulability by exhaustive DFS over deadline states, plus enumeration of
// hardest instances for Kawamura's conjecture D(A) <= (k^2+1)/(k(k+1)), a1=k.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef __int128 i128;
#define MAXN 16
static int n, a[MAXN];
static u128 *keys; static uint8_t *st; static uint64_t tsize, tmask, nused;
static uint64_t NODELIM=40000000;
static inline u128 pack(const uint16_t*d){u128 k=0;for(int i=0;i<n;i++)k=(k<<12)|d[i];return k;}
static inline void unpack(u128 k,uint16_t*d){for(int i=n-1;i>=0;i--){d[i]=(uint16_t)(k&0xFFF);k>>=12;}}
static inline uint64_t h(u128 k){uint64_t x=(uint64_t)k*0x9E3779B97F4A7C15ULL^(uint64_t)(k>>64)*0xC2B2AE3D27D4EB4FULL;x^=x>>29;x*=0xBF58476D1CE4E5B9ULL;x^=x>>32;return x;}
static int64_t find(u128 k,int*found){uint64_t i=h(k)&tmask;while(st[i]){if(keys[i]==k){*found=1;return i;}i=(i+1)&tmask;}*found=0;return i;}
static int T;
static int feasible(const uint16_t*d){
  for(int t=1;t<=T;t++){int s=0;for(int i=0;i<n;i++)if(d[i]<=t)s+=1+(t-d[i])/a[i];if(s>t)return 0;}
  return 1;
}
// returns 1 schedulable, 0 not, -1 undecided
static uint32_t *stk_slot; static uint8_t *stk_it; static uint8_t (*stk_c)[MAXN]; static uint8_t *stk_nc;
static uint64_t nodes;
int solve(void){
  memset(st,0,tsize); nused=0; nodes=0;
  int mx=a[n-1]; T=2*mx; if(T>160)T=160;
  uint16_t d[MAXN]; for(int i=0;i<n;i++)d[i]=a[i];
  if(!feasible(d))return 0;
  int f; int64_t s=find(pack(d),&f); keys[s]=pack(d); st[s]=1; nused++;
  int64_t sp=0; stk_slot[0]=s; stk_nc[0]=255;
  while(sp>=0){
    uint32_t sl=stk_slot[sp]; unpack(keys[sl],d);
    if(stk_nc[sp]==255){ // generate candidates
      int c=0,ones=0,fj=-1;
      for(int i=0;i<n;i++)if(d[i]==1){ones++;fj=i;}
      if(ones>=2)c=0; else if(ones==1){stk_c[sp][0]=fj;c=1;}
      else{
        for(int i=0;i<n;i++){ if(i>0&&a[i]==a[i-1])continue; stk_c[sp][c++]=i; }
        // sort by d ascending (urgent first)
        for(int x=1;x<c;x++){uint8_t v=stk_c[sp][x];int y=x-1;while(y>=0&&d[stk_c[sp][y]]>d[v]){stk_c[sp][y+1]=stk_c[sp][y];y--;}stk_c[sp][y+1]=v;}
      }
      stk_nc[sp]=c; stk_it[sp]=0;
    }
    if(stk_it[sp]>=stk_nc[sp]){ st[sl]=2; sp--; continue; }
    int j=stk_c[sp][stk_it[sp]++];
    uint16_t e[MAXN]; int ok=1;
    for(int i=0;i<n;i++){ if(i==j)continue; if(d[i]<2){ok=0;break;} e[i]=d[i]-1; }
    if(!ok)continue;
    // j is first of its group; rotate to end of group
    int g=j; while(g+1<n&&a[g+1]==a[j]){e[g]=e[g+1];g++;} e[g]=a[j];
    // (e[j..g-1] were set from d[j+1..g]-1 above since those indices != j)
    if(!feasible(e))continue;
    u128 k=pack(e); int64_t t=find(k,&f);
    if(f){ if(st[t]==1)return 1; else continue; }
    if(++nodes>NODELIM)return -1;
    keys[t]=k; st[t]=1; nused++;
    sp++; stk_slot[sp]=t; stk_nc[sp]=255;
  }
  return 0;
}
static int k_,P,N,shard,nsh; static i128 L,Bnum; static uint64_t cnt=0,tested=0,und=0,bad=0; static int MCAP=120;
static i128 gcd128(i128 x,i128 y){while(y){i128 t=x%y;x=y;y=t;}return x;}
static void test(int*p,int m,i128 slack){ // prefix p[0..m-1], slack=B-D >0 times L
  i128 M=(L+slack-1)/slack; if(M<p[m-1])return;
  cnt++; if((int)(cnt%nsh)!=shard)return;
  int trueM = M>100000000?100000000:(int)M;
  int Mu = trueM>MCAP? MCAP: trueM; if(Mu<p[m-1])Mu=p[m-1];
  if(Mu>trueM)Mu=trueM;
  n=m+1; for(int i=0;i<m;i++)a[i]=p[i]; a[m]=Mu;
  int r=solve(); tested++;
  if(r==0&&Mu<trueM){ // retry with larger caps
    int caps[]={200,255};
    for(int c=0;c<2&&r==0;c++){ int M2=trueM>caps[c]?caps[c]:trueM; if(M2<=a[m])continue; a[m]=M2; r=solve(); if(r==0&&M2==trueM)break; if(r==0&&c==1)r=-2; }
    if(r==0&&a[m]<trueM)r=-2;
  }
  if(r==1)return;
  if(r==0){bad++;printf("UNSCHEDULABLE k=%d:",k_);}
  else {und++;printf("UNDECIDED(%d) k=%d:",r,k_);}
  for(int i=0;i<m;i++)printf(" %d",p[i]); printf(" | lastM=%d usedM=%d nodes=%llu\n",trueM,a[m],(unsigned long long)nodes); fflush(stdout);
}
static void rec(int*p,int m,i128 slack){ // slack = (B - D(p))*L > 0
  test(p,m,slack);
  if(m>=N-1)return;
  for(int x=p[m-1];x<=P;x++){ i128 s2=slack-L/x; if(s2<=0)continue; p[m]=x; rec(p,m+1,s2); }
}
int main(int argc,char**argv){
  tsize=1ULL<<27; tmask=tsize-1; keys=malloc(tsize*sizeof(u128)); st=malloc(tsize);
  stk_slot=malloc((NODELIM+2)*4); stk_it=malloc(NODELIM+2); stk_nc=malloc(NODELIM+2); stk_c=malloc((NODELIM+2)*MAXN);
  if(argc>1&&!strcmp(argv[1],"one")){ n=argc-2; for(int i=0;i<n;i++)a[i]=atoi(argv[i+2]); int r=solve(); printf("result %d nodes %llu\n",r,(unsigned long long)nodes); return 0; }
  k_=atoi(argv[1]);P=atoi(argv[2]);N=atoi(argv[3]);shard=atoi(argv[4]);nsh=atoi(argv[5]); if(argc>6)MCAP=atoi(argv[6]);
  L=1; for(int x=2;x<=P;x++)L=L/gcd128(L,x)*x; L=L/gcd128(L,(i128)k_*(k_+1))*k_*(k_+1);
  Bnum=L/(k_*(k_+1))*(k_*k_+1);
  int p[MAXN]; p[0]=k_; rec(p,1,Bnum-L/k_);
  printf("DONE k=%d P=%d N=%d shard=%d/%d enumerated=%llu tested=%llu unsched=%llu undecided=%llu\n",k_,P,N,shard,nsh,(unsigned long long)cnt,(unsigned long long)tested,(unsigned long long)bad,(unsigned long long)und);
  return 0;
}
