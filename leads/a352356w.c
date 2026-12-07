#include "common.h"
/* window version: n in [n0,n1] */
int main(int argc,char**argv){ i64 n0=atoll(argv[1]),n1=atoll(argv[2]); i64 lo=12*n0+5, M=12*n1+5; unsigned char*c=calloc(n1-n0+1,1);
 for(i64 z=0;9*z*z<=M;z++) for(i64 y=0;9*z*z+5*y*y<=M;y++){ i64 b=9*z*z+5*y*y, yz=y*z; i64 x=0;
   if(b<lo){ double D=(double)yz*(double)yz+8.0*(double)(lo-b); x=(i64)((sqrt(D)-(double)yz)/4.0); if(x<0)x=0; while(x>0 && b+2*x*x+yz*x>=lo)x--; while(b+2*x*x+yz*x<lo)x++; }
   for(;;x++){ i64 v=b+2*x*x+yz*x; if(v>M)break; if(v%12==5){ i64 i=v/12-n0; if(c[i]<255)c[i]++; } } }
 i64 N=n1-n0; int mn=1<<30; i64 am=0; i64 z0=0,le3=0; for(i64 i=0;i<=N;i++){ if(c[i]<mn){mn=c[i];am=i+n0;} if(c[i]==0){printf("ZERO n=%lld\n",i+n0);z0++;} if(c[i]==1)printf("ONE n=%lld\n",i+n0); if(c[i]<=3)le3++; }
 printf("[A352356 window] n=%lld..%lld zeros=%lld min=%d at n=%lld; #a<=3: %lld\n",n0,n1,z0,mn,am,le3); return 0; }
