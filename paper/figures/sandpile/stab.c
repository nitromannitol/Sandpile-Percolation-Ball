/* Stabilize n grains at the center of a box of Z^2, either on all bonds
   or on the open bonds of bond percolation with parameter p.
   Usage: stab L n p seed out   (p >= 1 means all bonds open)
   Writes the box side, then int8 heights (-1 off the cluster of the center),
   then int64 toppling counts, row by row. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static uint64_t s[2];
static uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static uint64_t next(void){uint64_t s0=s[0],s1=s[1],r=s0+s1;s1^=s0;s[0]=rotl(s0,55)^s1^(s1<<14);s[1]=rotl(s1,36);return r;}
static double unif(void){return (next()>>11)*(1.0/9007199254740992.0);}

int main(int argc,char**argv){
  int L=atoi(argv[1]); long long n=atoll(argv[2]); double p=atof(argv[3]);
  s[0]=0x9E3779B97F4A7C15ULL^(uint64_t)atoll(argv[4]); s[1]=0xBF58476D1CE4E5B9ULL; for(int i=0;i<20;i++)next();
  int W=2*L+1; long N=(long)W*W;
  unsigned char *rt=calloc(N,1),*up=calloc(N,1),*deg=calloc(N,1),*in=calloc(N,1),*cl=calloc(N,1);
  int64_t *eta=calloc(N,8),*odo=calloc(N,8);
  for(int i=0;i<W;i++)for(int j=0;j<W;j++){long k=(long)i*W+j;
    if(j+1<W) rt[k]=(p>=1)||unif()<p;
    if(i+1<W) up[k]=(p>=1)||unif()<p;}
  for(int i=0;i<W;i++)for(int j=0;j<W;j++){long k=(long)i*W+j;
    if(rt[k]){deg[k]++;deg[k+1]++;}
    if(up[k]){deg[k]++;deg[k+W]++;}}
  long *st=malloc(N*sizeof(long)); long top=0; long o=(long)L*W+L;
  /* cluster of the center */
  cl[o]=1; st[top++]=o; long csize=0; int touches=0;
  while(top){long k=st[--top]; csize++; int i=k/W,j=k%W; if(i==0||j==0||i==W-1||j==W-1)touches=1;
    long nb[4]; int m=0;
    if(j+1<W&&rt[k])nb[m++]=k+1; if(j>0&&rt[k-1])nb[m++]=k-1;
    if(i+1<W&&up[k])nb[m++]=k+W; if(i>0&&up[k-W])nb[m++]=k-W;
    for(int a=0;a<m;a++) if(!cl[nb[a]]){cl[nb[a]]=1;st[top++]=nb[a];}}
  fprintf(stderr,"cluster size %ld touches boundary %d\n",csize,touches);
  if(!touches){fprintf(stderr,"center not in the spanning cluster\n");return 1;}
  eta[o]=n; top=0; st[top++]=o; in[o]=1; long long pops=0; int maxr=0;
  while(top){long k=st[--top]; in[k]=0; pops++;
    int d=deg[k]; if(eta[k]<d) continue;
    int64_t t=eta[k]/d; eta[k]-=t*d; odo[k]+=t;
    int i=k/W,j=k%W; int r=abs(i-L)>abs(j-L)?abs(i-L):abs(j-L); if(r>maxr)maxr=r;
    if(i==0||j==0||i==W-1||j==W-1){fprintf(stderr,"reached the boundary\n");return 1;}
    long nb[4]; int m=0;
    if(rt[k])nb[m++]=k+1; if(rt[k-1])nb[m++]=k-1;
    if(up[k])nb[m++]=k+W; if(up[k-W])nb[m++]=k-W;
    for(int a=0;a<m;a++){long y=nb[a]; eta[y]+=t; if(eta[y]>=deg[y]&&!in[y]){in[y]=1;st[top++]=y;}}}
  fprintf(stderr,"pops %lld max toppled radius %d\n",pops,maxr);
  FILE*f=fopen(argv[5],"wb"); fwrite(&W,4,1,f);
  for(long k=0;k<N;k++){signed char h=cl[k]?(signed char)eta[k]:-1; fwrite(&h,1,1,f);}
  fwrite(odo,8,N,f); fclose(f); return 0;}
