// Profile 1. A,B,C,D,E have 10,8,6,4,2 points respectively.
// First build all blocks on CDE, then add B and A one point at a time.
#include <iostream>
#include <fstream>
#include <array>
#include <algorithm>
#include <cassert>
#include <vector>
#include <ctime>
#ifdef _MSC_VER
#include <intrin.h>
#endif
using namespace std;
using M=unsigned long long;
int low(M x){
#ifdef _MSC_VER
 unsigned long v;_BitScanForward64(&v,x);return v;
#else
 return __builtin_ctzll(x);
#endif
}
int row[42],tag[42],w;
int countT[]={2,2,2,8,4,8,8,4,4};
long long projs;
long deadline;
struct Layer{
 int n,req[9],cap[42],to[20][42],len[20];
 vector<M> options[42];
 M conflicts[42],path[10];
 long long nodes,solutions,opts;
 void partitions(int rem,M m,int r){
  if(!rem){
   if(r!=7)return;
   opts++;
   for(M t=m;t;t&=t-1)options[low(t)].push_back(m);
   return;
  }
  if(r>=7)return;
  int x=low(rem);
  for(int k=0;k<len[x];k++){
   int i=to[x][k];
   if(!(row[i]&~rem))partitions(rem^row[i],m|(M(1)<<i),r+1);
  }
 }
 void dfs(int p,int pivot,int start);
 void run(int points){
  fill(len,len+points,0);
  for(int i=0;i<42;i++){
   cap[i]=req[tag[i]];options[i].clear();
   if(cap[i])for(int t=row[i];t;t&=t-1){
    int x=low(t);to[x][len[x]++]=i;
   }
  }
  partitions((1<<points)-1,0,0);
  dfs(0,-1,0);
 }
} A,B;
void Layer::dfs(int p,int pivot,int start){
 if(((++nodes)&65535)==0&&clock()>deadline)throw 1;
 if(p==n){
  ++solutions;
  if(n==8){
   for(int i=0;i<n;i++)for(M t=path[i];t;t&=t-1)row[low(t)]|=1<<(12+i);
   A.run(20);
   for(int& m:row)m&=4095;
  }else{
   ofstream f("solution.txt");
   for(int i=0;i<42;i++){
    string s(30,'0');for(int j=0;j<20;j++)if(row[i]>>j&1)s[j]='1';
    for(int j=0;j<10;j++)if(path[j]>>i&1)s[20+j]='1';
    f<<s<<"\n";
   }
   f.close();cout<<"FOUND"<<endl;exit(0);
  }
  return;
 }
 if(pivot<0){
  int best=10000000;
  for(int i=0;i<42;i++)if(cap[i]&&int(options[i].size())<best){
   best=int(options[i].size());pivot=i;
  }
  assert(pivot>=0);
 }
 auto& v=options[pivot];
 for(int k=start;k<=(int)v.size()-cap[pivot];k++){
  M b=v[k];bool ok=true;
  for(M t=b;t;t&=t-1){
   int i=low(t);if(!cap[i]||(conflicts[i]&b)){ok=false;break;}
  }
  if(!ok)continue;
  for(M t=b;t;t&=t-1){int i=low(t);--cap[i];conflicts[i]^=b^(M(1)<<i);}
  path[p]=b;
  if(cap[pivot])dfs(p+1,pivot,k+1);else dfs(p+1,-1,0);
  for(M t=b;t;t&=t-1){int i=low(t);++cap[i];conflicts[i]^=b^(M(1)<<i);}
 }
}
void push(int j,int m){tag[w]=j;row[w++]=m;}
int matchD[4];
int edges[4];
bool compatible(int m){
 for(int i=0;i<w;i++){
  int z=row[i]&m;if(z&(z-1))return false;
 }
 return true;
}
void complete(){
 int start=w;
 for(int i=0;i<6;i++)for(int j=i+1;j<10;j++)if(j!=(i^1)&&compatible((1<<i)|(1<<j)))
  push(j<6?5:7,(1<<i)|(1<<j));
 int d[12]={};
 for(int i=0;i<w;i++)for(int t=row[i];t;t&=t-1)d[low(t)]++;
 for(int i=0;i<12;i++){
  if(d[i]>7){w=start;return;}
  for(int j=d[i];j<7;j++)push(i<6?4:i<10?6:8,1<<i);
 }
 assert(w==42);int ct[9]={};for(int j:tag)ct[j]++;
 for(int j=0;j<9;j++)assert(ct[j]==countT[j]);
 ++projs;B.run(12);w=start;
}
void addD(int k,int left){
 if(!left&&k==4){complete();return;}
 if(left>4-k)return;
 for(int i=0;i<6;i++){
  int m=edges[k]|(1<<i);
  if(!compatible(m))continue;
  push(0,m);addD(k+1,left);--w;
  if(left)for(int j=i+1;j<6;j++)if(j!=(i^1)&&compatible(m|(1<<j))){
   push(2,m|(1<<j));addD(k+1,left-1);--w;
  }
 }
}
void enumerate(){
 // E0 misses two C points in distinct pairs. Label these 0 and 2,
 // then name D points by their C partner in the E0 transversals.
 for(int p=1;p<4;p++){
  int k=0;
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if((i^j)!=p)edges[k++]=(1<<(i+6))|(1<<(j+6));
  int first[]={1,3,4,5};
  int a[]={0,1,2,3,4,5};
  do{
   if(a[4]>a[5]||(a[4]^1)==a[5])continue;
   w=0;push(1,1024+5);push(1,2048+(1<<a[4])+(1<<a[5]));
   if(a[4]==0&&a[5]==2)continue;
   bool ok=true;
   for(int i=0;i<4;i++){
    if(a[i]==first[i])ok=false;
    push(3,1024+(1<<(i+6))+(1<<first[i]));
    push(3,2048+(1<<(i+6))+(1<<a[i]));
   }
   if(ok)addD(0,2);
  }while(next_permutation(a,a+6));
 }
}
int main(int argc,char**argv){
 int ca[]={0,0,1,1,1,2,2,3,3},cb[]={2,2,0,1,3,1,2,0,1};
 copy(ca,ca+9,A.req);copy(cb,cb+9,B.req);A.n=10;B.n=8;
 deadline=int(atof(argv[1])*CLOCKS_PER_SEC);
 try{enumerate();cout<<"exhausted ";}catch(int){cout<<"limit ";}
 cout<<projs<<" "<<B.opts<<" "<<B.nodes<<" "<<B.solutions<<" "<<A.opts<<" "<<A.nodes<<" "<<A.solutions<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
