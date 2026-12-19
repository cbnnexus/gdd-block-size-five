// Profile 0. Omit the 14 points of color zero. Remaining colors in
// cyclic order 1,3,4,2. First 8 rows are transversals.
#include <iostream>
#include <vector>
#include <array>
#include <cassert>
#include <algorithm>
#include <ctime>
#include <fstream>
using namespace std;
using M=unsigned long long;
int row[42],sizeR[42],a[4][8];
int used[16][16];
int cap[42];M partners[42];
vector<M> byrow[42],path;
long long projections,nodes,opts;
long deadline;
void finish(){
 ofstream f("solution.txt");
 for(int i=0;i<42;i++){
  string s(30,'0');for(int j=0;j<16;j++)if(row[i]>>j&1)s[j]='1';
  for(int j=0;j<14;j++)if(path[j]>>i&1)s[16+j]='1';
  f<<s<<"\n";
 }
 f.close();cout<<"FOUND"<<endl;exit(0);
}
int low(M v){
 int n=0;
 while(!(v&1)){v>>=1;n++;}return n;
}
void partitions(int rem,M m,int r){
 if(!rem){
  auto emit=[&](M b){
   ++opts;
   for(int i=0;i<42;i++)if(b>>i&1)byrow[i].push_back(b);
  };
  if(r==7)emit(m);
  if(r==6){emit(m|(M(1)<<40));emit(m|(M(1)<<41));}
  if(r==5)emit(m|(M(3)<<40));
  return;
 }
 if(r>=7)return;
 int bit=rem&-rem;
 for(int j=0;j<40;j++)if((row[j]&bit)&&!(row[j]&~rem))
   partitions(rem^row[j],m|(M(1)<<j),r+1);
}
void solve(int start,int pivot){
 if(((++nodes)&8191)==0&&clock()>deadline)throw 1;
 if(path.size()==14){finish();return;}
 if(pivot<0){
  int best=10000000;
  for(int i=0;i<42;i++)if(cap[i]&&int(byrow[i].size())<best){
   best=int(byrow[i].size());pivot=i;
  }
  assert(pivot>=0);
 }
 auto& v=byrow[pivot];
 for(int k=start;k<=(int)v.size()-cap[pivot];k++){
  M b=v[k];bool ok=true;
  for(M t=b;t;t&=t-1){
   int i=low(t);if(!cap[i]||(partners[i]&b)){ok=false;break;}
  }
  if(!ok)continue;
  for(M t=b;t;t&=t-1){int i=low(t);--cap[i];partners[i]^=b^(M(1)<<i);}
  path.push_back(b);
  if(cap[pivot])solve(k+1,pivot);else solve(0,-1);
  path.pop_back();
  for(M t=b;t;t&=t-1){int i=low(t);++cap[i];partners[i]^=b^(M(1)<<i);}
 }
}
void project(){
 int n=0;
 for(int i=0;i<8;i++){
  row[n]=0;for(int c=0;c<4;c++)row[n]|=1<<a[c][i];sizeR[n++]=4;
 }
 for(int c=0;c<4;c++){
  int f=4*((c+1)%4),seen=0;
  for(int y=f;y<f+4;y++){
   int m=0;
   for(int x=0;x<4;x++)if(!used[4*c+x][y])m|=1<<x;
   if(!(m&3)||!(m&12)||(seen>>m&1))return;
   seen|=1<<m;row[n]=(m<<(4*c))|(1<<y);sizeR[n++]=3;
  }
 }
 for(int i=0;i<8;i++)for(int j=8+4*(i/4);j<12+4*(i/4);j++)if(!used[i][j]){
  row[n]=(1<<i)|(1<<j);sizeR[n++]=2;
 }
 assert(n==40);
 projections++;
 for(int i=0;i<42;i++){byrow[i].clear();cap[i]=5-sizeR[i];}
 partitions(65535,0,0);
 solve(0,-1);
}
void gen(int c,int k,int seen){
 if(c==4){project();return;}
 if(k==8){
  int m=0;
  for(int i=0;i<4;i++)m+=1<<(3*(a[c][2*i]-4*c)),m+=1<<(3*(a[c][2*i+1]-4*c));
  if(m!=1170)return; // 2*(1+8+64+512)
  gen(c+1,0,0);return;
 }
 for(int x=0;x<4;x++){
  if(!(seen>>x&1)&&((x%2&&!(seen>>(x-1)&1))||(x>=2&&!(seen&1))))continue;
  int y=4*c+x;
  bool ok=true;
  for(int i=0;i<c;i++)if(used[a[i][k]][y])ok=false;
  if(!ok)continue;
  for(int i=0;i<c;i++)used[a[i][k]][y]=used[y][a[i][k]]=1;
  a[c][k]=y;gen(c,k+1,seen|(1<<x));
  for(int i=0;i<c;i++)used[a[i][k]][y]=used[y][a[i][k]]=0;
 }
}
int main(int argc,char**argv){
 deadline=int(atof(argv[1])*CLOCKS_PER_SEC);
 for(int k=0;k<8;k++)a[0][k]=k/2;
 try{gen(1,0,0);cout<<"exhausted ";}
 catch(int){cout<<"limit ";}
 cout<<projections<<" "<<opts<<" "<<nodes<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
