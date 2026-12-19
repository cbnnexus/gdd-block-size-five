// One color of a balanced profile. Point names 0..5. All same-shape
// blocks are unordered until we try to join different colors.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
#include <set>
#include <string>
#include <ctime>
using namespace std;
using Row=array<int,22>;
int id,n[5],w,shape[22][5],mult[22],x;
vector<Row> D[5];
Row leftsum,pt[6];
int ids[6],mate[6];
bool edge[6][6];
vector<int> parts[22];
set<string> cat[5];
int types,pairs;
vector<array<int,64>> group;
void initgroup(){
 int a[6]={0,1,2,3,4,5};
 do{
  bool ok=true;
  for(int i=0;i<6;i++)if(a[i^1]!=(a[i]^1))ok=false;
  if(!ok)continue;
  array<int,64> b={};
  for(int i=0;i<64;i++)for(int j=0;j<6;j++)if(i>>j&1)b[i]|=1<<a[j];
  group.push_back(b);
 }while(next_permutation(a,a+6));
}
void save(){
 int map[6]={},z=0;
 for(int i=0;i<6;i++)if(i<mate[i]){map[i]=z++;map[mate[i]]=z++;}
 vector<vector<int>> rows;
 for(int j=0;j<w;j++)if(shape[j][x]){
  vector<int> r;
  if(shape[j][x]==1){
   for(int i=0;i<6;i++)for(int m=0;m<pt[i][j];m++)r.push_back(1<<map[i]);
  }else for(int a:parts[j]){
   int b=0;for(int i=0;i<6;i++)if(a>>i&1)b|=1<<map[i];r.push_back(b);
  }
  assert(r.size()==mult[j]);
  rows.push_back(r);
 }
 string best;
 for(auto& g:group){
  string key;
  for(auto& r:rows){
   int k=(int)key.size();
   for(int v:r)key.push_back(char(g[v]));
   sort(key.begin()+k,key.end());
  }
  if(best.empty()||key<best)best=key;
 }
 cat[x].insert(best);
}
void inside(int todo){
 if(!todo){save();return;}
 int i=-1,j=-1,best=100;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(edge[a][b]){
  int val=0;
  for(int k=0;k<w;k++)if(shape[k][x]>1&&pt[a][k]&&pt[b][k])val++;
  if(!val)return;
  if(val<best){i=a;j=b;best=val;}
 }
 edge[i][j]=edge[j][i]=false;
 for(int k=0;k<w;k++)if(shape[k][x]>1&&pt[i][k]&&pt[j][k]){
  --pt[i][k];--pt[j][k];
  int m=(1<<i)|(1<<j);
  if(shape[k][x]==2){
   parts[k].push_back(m);inside(todo-1);parts[k].pop_back();
  }else for(int l=0;l<6;l++)if(edge[i][l]&&edge[j][l]&&pt[l][k]){
   --pt[l][k];edge[i][l]=edge[l][i]=edge[j][l]=edge[l][j]=false;
   parts[k].push_back(m|(1<<l));inside(todo-3);parts[k].pop_back();
   ++pt[l][k];edge[i][l]=edge[l][i]=edge[j][l]=edge[l][j]=true;
  }
  ++pt[i][k];++pt[j][k];
 }
 edge[i][j]=edge[j][i]=true;
}
void partners(){
 int i=0;while(i<6&&mate[i]!=-1)i++;
 if(i==6){
  ++pairs;
  for(int i=0;i<6;i++)for(int j=0;j<6;j++)edge[i][j]=i!=j&&mate[i]!=j;
  inside(12);
  return;
 }
 int prev=-1;
 for(int j=i+1;j<6;j++)if(mate[j]==-1&&ids[j]!=prev){
  prev=ids[j];mate[i]=j;mate[j]=i;partners();mate[i]=mate[j]=-1;
 }
}
void choose(int pos,int lo){
 if(pos==6){types++;partners();return;}
 for(int i=lo;i<(int)D[x].size();i++){
  auto& a=D[x][i];bool ok=true;
  for(int j=0;j<w;j++)if(a[j]>leftsum[j]){ok=false;break;}
  if(!ok)continue;
  ids[pos]=i;pt[pos]=a;
  for(int j=0;j<w;j++)leftsum[j]-=a[j];
  choose(pos+1,i);
  for(int j=0;j<w;j++)leftsum[j]+=a[j];
 }
}
bool readcase(istream& in){
 if(!(in>>id))return false;
 for(int& t:n)in>>t;
 in>>w;
 for(int j=0;j<w;j++){
  for(int& t:shape[j])in>>t;
  in>>mult[j];
 }
 for(auto& v:D){
  int d;in>>d;v.clear();v.resize(d);
  for(auto& a:v)for(int j=0;j<w;j++)in>>a[j];
 }
 return true;
}
void catalog(){
 for(x=0;x<5;x++){
  types=pairs=0;
  fill(mate,mate+6,-1);
  cat[x].clear();
  for(int j=0;j<w;j++)leftsum[j]=shape[j][x]*mult[j];
  choose(0,0);
 }
}
#ifndef JOIN
int main(){
 initgroup();ifstream in("profiles.txt");
 while(readcase(in))if(id>=2){
  catalog();cout<<id;
  for(auto& c:cat)cout<<" "<<c.size();
  cout<<endl;
  if(clock()>20*CLOCKS_PER_SEC)return 1;
 }
}
#endif
