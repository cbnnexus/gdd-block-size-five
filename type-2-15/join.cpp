#define JOIN
#include "catalog.cpp"
using Mask=unsigned long long;
struct Piece{ vector<int> s[22]; };
vector<Piece> pcs[5];
int rb;
Mask rect[64][64];
void decode(){
 for(int a=0;a<64;a++)for(int b=0;b<64;b++){
  Mask m=0;for(int i=0;i<6;i++)if(a>>i&1)m|=Mask(b)<<(6*i);
  rect[a][b]=m;
 }
 for(int i=0;i<5;i++){
  pcs[i].clear();
  for(auto& h:cat[i]){
   Piece p;
   int pos=0;
   for(int j=0;j<w;j++){
    if(shape[j][i]){
     p.s[j].assign(h.begin()+pos,h.begin()+pos+mult[j]);pos+=mult[j];
    }else p.s[j].resize(mult[j],0);
   }
   pcs[i].push_back(p);
  }
 }
 for(rb=0;rb<w;rb++)if(*max_element(shape[rb],shape[rb]+5)==1)break;
 assert(rb<w);
}
bool possible(const Piece& a,const Piece& b,const vector<int>& tasks,int t,Mask used){
 if(t==(int)tasks.size())return true;
 int j=tasks[t];auto& u=a.s[j];auto v=b.s[j];
 do{
  Mask m=used; bool ok=true;
  for(int i=0;i<mult[j];i++){
   Mask z=rect[u[i]][v[i]];
   if(m&z){ok=false;break;}
   m|=z;
  }
  if(ok&&possible(a,b,tasks,t+1,m))return true;
 }while(next_permutation(v.begin(),v.end()));
 return false;
}
vector<vector<char>> ok[5][5];
void filter(){
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++){
  vector<int> tasks;
  for(int j=0;j<w;j++)if(j!=rb&&shape[j][a]&&shape[j][b])tasks.push_back(j);
  sort(tasks.begin(),tasks.end(),[=](int i,int j){return mult[i]<mult[j];});
  ok[a][b].assign(pcs[a].size(),vector<char>(pcs[b].size()));
  ok[b][a].assign(pcs[b].size(),vector<char>(pcs[a].size()));
  for(int i=0;i<(int)pcs[a].size();i++)for(int j=0;j<(int)pcs[b].size();j++)
   ok[a][b][i][j]=ok[b][a][j][i]=possible(pcs[a][i],pcs[b][j],tasks,0,0);
 }
}
using Domains=array<vector<int>,5>;
long long count5;
void attempt(); int selected[5];
void cliques(const Domains& dom,int depth){
 if(depth==5){++count5;attempt();return;}
 int a=-1;
 for(int i=0;i<5;i++)if(!dom[i].empty()&&(a<0||dom[i].size()<dom[a].size()))a=i;
 for(int u:dom[a]){
  selected[a]=u;Domains d;
  bool feasible=true;
  for(int b=0;b<5;b++)if(b!=a&&!dom[b].empty()){
   for(int v:dom[b])if(ok[a][b][u][v])d[b].push_back(v);
   if(d[b].empty()){feasible=false;break;}
  }
  if(feasible)cliques(d,depth+1);

 }
}
#ifndef SEARCH
void attempt(){}
int main(){
 initgroup();ifstream in("profiles.txt");
 while(readcase(in))if(id>=2){
  catalog();decode();filter();Domains d;bool valid=true;
  for(int a=0;a<5;a++){
   for(int i=0;i<(int)pcs[a].size();i++)d[a].push_back(i);
   if(d[a].empty())valid=false;
  }
  count5=0;if(valid)cliques(d,0);
  cout<<id<<" "<<count5<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
  if(clock()>30*CLOCKS_PER_SEC)return 1;
 }
}
#endif
