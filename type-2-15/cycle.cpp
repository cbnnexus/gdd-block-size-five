// Profile 28. Indices are mod 5. S_{i+1} uses an edge of T_i, one
// point of color i+1, and an edge of U_{i+2}.
#define SEARCH
#include "join.cpp"
#include <unordered_map>
#include <map>
using Perm=array<int,6>;
Perm T[5],U[5],permList[720];
int encode(Perm a){int k=0;for(int i:a)k=6*k+i;return k;}
int pidx[46656];
int comp[720][720];
int loc[5],which[5];
struct Choice {int p; Mask d;};
vector<Choice> dd[5];
Mask DD[5],R[5];
using Relation=vector<pair<int,int>>;
using Table=unordered_map<Mask,Relation>;
map<pair<Perm,Perm>,Table> cache;

long long checked,partial,full,rcount,joins;
long deadline;
Mask productMask(Perm a,Perm b){
 Mask m=0;
 for(int i=0;i<6;i++){
  Mask q=rect[a[i]][b[i]];
  if(m&q)return 0;
  m|=q;
 }
 return m;
}
const Mask ALL=(Mask(1)<<36)-1;
void adjacencyTable(int i){
 int j=(i+1)%5;
 auto& table=cache[{T[i],U[j]}];
 if(!table.empty())return;
 Mask A[720]={},B[720]={};
 for(int k=0;k<720;k++)for(int t=0;t<6;t++){
  A[k]|=rect[1<<t][U[j][permList[k][t]]];
  B[k]|=rect[T[i][permList[k][t]]][1<<t];
 }
 for(int a=0;a<720;a++)for(int b=0;b<720;b++)
  if(!(A[a]&B[b]))table[ALL^(A[a]|B[b])].push_back({a,b});
}
vector<Perm> stab[5];
void initPiece(int i){
 // Select the two lists in the exact order used by catalog.
 for(int j=0;j<w;j++)if(shape[j][i]==2){
  int s=0;while(shape[j][s]!=1)++s;
  auto &v=pcs[i][loc[i]].s[j];
  auto &dest=s==(i+1)%5?T[i]:U[i];
  assert(s==(i+1)%5||s==(i+4)%5);
  copy(v.begin(),v.end(),dest.begin());

 }
 auto &piece=pcs[i][loc[i]];
 for(int j=0;j<w;j++)if(shape[j][i]==1&&j!=rb)
  assert(piece.s[j]==vector<int>({1,2,4,8,16,32}));
 for(int b=0;b<6;b++){
  int l=0,r=0;for(int m:T[i])l+=m>>b&1;for(int m:U[i])r+=m>>b&1;
  assert(l==2&&r==2);
 }
 stab[i].clear();
 for(auto& g:group){
  Perm t=T[i],u=U[i],r;
  for(int l=0;l<6;l++){t[l]=g[t[l]];u[l]=g[u[l]];}
  auto y=u;
  sort(t.begin(),t.end());sort(u.begin(),u.end());
  if(t!=T[i]||u!=U[i])continue;
  for(int l=0;l<6;l++)r[l]=int(find(u.begin(),u.end(),y[l])-u.begin());
  stab[i].push_back(r);
 }
}
void ddList(int i){
 int j=(i+2)%5;
 dd[i].clear();
 for(int k=0;k<720;k++){
  Perm p=permList[k],v;bool ok=true;
  if(j!=0)for(auto& g:stab[j]){
   Perm q;for(int t=0;t<6;t++)q[t]=g[p[t]];
   if(q<p){ok=false;break;}
  }
  if(!ok)continue;
  for(int t=0;t<6;t++)v[t]=U[j][p[t]];
  auto m=productMask(T[i],v);
  if(m)dd[i].push_back({k,ALL^m});
 }
}
int bitpos(int m){int k=0;while(!(m>>k&1))k++;return k;}
struct Arc{int a,b;Mask r;};
using Arcs=vector<Arc>;
Arcs rel[5];
void relation(int i,Arcs& out){
 // Rainbow edges between i and i+1 must factor through i+3.
 int j=(i+1)%5,k=(i+3)%5;
 auto& table=cache[{T[i],U[j]}];
 Mask opt[6][2];
 for(int t=0;t<6;t++){
  int p=int(DD[k]>>(6*t))&63,q=0;
  for(int z=0;z<6;z++)if((DD[j]>>(6*z+t))&1)q|=1<<z;
  int a=p&-p,b=p^a,c=q&-q,d=q^c; assert(a&&b&&c&&d&&!(b&(b-1))&&!(d&(d-1)));
  opt[t][0]=rect[a][c]|rect[b][d];opt[t][1]=rect[a][d]|rect[b][c];
 }
 out.clear();
 for(int f=0;f<64;f++){
  Mask m=0;int t=0;
  for(;t<6;t++){
   Mask z=opt[t][(f>>t)&1];
   if(m&z)break;
   m|=z;
  }
  if(t!=6)continue;
  auto a=table.find(m);
  if(a!=table.end())for(auto e:a->second)out.push_back({e.first,e.second,m});
 }
}
int singleP[5];
void finish(){
 ++full;
 // Exact cover of the 120 required cross pairs by 12 transversals.
 struct Trans{array<Mask,2> m;Perm a;};
 vector<Trans> tr;
 int indices[5][5][36]={};int z=0;
 for(int i=0;i<5;i++)for(int d=1;d<=2;d++){
  int j=(i+d)%5;
  Mask m=d==1?R[i]:DD[i];
  for(int t=0;t<36;t++)if(m>>t&1)indices[i][j][t]=++z;
 }
 assert(z==120);
 for(int code=0;code<7776;code++){
  Perm a={};int tmp=code;for(int i=0;i<5;i++){a[i]=tmp%6;tmp/=6;}
  array<Mask,2> m={};bool ok=true;
  for(int i=0;i<5&&ok;i++)for(int d=1;d<=2;d++){
   int j=(i+d)%5,v=indices[i][j][6*a[i]+a[j]];
   if(!v){ok=false;break;}
   m[(v-1)/60]|=Mask(1)<<((v-1)%60);
  }
  if(ok)tr.push_back({m,a});
 }
 vector<Perm> path;
 auto rec=[&](auto&& self,array<Mask,2> rem)->void{
  if(!(rem[0]|rem[1])){
   ofstream f("solution.txt");
   for(auto& a:path){string s(30,'0');for(int i=0;i<5;i++)s[i*6+a[i]]='1';f<<s<<"\n";}
   for(int i=0;i<5;i++)for(int v=0;v<6;v++){
    int j=(i+1)%5,k=(i+2)%5;
    int u=permList[singleP[j]][v];string s(30,'0');s[j*6+v]='1';
    for(int b=0;b<6;b++){
     if(T[i][u]>>b&1)s[i*6+b]='1';
     if(U[k][permList[which[i]][u]]>>b&1)s[k*6+b]='1';
    }
    f<<s<<"\n";
   }
   f.close();cout<<"FOUND"<<endl;exit(0);
  }
  int d=rem[0]?0:1; Mask b=rem[d]&-rem[d];
  for(auto& a:tr)if((a.m[d]&b)&&!(a.m[0]&~rem[0])&&!(a.m[1]&~rem[1])){
   path.push_back(a.a);self(self,{rem[0]^a.m[0],rem[1]^a.m[1]});path.pop_back();
  }
 };
 rec(rec,{(Mask(1)<<60)-1,(Mask(1)<<60)-1});
}
void joincycle(int s,int step,int target){
 int i=(s+step)%5;
 int a=step?comp[which[(i+4)%5]][singleP[i]]:-1;
 for(auto &e:rel[i])if(a==-1||a==e.a){
  int j=(i+1)%5;
  R[i]=e.r;singleP[j]=e.b;
  if(step==4){if(comp[which[i]][e.b]==target)finish();}
  else joincycle(s,step+1,step?target:e.a);
 }
}
void enumerateDD(int pos){
 if(pos==5){
  ++checked;int s=0;
  for(int i=0;i<5;i++)if(rel[i].size()<rel[s].size())s=i;
  joincycle(s,0,0);return;
 }
 int i=2*pos%5;
 for(auto& e:dd[i]){
  if((++partial&65535)==0&&clock()>deadline)throw 1;
  DD[i]=e.d;which[i]=e.p;
  // adjacent DD edges i-2 and i determine relation i-3
  if(pos>=1){int r=(i+2)%5;relation(r,rel[r]);if(rel[r].empty())continue;}
  if(pos==4){relation(2,rel[2]);if(rel[2].empty())continue;}
  enumerateDD(pos+1);
 }
}
void attempt(){}
int main(int argc,char**argv){
 assert(argc==2);deadline=int(atof(argv[1])*CLOCKS_PER_SEC);
 initgroup();ifstream in("profiles.txt");
 while(readcase(in)&&id!=28){}
 assert(id==28);catalog();decode();
 int k=0;Perm p={0,1,2,3,4,5};
 do{permList[k]=p;pidx[encode(p)]=k++;}while(next_permutation(p.begin(),p.end()));
 for(int a=0;a<720;a++)for(int b=0;b<720;b++){
  Perm x;for(int i=0;i<6;i++)x[i]=permList[a][permList[b][i]];
  comp[a][b]=pidx[encode(x)];
 }
 try{
  for(int code=0;code<243;code++){
   int z=code;
   for(int i=0;i<5;i++){loc[i]=z%3;z/=3;assert(pcs[i].size()==3);initPiece(i);}
   for(int i=0;i<5;i++){adjacencyTable(i);ddList(i);}
   enumerateDD(0);
   if(code%20==0)cout<<code<<" "<<partial<<" "<<checked<<" "<<full<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
  }
  cout<<"exhausted ";
 }catch(int){cout<<"limit ";}
 cout<<partial<<" "<<checked<<" "<<full<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
}


