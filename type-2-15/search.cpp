#define SEARCH
#include "join.cpp"
#ifdef _MSC_VER
#include <intrin.h>
int bit(Mask m){unsigned long v;_BitScanForward64(&v,m);return v;}
#else
int bit(Mask m){return __builtin_ctzll(m);}
#endif
struct Option{Mask ab,ac,bc;int v[6][3];};
struct Task{int j,a,b,c;vector<Option> opt;const Option* pick;};
Task tasks[22];
int nt;
Mask avail[5][5];
const Mask all=(Mask(1)<<36)-1;
long long nodes,finals,rnodes;
long stop;
vector<array<int,5>> solution;
void record(){
 ofstream f("solution.txt");
 auto block=[&](array<int,5> b){
  string word(30,'0');
  for(int i=0;i<5;i++)for(int j=0;j<6;j++)if(b[i]>>j&1)word[6*i+j]='1';
  f<<word<<"\n";
 };
 for(auto b:solution)block(b);
 for(int i=0;i<nt;i++){
  auto &t=tasks[i];
  for(int l=0;l<mult[t.j];l++){
   auto v=t.pick->v[l];
   array<int,5>b={};b[t.a]=v[0];b[t.b]=v[1];b[t.c]=v[2];block(b);
  }
 }
 f.close();cout<<"FOUND"<<endl;exit(0);
}
int adj[5][6][5];
void rainbow(int left){
 ++rnodes;if(!left)record();
 // choose the first uncovered edge of colors 0 and 1
 int i=0;while(i<6&&!adj[0][i][1])++i;assert(i<6);
 int j=bit(adj[0][i][1]);
 int c=adj[0][i][2]&adj[1][j][2];
 int d=adj[0][i][3]&adj[1][j][3];
 int e=adj[0][i][4]&adj[1][j][4];
 if(!d||!e)return;
 for(;c;c&=c-1){
  int k=bit(c);
  for(int u=d&adj[2][k][3];u;u&=u-1){
   int l=bit(u);
   for(int z=e&adj[2][k][4]&adj[3][l][4];z;z&=z-1){
    int m=bit(z);int p[]={i,j,k,l,m};
    solution.push_back({1<<i,1<<j,1<<k,1<<l,1<<m});
    for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)adj[a][p[a]][b]^=1<<p[b];
    rainbow(left-1);
    for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)adj[a][p[a]][b]^=1<<p[b];
    solution.pop_back();
   }
  }
 }
}
void go(int pos){
 if(((++nodes)&65535)==0&&clock()>stop)throw 1;
 if(pos==nt){
  ++finals;
  for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)for(int i=0;i<6;i++)adj[a][i][b]=(avail[a][b]>>(6*i))&63;
  // Necessary for every edge to be extendible to a transversal.
  for(int a=0;a<3;a++)for(int b=a+1;b<4;b++)for(int i=0;i<6;i++)
   for(int vs=adj[a][i][b];vs;vs&=vs-1){
    int j=bit(vs);
    for(int c=b+1;c<5;c++)if(!(adj[a][i][c]&adj[b][j][c]))return;
   }
  rainbow(mult[rb]);return;
 }
 int best=10000000,which=-1;
 for(int i=pos;i<nt;i++){
  Task &t=tasks[i];int ct=0;
  Mask ab=~avail[t.a][t.b],ac=~avail[t.a][t.c],bc=~avail[t.b][t.c];
  for(auto& o:t.opt)if(!((o.ab&ab)|(o.ac&ac)|(o.bc&bc))&&++ct>=best)break;
  if(!ct)return;
  if(ct<best){which=i;best=ct;if(ct==1)break;}
 }
 swap(tasks[pos],tasks[which]);
 auto& t=tasks[pos];
 auto &ab=avail[t.a][t.b],&ac=avail[t.a][t.c],&bc=avail[t.b][t.c];
 for(auto& o:t.opt)if(!((o.ab&~ab)|(o.ac&~ac)|(o.bc&~bc))){
  ab^=o.ab;ac^=o.ac;bc^=o.bc;t.pick=&o;
  go(pos+1);
  ab^=o.ab;ac^=o.ac;bc^=o.bc;
 }
 swap(tasks[pos],tasks[which]);
}
void attempt(){
 if((count5&1023)==1&&clock()>stop)throw 1;
 for(auto& r:avail)for(auto& z:r)z=all;
 nt=0;
 for(int m=1;m<=6;m++)for(int j=0;j<w;j++)if(j!=rb&&mult[j]==m){
  int q[5],k=0;
  for(int i=0;i<5;i++)if(shape[j][i])q[k++]=i;
  assert(k==3);
  auto &t=tasks[nt++];
  t.j=j;int a=t.a=q[0],b=t.b=q[1],c=t.c=q[2];t.opt.clear();
  auto &u=pcs[a][selected[a]].s[j];auto v=pcs[b][selected[b]].s[j],y=pcs[c][selected[c]].s[j];
  Option o={};
  do{
   o.ab=0;bool good=true;
   for(int i=0;i<m;i++){
    Mask z=rect[u[i]][v[i]];
    if(z&(o.ab|~avail[a][b])){good=false;break;}o.ab|=z;
   }
   if(!good)continue;
   do{
    o.ac=o.bc=0;good=true;
    for(int i=0;i<m;i++){
     Mask z=rect[u[i]][y[i]],r=rect[v[i]][y[i]];
     if((z&(o.ac|~avail[a][c]))|(r&(o.bc|~avail[b][c]))){good=false;break;}
     o.ac|=z;o.bc|=r;
     o.v[i][0]=u[i];o.v[i][1]=v[i];o.v[i][2]=y[i];
    }
    if(good&&id==24&&a==0){
     // At each nonzero color the piece stabilizer induces S3 on the
     // three doubletons in its unique (2,2,1) shape as a double.
     auto &l=shape[j][b]==2?v:y;
     if(!is_sorted(l.begin(),l.end()))good=false;
    }
    if(good)t.opt.push_back(o);
   }while(next_permutation(y.begin(),y.end()));
  }while(next_permutation(v.begin(),v.end()));
  if(t.opt.empty())return;

 }
 go(0);
}
void verify24(){
 // The action used below fixes all the other lists setwise.
 for(int a=1;a<5;a++){
  assert(pcs[a].size()==1);
  auto &p=pcs[a][0];int j=-1;
  for(int k=0;k<w;k++)if(shape[k][a]==2){
   assert(j<0&&shape[k][0]==2&&mult[k]==3);j=k;
  }
  assert(j>=0);
  set<vector<int>> images;
  for(auto& g:group){
   bool good=true;
   for(int k=0;k<w;k++){
    auto r=p.s[k];for(auto& m:r)m=g[m];sort(r.begin(),r.end());
    if(r!=p.s[k])good=false;
   }
   if(good){auto v=p.s[j];for(auto& m:v)m=g[m];images.insert(v);}
  }
  assert(images.size()==6);
 }
}
int main(int argc,char**argv){
 assert(argc==4);initgroup();ifstream in("profiles.txt");
 while(readcase(in))if(id>=atoi(argv[1])&&id<=atoi(argv[2])&&id>=2){
  auto start=clock();stop=start+int(atof(argv[3])*CLOCKS_PER_SEC);
  catalog();decode();if(id==24)verify24();filter();Domains d;bool valid=true;
  for(int a=0;a<5;a++){
   for(int i=0;i<(int)pcs[a].size();i++)d[a].push_back(i);
   if(d[a].empty())valid=false;
  }
  count5=nodes=finals=rnodes=0;
  try{if(valid)cliques(d,0);cout<<"exhausted ";}
  catch(int){cout<<"limit ";}
  cout<<id<<" "<<count5<<" "<<nodes<<" "<<finals<<" "<<rnodes<<" "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
 }
}


