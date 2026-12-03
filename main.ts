import{readdirSync as rd,readFileSync as rf,mkdirSync as md,writeFileSync as wf}from'node:fs';
const E=e=>({e}),IE=v=>!!v&&typeof v=='object',ty=v=>typeof v,ck=v=>{if(IE(v))throw v;return v},
DV=E('#DIV/0!'),VL=E('#VALUE!'),RF=E('#REF!'),NM=E('#NAME?'),NA=E('#N/A'),NU=E('#NUM!'),
CI=E('#CIRC!'),F=x=>isFinite(x)?x||0:NU,EP=Date.UTC(1899,11,30)/864e5,
nm=(c,r)=>String.fromCharCode(64+c)+r,M=Math;
function N(v){if(IE(v))return v;if(ty(v)=='number')return v;if(ty(v)=='boolean')return v?1:0;
if(v==null)return 0;let m=/^\s*([+-]?(?:\d+(?:\.\d+)?|\.\d+)(?:[eE][+-]?\d+)?)(%?)\s*$/.exec(v);
return m?parseFloat(m[1])/(m[2]?100:1):VL}
function T(v){return IE(v)?v:ty(v)=='string'?v:v==null?'':ty(v)=='boolean'?v?'TRUE':'FALSE'
:String(Number(v.toPrecision(15)))}
function B(v){if(IE(v))return v;if(ty(v)=='boolean')return v;if(ty(v)=='number')return v!=0;
if(v==null)return 0;return/^true$/i.test(v)?1:/^false$/i.test(v)?0:VL}
const rk=v=>ty(v)=='number'?0:ty(v)=='string'?1:2;
function C(a,b){if(a==null&&b==null)return 0;if(a==null)a=[0,'',false][rk(b)];
if(b==null)b=[0,'',false][rk(a)];let d=rk(a)-rk(b);if(d)return d<0?-1:1;
if(ty(a)=='string'){a=a.toLowerCase();b=b.toLowerCase()}return a<b?-1:a>b?1:0}
function L(v,cs,t){let f=-1;for(let i=0;i<cs.length;i++){let c=cs[i];
if(c==null||IE(c)||ty(c)!=ty(v))continue;let d=C(c,v);
if(t==0){if(!d)return i}else if(t==1){if(d>0)break;f=i}else{if(d<0)break;f=i}}return f}
function parse(s){let i=0;const sk=()=>{while(s[i]==' ')i++},
eat=t=>{sk();return s.startsWith(t,i)?(i+=t.length,1):0},
wd=()=>{let w=/^[A-Za-z0-9_$]+/.exec(s.slice(i))[0];i+=w.length;return w};
function ex(min=1){let l=un();for(;;){sk();
let o=['<=','>=','<>','=','<','>','&','+','-','*','/','^'].find(t=>s.startsWith(t,i));
if(!o)return l;let p=o=='&'?2:'+-'.includes(o)?3:'*/'.includes(o)?4:o=='^'?5:1;
if(p<min)return l;i+=o.length;l=['b',o,l,ex(p+1)]}}
function un(){if(eat('-'))return['n',un()];if(eat('+'))return['p',un()];
let n=pr();while(eat('%'))n=['%',n];return n}
function rn(w){let m=/^\$?([A-Za-z])\$?(\d+)$/.exec(w);
return m?[m[1].charCodeAt(0)&31,+m[2]]:0}
function pr(){sk();let c=s[i];
if(c=='('){i++;let n=ex();eat(')');return['(',n]}
if(c=='"'){i++;let t='';for(;;)if(s[i]=='"'&&s[i+1]=='"'){t+='"';i+=2}
else if(s[i]=='"'){i++;break}else t+=s[i++];return['s',t]}
if(c>='0'&&c<='9'){let m=/^\d+(?:\.\d+)?/.exec(s.slice(i));
i+=m[0].length;return['#',+m[0]]}
let w=wd();
if(eat('(')){let a=[];if(!eat(')')){a.push(ex());
while(eat(','))a.push(ex());eat(')')}return['f',w.toUpperCase(),a]}
if(/^(true|false)$/i.test(w))return['t',/true/i.test(w)];
let r=rn(w);if(!r)return['?'];
if(eat(':')){let q=rn(wd());return['g',M.min(r[0],q[0]),M.min(r[1],q[1]),
M.max(r[0],q[0]),M.max(r[1],q[1])]}
return['r',r[0],r[1]]}
return ex()}
function solve(tx){let cl={},od=[];
for(let line of tx.split('\n')){if(!line)continue;
let t=line.indexOf('\t'),ref=line.slice(0,t),c=line.slice(t+1);
if(c[0]=='='){cl[ref]={a:parse(c.slice(1))};od.push(ref)}
else cl[ref]={v:c[0]=="'"?c.slice(1):c=='TRUE'?true:c=='FALSE'?false
:/^-?\d+(?:\.\d+)?$/.test(c)?+c:c}}
let eg={};
for(let ref of od){let out={},walk=n=>{if(!Array.isArray(n))return;
if(n[0]=='r'){let t=nm(n[1],n[2]);if(cl[t]?.a)out[t]=1}
else if(n[0]=='g'){for(let r=n[2];r<=n[4];r++)for(let c=n[1];c<=n[3];c++){
let t=nm(c,r);if(cl[t]?.a)out[t]=1}}
else n.forEach(walk)};walk(cl[ref].a);eg[ref]=Object.keys(out)}
let cyc={};
for(let s of od){let seen={},st=[...eg[s]];
while(st.length){let v=st.pop();if(v==s){cyc[s]=1;break}
if(seen[v])continue;seen[v]=1;st.push(...eg[v])}}
let mm={};
function cv(ref){if(cyc[ref])return CI;let c=cl[ref];
if(!c)return null;if(!c.a)return c.v;
if(!(ref in mm))try{mm[ref]=ev(c.a)}catch(e){if(!IE(e))throw e;mm[ref]=e}
return mm[ref]}
const gm=n=>n[0]=='r'?[n[1],n[2],n[1],n[2]]:n.slice(1),ir=n=>n[0]=='r'||n[0]=='g';
function rc(n){let[c1,r1,c2,r2]=gm(n),o=[];
for(let r=r1;r<=r2;r++)for(let c=c1;c<=c2;c++)o.push(cv(nm(c,r)));return o}
const ia=n=>M.trunc(ck(N(ev(n))));
const FN='SUM AVERAGE MIN MAX COUNT CONCAT IF VLOOKUP INDEX MATCH LEFT RIGHT LEN DATE YEAR MONTH DAY'.split(' ');
function call(name,g){let ai=FN.indexOf(name);if(ai<0)throw NM;
let mn=+'11111123221113111'[ai],mx=ai<6?99:+'99999934332213111'[ai];
if(g.length<mn||g.length>mx)throw VL;
if(ai<5){let nums=[];
for(let a of g)if(ir(a)){for(let v of rc(a)){
if(IE(v)){if(ai!=4)throw v}else if(ty(v)=='number')nums.push(v)}}
else if(ai==4){try{let v=ev(a);
if(ty(v)=='number'||ty(v)=='boolean'||ty(v)=='string'&&!IE(N(v)))nums.push(1)}catch(e){}}
else nums.push(ck(N(ev(a))));
if(ai==4)return nums.length;
let sum=nums.reduce((a,b)=>a+b,0);
if(ai==0)return F(sum);if(ai==1)return nums.length?F(sum/nums.length):DV;
return nums.length?F(ai==2?M.min(...nums):M.max(...nums)):0}
if(ai==5){let out='';
for(let a of g)for(let v of ir(a)?rc(a):[ev(a)])out+=ck(T(v));
return out}
if(ai==6)return ck(B(ev(g[0])))?ev(g[1]):g.length==3?ev(g[2]):false;
if(ai==10||ai==11){let t=ck(T(ev(g[0]))),n=g.length==2?ia(g[1]):1;
if(n<0)throw VL;return ai==10?t.slice(0,n):n?t.slice(-n):''}
if(ai==12)return ck(T(ev(g[0]))).length;
if(ai==13){let p=g.map(ia);if(p[0]<1900||p[0]>9999)return NU;
let s=Date.UTC(p[0],p[1]-1,p[2])/864e5-EP;
return isFinite(s)&&s>=61&&s<=2958465?s:NU}
if(ai>13){let s=M.floor(ck(N(ev(g[0]))));
if(s<61||s>2958465)return NU;let d=new Date((s+EP)*864e5);
return d['getUTC'+(ai==14?'FullYear':ai==15?'Month':'Date')]()+(ai==15)}
if(ai==7||ai==9){let v=ck(ev(g[0]));if(v==null)return NA;
if(!ir(g[1]))throw VL;let[c1,r1,c2,r2]=gm(g[1]);
if(ai==9){let t=g.length==3?M.sign(ia(g[2])):1;
if(r2>r1&&c2>c1)return NA;let at=L(v,rc(g[1]),t);
return at<0?NA:at+1}
let col=ia(g[2]),ap=g.length==4?ck(B(ev(g[3]))):1;
if(col<1)throw VL;if(col>c2-c1+1)return RF;
let fc=[];for(let r=r1;r<=r2;r++)fc.push(cv(nm(c1,r)));
let at=L(v,fc,ap?1:0);return at<0?NA:cv(nm(c1+col-1,r1+at))}
if(!ir(g[0]))throw VL;
let[c1,r1,c2,r2]=gm(g[0]),row,col;
if(g.length==3){row=ia(g[1]);col=ia(g[2])}
else if(r1==r2&&c2>c1){col=ia(g[1]);row=1}
else{row=ia(g[1]);col=1}
if(row<1||col<1)throw VL;
if(row>r2-r1+1||col>c2-c1+1)return RF;
return cv(nm(c1+col-1,r1+row-1))}
function ev(n){let k=n[0];
if(k=='#'||k=='s'||k=='t')return n[1];
if(k=='?')throw NM;if(k=='r')return cv(nm(n[1],n[2]));
if(k=='g')throw VL;if(k=='('||k=='p')return ev(n[1]);
if(k=='n'||k=='%'){let x=ck(N(ev(n[1])));return F(k=='n'?-x:x/100)}
if(k=='f')return call(n[1],n[2]);
let op=n[1],a=ck(ev(n[2]));
if(op=='&')return T(a)+ck(T(ev(n[3])));
if('=<>'.includes(op[0])){let d=C(a,ck(ev(n[3])));
return op=='='?d==0:op=='<>'?d!=0:op=='<'?d<0
:op=='>'?d>0:op=='<='?d<=0:d>=0}
let x=ck(N(a)),y=ck(N(ev(n[3])));
if(op=='+')return F(x+y);if(op=='-')return F(x-y);
if(op=='*')return F(x*y);if(op=='/')return y==0?DV:F(x/y);
if(x==0&&y==0)return NU;if(x==0&&y<0)return DV;
return F(M.pow(x,y))}
return od.map(ref=>{let v=cv(ref);
return ref+'\t'+(v==null?'0':IE(v)?v.e:ty(v)=='boolean'
?v?'TRUE':'FALSE':ty(v)=='number'?String(v||0):JSON.stringify(v))})}
const I=process.argv[2]||'/input',O=process.argv[3]||'/output';
for(let id of rd(I).sort()){
let lines=solve(rf(`${I}/${id}/workbook.txt`,'utf8'));
md(`${O}/${id}`,{recursive:true});
wf(`${O}/${id}/values.txt`,lines.length?lines.join('\n')+'\n':'')}
