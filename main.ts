import fs from'node:fs';
const E=c=>({e:c}),IS=v=>v&&v.e,IR=v=>v&&v.g,TH=v=>{if(IS(v))throw v;return v};
const[DIV,VAL,REF,NAM,NA,NUM,CIR]=['#DIV/0!','#VALUE!','#REF!','#NAME?','#N/A','#NUM!','#CIRC!'].map(E);
const isN=v=>typeof v=='number',isS=v=>typeof v=='string',isB=v=>typeof v=='boolean';
function tn(v){if(v==null)return 0;if(isN(v))return v;if(isB(v))return+v;const m=/^([+-]?)(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?\s*(%)?$/.exec(v.trim());if(!m)throw VAL;return+(m[1]+m[2]+(m[3]||''))/(m[4]?100:1)}
function tt(v){return v==null?'':isS(v)?v:isB(v)?v?'TRUE':'FALSE':+v.toPrecision(15)+''}
function tb(v){if(isB(v))return v;if(v==null)return!1;if(isN(v))return!!v;return/^true$/i.test(v)?!0:/^false$/i.test(v)?!1:VAL}
const df=v=>isN(v)?0:isS(v)?'':!1,rk=v=>isN(v)?0:isS(v)?1:2;
function cmp(a,b){if(a==null&&b==null)return 0;if(a==null)a=df(b);if(b==null)b=df(a);const x=rk(a),y=rk(b);if(x!=y)return x<y?-1:1;if(x==1){a=a.toLowerCase();b=b.toLowerCase()}return a<b?-1:a>b?1:0}
function parse(s){let i=0;const W=()=>{while(s[i]==' ')i++},P=()=>{W();return s[i]};
const wd=()=>{const a=i;while(s[i]&&/[\w$]/.test(s[i]))i++;return s.slice(a,i)};
const rf=w=>{const m=/^\$?([A-Z])\$?(\d+)$/.exec(w);if(!m)return 0;const r=+m[2];return r&&r<1000?[m[1].charCodeAt()-65,r]:0};
function pr(){if(P()=='('){i++;const e=ex(1);i++;return e}
const sm=/^"((?:[^"]|"")*)"|^(\d+\.?\d*|\.\d+)/.exec(s.slice(i));if(sm){i+=sm[0].length;return sm[1]!=null?['s',sm[1].replace(/""/g,'"')]:['n',+sm[2]]}
const w=wd();
if(P()=='('){i++;const A=[];for(;P()!=')';){A.push(ex(1));if(P()==',')i++}i++;return['c',w.toUpperCase(),A]}
if(/^(true|false)$/i.test(w))return['b',/^t/i.test(w)];
const r=rf(w);if(!r)return['x'];
if(P()==':'){i++;W();const q=rf(wd());return['g',Math.min(r[0],q[0]),Math.min(r[1],q[1]),Math.max(r[0],q[0]),Math.max(r[1],q[1])]}
return['r',r[0],r[1]]}
function sg(){if(P()=='-'){i++;return['u',sg()]}if(P()=='+'){i++;return sg()}let e=pr();while(P()=='%'){i++;e=['p',e]}return e}
const PR=o=>o=='^'?5:o=='*'||o=='/'?4:o=='+'||o=='-'?3:o=='&'?2:1;
function ex(mn){let l=sg();for(;;){W();const m=/^(<=|>=|<>|[=<>+\-*\/^&])/.exec(s.slice(i));if(!m)return l;const o=m[0],p=PR(o);if(p<mn)return l;i+=o.length;l=['o',o,l,ex(p+1)]}}
return ex(1)}
let cells,memo,cyc;
const K=(c,r)=>String.fromCharCode(65+c)+r;
function cv(c,r){const k=K(c,r),L=cells[k];if(!L?.f)return L?.v??null;if(cyc.has(k))return CIR;if(memo.has(k))return memo.get(k);let w;try{w=ev(L.a);if(IR(w))w=VAL}catch(e){w=IS(e)?e:VAL}memo.set(k,w);return w}
const iR=a=>a[0]=='r'||a[0]=='g',DM=a=>a[0]=='r'?[1,1]:[a[3]-a[1]+1,a[4]-a[2]+1],CA=(a,x,y)=>a[0]=='r'?cv(a[1],a[2]):cv(a[1]+x,a[2]+y),RT=a=>iR(a)?a:TH(VAL);
const RL=a=>{const o=[],d=DM(a);for(let y=0;y<d[1];y++)for(let x=0;x<d[0];x++)o.push(CA(a,x,y));return o};
const vv=a=>{const v=ev(a);if(IR(v))throw VAL;return TH(v)},vn=a=>tn(vv(a)),vi=a=>Math.trunc(vn(a)),LV=a=>{const v=vv(a);if(v==null)throw NA;return v};
function look(L,v,t){const vt=typeof v;let b=-1;for(let i=0;i<L.length;i++){const x=L[i];if(x==null||IS(x)||typeof x!=vt)continue;const c=cmp(x,v);if(t==0){if(!c)return i}else{if(c*t>0)break;b=i}}return b}
function pw(x,y){if(!x){if(!y)throw NUM;if(y<0)throw DIV;return 0}const z=Math.pow(x,y);if(z!=z)throw NUM;return z}
function ev(a){const t=a[0];
if('nsb'.includes(t))return a[1];
if(t=='r')return cv(a[1],a[2]);
if(t=='g'||t=='x')return t=='x'?NAM:{g:1};
if(t=='u'||t=='p'){const x=vn(a[1]);return(t=='u'?-x:x/100)||0}
if(t=='c')return call(a[1],a[2]);
const o=a[1];
if(o=='&')return tt(vv(a[2]))+tt(vv(a[3]));
if('=<>'.includes(o[0])){const c=cmp(vv(a[2]),vv(a[3]));return{'=':!c,'<>':!!c,'<':c<0,'>':c>0,'<=':c<=0,'>=':c>=0}[o]}
const x=vn(a[2]),y=vn(a[3]),z=o=='+'?x+y:o=='-'?x-y:o=='*'?x*y:o=='/'?y?x/y:TH(DIV):pw(x,y);if(!isFinite(z))throw NUM;return z||0}
const AR={IF:23,VLOOKUP:34,INDEX:23,MATCH:23,LEFT:12,RIGHT:12,LEN:11,DATE:33,YEAR:11,MONTH:11,DAY:11};
function call(nm,A){const k=A.length,ar=AR[nm];if(ar&&(k<(ar/10|0)||k>ar%10))throw VAL;
if(/^(SUM|AVERAGE|MIN|MAX|COUNT|CONCAT)$/.test(nm)){const N=[],CN=nm=='COUNT',CC=nm=='CONCAT';let o='',c=0;
for(const a of A){if(iR(a)){for(const v of RL(a)){if(CN){if(isN(v))c++}else{TH(v);if(CC)o+=tt(v);else if(isN(v))N.push(v)}}}
else if(CN){try{const v=ev(a);if(!IS(v)&&!IR(v)&&(isN(v)||isB(v)||isS(v)&&!IS(tn(v))))c++}catch(e){}}
else if(CC)o+=tt(vv(a));else N.push(vn(a))}
if(CN)return c;if(CC)return o;
if(nm=='MIN'||nm=='MAX')return N.length?(nm=='MIN'?Math.min:Math.max)(...N):0;
const s=N.reduce((x,y)=>x+y,0);if(!isFinite(s))throw NUM;return nm=='SUM'?s||0:N.length?s/N.length:DIV}
if(nm=='IF'){const b=TH(tb(vv(A[0])));return b?vv(A[1]):k>2?vv(A[2]):!1}
if(nm=='VLOOKUP'){const v=LV(A[0]),t=RT(A[1]),col=vi(A[2]),ap=k>3?TH(tb(vv(A[3]))):!0,d=DM(t);if(col<1)throw VAL;if(col>d[0])throw REF;const ix=look(RL(t).filter((_,i)=>i%d[0]==0),v,ap?1:0);if(ix<0)throw NA;return CA(t,col-1,ix)}
if(nm=='INDEX'){const t=RT(A[0]),d=DM(t);const[row,col]=k>2?[vi(A[1]),vi(A[2])]:d[1]==1&&d[0]>1?[1,vi(A[1])]:[vi(A[1]),1];if(row<1||col<1)throw VAL;if(row>d[1]||col>d[0])throw REF;return CA(t,col-1,row-1)}
if(nm=='MATCH'){const v=LV(A[0]),t=RT(A[1]),ty=k>2?Math.sign(vi(A[2])):1,d=DM(t);if(d[0]>1&&d[1]>1)throw NA;const ix=look(RL(t),v,ty);if(ix<0)throw NA;return ix+1}
if(nm=='LEFT'||nm=='RIGHT'){const s=tt(vv(A[0])),nn=k>1?vi(A[1]):1;if(nn<0)throw VAL;return nm=='LEFT'?s.slice(0,nn):s.slice(s.length-nn)}
if(nm=='LEN')return tt(vv(A[0])).length;
if(nm=='DATE'){const y=vi(A[0]),m=vi(A[1]),d=vi(A[2]);if(y<1900||y>9999)throw NUM;const ser=Date.UTC(y,m-1,d)/864e5+25569;if(ser<61||ser>2958465)throw NUM;return ser}
if(/^(YEAR|MONTH|DAY)$/.test(nm)){const s=Math.floor(vn(A[0]));if(s<61||s>2958465)throw NUM;const dt=new Date((s-25569)*864e5);return nm=='YEAR'?dt.getUTCFullYear():nm=='MONTH'?dt.getUTCMonth()+1:dt.getUTCDate()}
return NAM}
function deps(a,o){const t=a[0];
if('rg'.includes(t)){const[c1,r1,c2,r2]=t=='r'?[a[1],a[2],a[1],a[2]]:a.slice(1);for(let r=r1;r<=r2;r++)for(let c=c1;c<=c2;c++){const k=K(c,r);if(cells[k]?.f)o.add(k)}}
else for(const x of t=='c'?a[2]:t=='o'?a.slice(2):'up'.includes(t)?[a[1]]:[])deps(x,o)}
function fmt(v){return v==null?'0':IS(v)?v.e:isN(v)?v?v+'':'0':isB(v)?v?'TRUE':'FALSE':JSON.stringify(v)}
function run(tx){cells={};const O=[];
for(const ln of tx.split('\n')){const ti=ln.indexOf('\t');if(ti<0)continue;const rf=ln.slice(0,ti),ct=ln.slice(ti+1);
cells[rf]=ct[0]=='='?{f:1,a:parse(ct.slice(1))}:ct[0]=="'"?{v:ct.slice(1)}:ct=='TRUE'?{v:!0}:ct=='FALSE'?{v:!1}:/^-?\d+(\.\d+)?$/.test(ct)?{v:+ct}:{v:ct};if(ct[0]=='=')O.push(rf)}
const G={};for(const rf of O)deps(cells[rf].a,G[rf]=new Set);
cyc=new Set;for(const rf of O){const sn=new Set,st=[...G[rf]];while(st.length){const k=st.pop();if(k==rf){cyc.add(rf);break}if(!sn.has(k)){sn.add(k);st.push(...G[k])}}}
memo=new Map;let o='';for(const rf of O)o+=rf+'\t'+fmt(cv(rf.charCodeAt()-65,+rf.slice(1)))+'\n';return o}
const{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:OO='/output'}=process.env;
for(const id of fs.readdirSync(I)){fs.mkdirSync(OO+'/'+id,{recursive:!0});fs.writeFileSync(OO+'/'+id+'/values.txt',run(fs.readFileSync(I+'/'+id+'/workbook.txt','utf8')))}
