// SPDX-License-Identifier: Apache-2.0
// FromFlag.md, right actions. The 196884 trits store the symmetric diagonal,
// upper triangle, positive short labels, M and N, in that order.
function buildMoves() {
  "use strict";
  const check = (ok, label) => { if (!ok) throw Error("Flag check: " + label); };
  const list = (n, f) => Array.from({length:n}, (_,i) => f(i));
  const bits = x => {
    x -= (x >>> 1) & 0x55555555;
    x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
    return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
  };
  const sg = x => 1 - 2*(x&1);
  const trit = x => (x % 3 + 3) % 3;
  const low = 4095, center = 1<<24;
  const D = [0,1,3,9], I = D.slice(1);
  function mask(indices) {
    return indices.reduce((v,i) => v | 1<<(i-1),0);
  }
  const infinity = mask(I), omega = low ^ infinity;
  const on = i => D.map(d => (d-i+13)%13).filter(Boolean);
  const B = list(12, k => {
    const i=k+1;
    return I.includes(i)
      ? (infinity ^ 1<<k) | ((mask(on(i)) | infinity)<<12)
      : (infinity | 1<<k) | (mask(on(i))<<12);
  });
  function dual(x) {
    let v=0;
    for (let k=0;k<12;k++) v |= (bits(B[k]&x)&1)<<k;
    return v;
  }
  const code=new Int32Array(4096), theta=new Int32Array(4096);
  const octads=[];
  for(let d=1;d<4096;d++) {
    const k=31-Math.clz32(d), prev=d^(1<<k);
    code[d]=code[prev]^B[k];
    theta[d]=theta[prev]^dual(code[prev]&B[k]);
    if(bits(code[d])===8) octads.push(d);
  }
  check(octads.length===759 && code[omega]===center-1, "code");

  // Pauli multiplication and rotation on the point and star frame.
  const mul=(x,y)=> x ^ y ^ ((bits((x>>12)&y&low)&1)<<24);
  const p=[0], s=[0];
  for(let i=1;i<=12;i++){
    const e=1<<(i-1);
    if (I.includes(i)) { p.push(e); s.push(e<<12); }
    else {
      const j=on(i).find(t=>I.includes(t));
      p.push(e<<12);
      s.push(e | ((mask(on(j)) ^ e)<<12));
    }
  }
  s[0]=s.reduce(mul,0);
  check(s[0]===(center | omega | infinity<<12),"star sign");
  const src=[], dst=[];
  for(let i=1;i<=12;i++){
    for (const [a,b] of [[p[i],mul(p[12],p[i-1])],[s[i],s[i-1]]]) {
      let x=a,y=b;
      while(x&(center-1)){
        const k=31-Math.clz32(x&(center-1));
        if(!src[k]) {src[k]=x;dst[k]=y;break;}
        x=mul(x,src[k]); y=mul(y,dst[k]);
      }
    }
  }
  function phi(x) {
    let y=0;
    while(x&(center-1)) {
      const k=31-Math.clz32(x&(center-1));
      check(src[k],"Pauli basis");
      x=mul(x,src[k]); y=mul(y,dst[k]);
    }
    return x^y;
  }
  const lo=list(4096,i=>phi(i)), hi=list(4096,i=>phi(i<<12));
  const singer=x=>(x&center)^mul(lo[x&low],hi[(x>>12)&low]);
  for(let i=0;i<24;i++){
    let x=1<<i;
    for(let k=0;k<13;k++) x=singer(x);
    check(x===(1<<i),"Singer order");
  }

  // Short labels and the 24 distinguished singleton images for R.
  const pairs=[];
  for(let i=0;i<24;i++) for(let j=i+1;j<24;j++) pairs.push([i,j]);
  const single=list(24,i=>dual(1<<i));
  const labels=[], index=new Map();
  const add=(d,z)=>{
    const q=d | ((theta[d]^z)<<12);
    index.set(q,labels.length);
    labels.push(q);
  };
  for(const d of [0,omega]) for(const [i,j] of pairs) add(d,single[i]^single[j]);
  const even=list(64,k=>k|((bits(k)&1)<<6));
  const places=d=>list(24,i=>i).filter(i=>code[d]>>i&1);
  for(const d of octads) {
    const ix=places(d);
    for(const k of even) {
      let z=0;
      for(let i=0;i<7;i++) if(k>>i&1) z^=single[ix[i]];
      add(d^((bits(k)&2)?omega:0),z);
    }
  }
  const W=49128;
  const parity=new Int8Array(49152), invol=new Int8Array(49152);
  for(let d=0;d<2048;d++) for(let i=0;i<24;i++) {
    const a=code[d]>>i, b=bits(code[d])>>2;
    parity[24*d+i]=sg(a);
    invol[24*d+i]=sg(b);
    add(d^(((a^b)&1)?omega:0),single[i]);
  }
  check(index.size===98280,"short labels");
  const perm=new Int32Array(98280), sign=new Int8Array(98280);
  for(let i=0;i<labels.length;i++){
    const q=singer(labels[i]), j=index.get(q&(center-1));
    check(j!==undefined,"short image");
    perm[i]=j;
    sign[i]=sg(q>>24);
  }
  function line(n) {
    const row=new Int32Array(24);
    if(n<552) {
      const [i,j]=pairs[n%276];
      row[i]=4; row[j]=n<276?-4:4;
    } else if(n<W) {
      const ix=places(octads[(n-552)>>6]), k=even[(n-552)&63];
      for(let j=0;j<8;j++) row[ix[j]]=2*sg(k>>j);
    } else {
      const d=((n-W)/24)|0;
      for(let j=0;j<24;j++) row[j]=sg(code[d]>>j);
      row[(n-W)%24]*=-3;
    }
    return row;
  }
  const AP=list(24,i=>line(perm[W+i]));
  for(let i=1;i<24;i++){
    let dot=0;
    for(let j=0;j<24;j++) dot+=AP[0][j]*AP[i][j];
    check(Math.abs(dot)===16,"orientation");
    if(dot<0) for(let j=0;j<24;j++) AP[i][j]*=-1;
  }
  const R=new Int32Array(576);
  for(let j=0;j<24;j++){
    const sum=AP.reduce((v,r)=>v+r[j],0);
    check(sum%20===0,"integral 4R");
    for(let i=0;i<24;i++) R[24*i+j]=sum/20-AP[i][j];
  }
  const trace=list(24,i=>R[25*i]).reduce((a,b)=>a+b);
  check(Math.abs(trace)===8,"trace");
  if(trace>0) for(let i=0;i<576;i++) R[i]*=-1;
  const Rt=Int32Array.from(R,(_,k)=>R[(k%24)*24+((k/24)|0)]);
  function right(A,M,C,rows) {
    for(let i=0;i<24*rows;i+=24) for(let j=0;j<24;j++) {
      let x=0;
      for(let k=0;k<24;k++) x+=A[i+k]*M[24*k+j];
      C[i+j]=x;
    }
  }
  let power=Int32Array.from(R,(_,k)=>+(k%25===0));
  for(let k=0;k<13;k++){
    const temp=new Int32Array(576);right(power,R,temp,24);power=temp;
  }
  check(power.every((x,i)=>x===(i%25===0?4**13:0)),"rotation");

  // Orbit of a fixed vector and the 64 nonzero entries of every spin row.
  const phase=(x,t)=>sg((x>>24)+bits((x>>12)&(x^t)&low));
  const diag=hi.filter(x=>!(x&low));
  let t=0;
  while(t<4096&&!diag.every(x=>phase(x,t)===1)) t++;
  check(t<4096,"phase eigenvector");
  const orb=new Map();
  for(const x of hi) orb.set(t^(x&low),phase(x,t));
  check(orb.size===64,"spin support");
  const loc=new Int32Array(4096*64), h=new Int8Array(4096*64);
  for(let i=0;i<4096;i++) {
    const x=lo[i]; let n=64*i;
    for (const [k,b] of orb) {
      loc[n]=24*(k^(x&low));
      h[n++]=-b*phase(x,k);
    }
  }
  let vec=new Int32Array(4096); vec[0]=1;
  for(let r=0;r<13;r++){
    const w=new Int32Array(4096);
    for(let i=0;i<4096;i++) if(vec[i]) {
      for(let n=i*64;n<(i+1)*64;n++) w[loc[n]/24]+=h[n]*vec[i];
    }
    vec=w.map(trit);
  }
  check(vec[0] && vec.subarray(1).every(x=>!x),"spin order");
  if(vec[0]===2) for(let n=0;n<h.length;n++) h[n]*=-1;

  // The only shared scratch arrays are private to a single action call.
  const size=196884, minus=98580, plus=147732;
  const A=new Int32Array(576), temp=new Int32Array(576);
  const E=new Int32Array(98304), F=new Int32Array(98304);
  // A packed word holds four signed trits in base 256. After summing 64
  // terms the 64-unit bias puts each digit in [0,128], with no carry.
  const packed=new Int32Array(4096*6), acc=new Int32Array(4096*6);
  function U(v) {
    const out=new Uint8Array(size);
    for(let i=0;i<24;i++) A[25*i]=v[i];
    for(let k=0;k<276;k++) {
      const i=pairs[k][0],j=pairs[k][1];
      A[24*i+j]=A[24*j+i]=v[24+k];
    }
    right(Rt,A,temp,24); right(temp,R,A,24);
    for(let i=0;i<24;i++) out[i]=trit(A[25*i]);
    for(let k=0;k<276;k++) out[24+k]=trit(A[24*pairs[k][0]+pairs[k][1]]);
    for(let i=0;i<98280;i++) out[300+perm[i]]=trit(sign[i]*v[300+i]);

    for(let d=0;d<2048;d++) for(let j=0;j<24;j++){
      const a=d*24+j, b=(d^omega)*24+j;
      E[a]=v[minus+a]+v[plus+a];
      E[b]=v[minus+a]-v[plus+a];
    }
    for(let i=0,a=0;i<packed.length;i++,a+=4) {
      packed[i] = (E[a]+4)%3-1 + (((E[a+1]+4)%3-1)<<8)
        + (((E[a+2]+4)%3-1)<<16) + (((E[a+3]+4)%3-1)<<24);
    }
    acc.fill(0x40404040);
    for(let i=0;i<4096;i++) {
      const a=6*i;
      const p=packed[a],q=packed[a+1],r=packed[a+2],
            u=packed[a+3],w=packed[a+4],z=packed[a+5];
      if((p|q|r|u|w|z)===0) continue;
      for(let n=i*64;n<(i+1)*64;n++){
        const b=loc[n]>>>2,y=h[n];
        acc[b]+=y*p; acc[b+1]+=y*q; acc[b+2]+=y*r;
        acc[b+3]+=y*u; acc[b+4]+=y*w; acc[b+5]+=y*z;
      }
    }
    for(let i=0,a=0;i<packed.length;i++,a+=4){
      const x=acc[i];
      F[a]=(x&255)-64; F[a+1]=((x>>>8)&255)-64;
      F[a+2]=((x>>>16)&255)-64; F[a+3]=(x>>>24)-64;
    }
    right(F,R,E,4096);
    for(let d=0;d<2048;d++) for(let j=0;j<24;j++){
      const a=d*24+j,b=(d^omega)*24+j;
      out[minus+a]=trit(-E[b]-E[a]);
      out[plus+a]=trit(E[b]-E[a]);
    }
    return out;
  }

  // On the six free bits the polar form is dot(i,j)+parity(i)parity(j).
  const walsh=new Int32Array(64);
  const mod=even.map(a=>-sg(bits(a)>>1));
  const col=even.map((a,j)=>j^((a&64)?63:0));
  function X(v) {
    const out=new Uint8Array(size);
    out.set(v.subarray(0,24));
    for(let i=0;i<276;i++) {
      const a=v[24+i], b=v[300+i], c=v[576+i];
      out[24+i]=trit(-b+c);
      out[300+i]=trit(a-b-c);
      out[576+i]=trit(a+b+c);
    }
    for(let b=852;b<300+W;b+=64) {
      for(let i=0;i<64;i++) walsh[i]=mod[i]*v[b+i];
      for(let d=1;d<64;d*=2) for(let i=0;i<64;i+=2*d){
        for(let j=i;j<i+d;j++){
          const x=walsh[j], y=walsh[j+d];
          walsh[j]=x+y; walsh[j+d]=x-y;
        }
      }
      for(let j=0;j<64;j++) out[b+j]=trit(walsh[col[j]]);
    }
    for(let k=0;k<49152;k++){
      out[300+W+k]=trit(parity[k]*v[plus+k]);
      out[minus+k]=trit(invol[k]*v[300+W+k]);
      out[plus+k]=trit(parity[k]*invol[k]*v[minus+k]);
    }
    return out;
  }
  function start() {
    const v=new Uint8Array(size);
    v[24+22]=1; // pair (0,23), or P1 and L12
    return v;
  }
  function equal(v,w) {
    for(let i=0;i<size;i++) if(v[i]!==w[i]) return false;
    return true;
  }
  function count(v) {
    let n=0;
    for(let i=0;i<size;i++) if(v[i]) n++;
    return n;
  }
  return {start,U,X,equal,count};
}
