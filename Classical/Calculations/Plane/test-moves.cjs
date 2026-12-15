const fs=require("node:fs");
const vm=require("node:vm");
vm.runInThisContext(fs.readFileSync("moves.js","utf8"));
console.time("build");
const g=buildMoves();
console.timeEnd("build");
const v=g.start();
for(const [word,target] of [["X",3],["U",13],["UX",70],["UXUUXUUUXX",59]]){
  console.time(word);
  let w=v;
  for(let j=1;j<=target;j++){
    for(const c of word) w=g[c](w);
    if(j===1) console.log(word,"first support",g.count(w));
    if(g.equal(v,w)!==(j===target)) throw Error(word+" incorrect at "+j);
  }
  console.log(word,"period",target);
  console.timeEnd(word);
}

// One dense deterministic fixture computed independently in NumPy.
let seed=18359;
const sample=Uint8Array.from({length:196884},()=>{
  seed=(1664525*seed+1013904223)>>>0;
  return (seed>>>16)%3;
});
const expect=[
  '491df29393913f839d45a4f6b4cfdff491c160622cccba4853d536f7af812577',
  '202ea960d674536cd898ec222a9c591d434da83a500305ca24fa2e59adbdc2be',
  'e9134f135a597e7ce53815b99a5dfdb64201f8eaf0d71aeeae8d008f5efe2e7b',
  '4700ea097563e0e3c7c37f162df5839cff9eae31db34f83bf573bff73da73584'
];
const images=[sample,g.U(sample),g.X(sample),g.X(g.U(sample))];
images.forEach((v,i)=>{
  const got=require("node:crypto").createHash("sha256").update(v).digest("hex");
  if(got!==expect[i]) throw Error("Dense fixture mismatch at stage "+i);
});
console.log("NumPy fixture agrees on the input and the U, X, UX images.");
