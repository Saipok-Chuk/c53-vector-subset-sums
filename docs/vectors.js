const r=.4182302235884768,c=Math.sqrt(1-r),d=Math.sqrt(3+r),y=Math.sqrt(3*r/(3+r));
const U=[[r*c/(2*d),y,-r/2],[r*c/(2*d),-y,-r/2],[(3-r)*c/(2*d),0,-(1-r)/2],[0,0,1],[-c*d/2,0,-(1-r)/2]];
const t=1/U.reduce((a,b)=>a+Math.hypot(...b),0), vectors=U.map(v=>v.map(k=>k*t));
const subset=(m)=>vectors.reduce((s,v,i)=>m&(1<<i)?s.map((n,j)=>n+v[j]):s,[0,0,0]);
const largestMask=Array.from({length:32},(_,i)=>i).reduce((a,b)=>Math.hypot(...subset(b))>Math.hypot(...subset(a))+1e-13?b:a,0);