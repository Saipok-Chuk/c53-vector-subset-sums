const zh=document.documentElement?.lang?.startsWith('zh');
const $=id=>document.getElementById(id),svg=$('plot'),ns='http://www.w3.org/2000/svg';
const pal=['#77e1d6','#99b9ff','#c7a7ff','#ff8fa2','#b6ed8c'];let mask=1;
const check=pal.map((color,i)=>{const l=document.createElement('label'), x=document.createElement('input');x.type='checkbox';x.style.accentColor=color;l.append(x,'v'+i);$('choices').append(l);x.addEventListener('change',()=>{mask=check.reduce((n,a,i)=>a.checked?n|(1<<i):n,0);draw()});return x});
function add(tag,attrs,parent=svg){const e=document.createElementNS(ns,tag);for(const [k,v] of Object.entries(attrs))e.setAttribute(k,v);parent.append(e);return e}
function draw(){
 svg.replaceChildren();const yaw=+$('yaw').value*Math.PI/180, pitch=+$('pitch').value*Math.PI/180;
 function point([x,y,z]){const h=x*Math.cos(yaw)-y*Math.sin(yaw), k=x*Math.sin(yaw)+y*Math.cos(yaw);return [300+600*h,208-600*(z*Math.cos(pitch)+k*Math.sin(pitch))]}
 const defs=add('defs',{});[...pal,'#ffc975'].forEach((color,i)=>{const m=add('marker',{id:'arrow'+i,viewBox:'0 0 10 10',refX:9,refY:5,markerWidth:4,markerHeight:4,orient:'auto'},defs);add('path',{d:'M 0 0 L 10 5 L 0 10 z',fill:color},m)});
 for(let j=0;j<3;j++){let a=[0,0,0],b=[0,0,0];a[j]=-.31;b[j]=.31;const [x1,y1]=point(a),[x2,y2]=point(b);add('line',{x1,y1,x2,y2,stroke:'#6c7b97','stroke-dasharray':'4 7'});add('text',{x:x2+5,y:y2+5,fill:'#b6c5e1','font-size':15}).textContent='xyz'[j]}
 add('circle',{cx:300,cy:208,r:4,fill:'#edf3ff'});
 function arrow(v, i, opacity, title){const [x2,y2]=point(v);if(Math.hypot(...v)<1e-12)return;const color=[...pal,'#ffc975'][i];add('line',{x1:300,y1:208,x2,y2,stroke:color,'stroke-width':i===5?5:3.5,'marker-end':'url(#arrow'+i+')',opacity});add('text',{x:x2+(x2<300?-8:8),y:y2-8,fill:color,'font-size':18,'text-anchor':x2<300?'end':'start',opacity}).textContent=title}
 vectors.forEach((v,i)=>arrow(v,i,mask&(1<<i)?1:.55,'v'+i));const sum=subset(mask);arrow(sum,5,1,'sum');
 $('norm').value=Math.hypot(...sum).toFixed(10);$('caption').textContent=(zh?'已选：':'Selected: ')+(check.map((_,i)=>mask&(1<<i)?'v'+i:'').filter(Boolean).join(' + ')||(zh?'空集':'empty subset'))+(zh?' · 金色箭头：子集和':' · gold: subset sum');
}
function select(m){mask=m;check.forEach((c,i)=>{c.checked=Boolean(m&(1<<i))});draw()}
$('largest').onclick=()=>select(largestMask);$('reset').onclick=()=>{$('yaw').value=-25;$('pitch').value=-22;select(1)};
for(const id of ['yaw','pitch'])$(id).addEventListener('input',draw);
let drag=null;svg.addEventListener('pointerdown',e=>{drag=[e.clientX,e.clientY,+$('yaw').value,+$('pitch').value];svg.setPointerCapture(e.pointerId)});svg.addEventListener('pointermove',e=>{if(!drag)return;const angle=drag[2]+.5*(e.clientX-drag[0]);$('yaw').value=((angle+180)%360+360)%360-180;$('pitch').value=Math.max(-89,Math.min(89,drag[3]+.5*(e.clientY-drag[1])));draw()});for(const x of ['pointerup','pointercancel','lostpointercapture'])svg.addEventListener(x,()=>drag=null);
select(1);
const taskBank = {"c53": ["C5,3", "Public reference available"], "c73": ["C7,3", "No reference solution posted by the Atlas"], "c84": ["C8,4", "No reference solution posted by the Atlas"], "cube53": ["Cube C5,3", "No reference solution posted by the Atlas"], "cross53": ["Octahedron C5,3", "No reference solution posted by the Atlas"]};
const picker=$('case-picker'), requested=new URLSearchParams(window.location.search).get('case');
const hasTask=k=>Object.hasOwn(taskBank,k);
if(hasTask(requested))picker.value=requested;
function renderTask(){const task=taskBank[picker.value];$('case-note').textContent=zh?(task?(picker.value==='c53'?'此题有公开参考解。':'本站未发布这题的参考解。')+'自报成绩待审核。':'请先选择题目。'):(task?task[1]+'. Review status: pending until approved.':'Select a task from the bank.')}
picker.addEventListener('change',()=>{$('draft').hidden=true;renderTask()});renderTask();
$('submission').addEventListener('submit',e=>{e.preventDefault();const f=new FormData(e.currentTarget), g=k=>(f.get(k)||'').trim();const key=g('task');if(!hasTask(key)||!g('solver')||!g('summary'))return;
 const markup=['### Case',taskBank[key][0]+' ['+key+']', '- Reference status: '+taskBank[key][1], '','### Solver and run','- Solver: '+g('solver'),'- Claimed score: '+g('score')+'/1000 (pending review)','- Prior solution access: '+g('access'),'- Scoring protocol: atlas-v1.0','- Active time / tokens: '+(g('runtime')||'not reported'),'- Declared time budget: '+(g('budget')||'not reported'),'- Tools / external access: '+(g('tools')||'not reported'),'- Public evidence: '+(g('evidence')||'attach separately'),'','### What the run established',g('summary')].join('\n');
 const url=new URL('https://github.com/Saipok-Chuk/c53-vector-subset-sums/issues/new'); url.searchParams.set('title',taskBank[key][0]+' result submission');url.searchParams.set('body',markup);
 const filled=url.href.length<=7600;
 if(!filled)url.searchParams.delete('body');
 $('issue').href=url.href;$('markdown').value=markup;$('draft').hidden=false;$('draftstatus').textContent=zh?(filled?'草稿已生成，请先核对再打开 GitHub。':'草稿太长，无法自动预填。请复制 Markdown 后粘贴到 GitHub Issue。'):(filled?'Draft ready. Review it before opening GitHub.':'Draft is too long to prefill. Copy the Markdown into the new GitHub Issue.');
 $('draftstatus').tabIndex=-1;$('draftstatus').focus();
});
$('save').onclick=()=>{const href=URL.createObjectURL(new Blob([$('markdown').value],{type:'text/markdown'})),a=document.createElement('a');a.href=href;a.download=(hasTask(picker.value)?picker.value:'atlas')+'-submission.md';a.click();setTimeout(()=>URL.revokeObjectURL(href),1000)};