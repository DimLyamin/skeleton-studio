'use strict';
const $=id=>document.getElementById(id), canvas=$('canvas'), ctx=canvas.getContext('2d'), stage=$('stage'), wrap=$('canvasWrap');
let state={width:0,height:0,image:null,blocks:[],background:'#ffffff',defaultColor:'#e3e5e8',animation:'shimmer',duration:1.5,detail:'essential'}, img=null, selected=null, view='skeleton', zoom=null, history=[],future=[],drag=null, startTime=performance.now();
let multi=new Set();
function selectBlock(id,shift){if(!shift){multi.clear();if(id)multi.add(id)}else if(id){if(multi.has(id))multi.delete(id);else multi.add(id)}selected=[...multi].at(-1)||null}
const clamp=(v,a,b)=>Math.max(a,Math.min(b,v));
function snapshot(before=JSON.stringify(state)){history.push(before);if(history.length>60)history.shift();future=[];updateButtons()}
function restore(s){state=JSON.parse(s);selected=null;multi.clear();img=new Image();if(state.image)img.src=state.image;img.onload=()=>{fit();renderUI()};renderUI()}
function updateButtons(){$('undo').disabled=!history.length;$('redo').disabled=!future.length}
function undo(){if(!history.length)return;future.push(JSON.stringify(state));restore(history.pop());updateButtons()}
function redo(){if(!future.length)return;history.push(JSON.stringify(state));restore(future.pop());updateButtons()}
function toast(s){$('toast').textContent=s;$('toast').classList.add('show');clearTimeout(toast.t);toast.t=setTimeout(()=>$('toast').classList.remove('show'),2800)}
function fit(){if(!state.width)return;zoom=Math.min(1,(stage.clientWidth-64)/state.width,(stage.clientHeight-64)/state.height);zoom=Math.max(.05,zoom);size()}
function size(){if(!state.width)return;wrap.style.width=state.width*zoom+'px';wrap.style.height=state.height*zoom+'px';$('zoomLabel').textContent=Math.round(zoom*100)+'%';renderOverlay()}
function newBlock(x,y,w,h,name='Block',type='block'){return {id:crypto.randomUUID(),name,type,x:Math.round(x),y:Math.round(y),w:Math.round(w),h:Math.round(h),r:Math.round(Math.min(8,h/2)),color:state.defaultColor,fillEnabled:true,strokeWidth:0,strokeColor:state.defaultColor}}
const linearChannel=Array.from({length:256},(_,i)=>{
 const v=i/255;return v<=.04045?v/12.92:((v+.055)/1.055)**2.4;
});
function relativeLight(r,g,b){
 return .2126*linearChannel[Math.round(r)]+.7152*linearChannel[Math.round(g)]+.0722*linearChannel[Math.round(b)];
}
function lightRatio(a,b){return (Math.max(a,b)+.05)/(Math.min(a,b)+.05)}
function neutralHex(level){return '#'+level.toString(16).padStart(2,'0').repeat(3)}
// Inspect straight separators at source resolution before text grouping.
function measureRules(image){
 const rules=[],tile=document.createElement('canvas'),band=128;
 for(const vertical of [false,true]){
   const length=vertical?image.height:image.width, breadth=vertical?image.width:image.height;
   tile.width=vertical?band+4:length;tile.height=vertical?length:band+4;
   const g=tile.getContext('2d',{willReadFrequently:true});
   for(let first=1;first<breadth-1;first+=band){
     const span=Math.min(band+4,breadth-first+1);
     const sx=vertical?first-1:0,sy=vertical?0:first-1;
     const width=vertical?span:length,height=vertical?length:span;
     g.fillStyle='#fff';g.fillRect(0,0,width,height);
     g.drawImage(image,sx,sy,width,height,0,0,width,height);
     const pixels=g.getImageData(0,0,width,height).data;
     const along=vertical?width*4:4,across=vertical?4:width*4;
     const diff=(a,b)=>Math.max(Math.abs(pixels[a]-pixels[b]),Math.abs(pixels[a+1]-pixels[b+1]),Math.abs(pixels[a+2]-pixels[b+2]));
     for(let row=1;row<=band&&row<span-1;row++){
       let start=0,thickness=0,inkWidth=0,inkOffset=0;
       for(let x=0;x<=length;x++){
         const i=row*across+x*along;
         let n=0,widthPx=0,offset=0;
         if(x<length&&diff(i,i-across)>=8){
           const bg=i-across;
           let k=0,peak=0,total=0,moment=0;
           while(k<3&&row+k<span&&diff(bg,i+k*across)>5){
             const weight=diff(bg,i+k*across);
             peak=Math.max(peak,weight);total+=weight;moment+=k*weight;k++;
           }
           if(k&&row+k<span&&diff(bg,i+k*across)<=5){
             n=k;
             // A fractional-pixel stroke can cover two columns with unequal intensity.
             widthPx=Math.max(1,Math.round(total/peak));
             offset=Math.round(moment/total-(widthPx-1)/2);
           }
         }
         if(n===thickness&&widthPx===inkWidth&&offset===inkOffset&&(!n||diff(i,row*across+start*along)<=6))continue;
         const run=x-start,pos=first+row-1;
         if(thickness&&run>=Math.max(10,6*thickness)){
           const b=vertical?newBlock(pos+inkOffset,start,inkWidth,run,'','line'):newBlock(start,pos+inkOffset,run,inkWidth,'','line');
           b.r=0;rules.push(b);
         }
         start=x;thickness=n;inkOffset=offset;inkWidth=widthPx;
       }
     }
   }
 }
 return rules;
}
// Segment the contents before glyph dilation. At a small analysis scale even
// a normal gap between an avatar and its label can be narrower than two glyphs.
function mediaRowParts(pixels,stride,s,scale){
 const width=s.x1-s.x0+1,height=s.y1-s.y0+1;
 if(width<height*1.6||height<16||width<48)return [];
 const ink=new Uint8Array(width*height),seen=new Uint8Array(ink.length);
 const queue=new Int32Array(ink.length);
 for(let y=2;y<height-2;y++)for(let x=2;x<width-2;x++){
   const i=((s.y0+y)*stride+s.x0+x)*4;
   const distance=Math.max(Math.abs(pixels[i]-s.base[0]),Math.abs(pixels[i+1]-s.base[1]),Math.abs(pixels[i+2]-s.base[2]));
   ink[y*width+x]=distance>=13;
 }
 const parts=[];
 function part(x,y,w,h,type,r){
   const b=newBlock((x+s.x0)/scale,(y+s.y0)/scale,w/scale,h/scale,'',type);
   b.r=Math.round(r/scale);return {x0:s.x0+x,y0:s.y0+y,x1:s.x0+x+w-1,y1:s.y0+y+h-1,b};
 }
 for(let seed=0;seed<ink.length;seed++){
   if(!ink[seed]||seen[seed])continue;
   let left=width,top=height,right=0,bottom=0,head=0,tail=1;
   queue[0]=seed;seen[seed]=1;
   while(head<tail){
     const p=queue[head++],x=p%width,y=(p/width)|0;
     left=Math.min(left,x);right=Math.max(right,x);top=Math.min(top,y);bottom=Math.max(bottom,y);
     for(const next of [p-1,p+1,p-width,p+width]){
       if(ink[next]&&!seen[next]){seen[next]=1;queue[tail++]=next}
     }
   }
   const pw=right-left+1,ph=bottom-top+1;
   if(ph<Math.max(10,height*.23)||pw<ph*.63||pw>ph*1.8||pw>width*.55||
      tail<pw*ph*.53||top<=2||left<=2||bottom>=height-3||right>=width-3)continue;
   const colors=new Set(),lo=new Int32Array(ph).fill(width),hi=new Int32Array(ph).fill(-1);
   for(let k=0;k<tail;k++){
     const p=queue[k],x=p%width,y=(p/width)|0,i=((y+s.y0)*stride+x+s.x0)*4;
     colors.add(((pixels[i]>>4)<<8)|((pixels[i+1]>>4)<<4)|(pixels[i+2]>>4));
     lo[y-top]=Math.min(lo[y-top],x);hi[y-top]=Math.max(hi[y-top],x);
   }
   if(colors.size<20)continue;
   const boundary=[];
   for(let y=0;y<ph;y++)boundary.push([lo[y],y],[hi[y],y]);
   const hull=d3.polygonHull(boundary);
   const area=Math.abs(d3.polygonArea(hull)),perimeter=d3.polygonLength(hull);
   const circularity=4*Math.PI*area/(perimeter*perimeter);
   const round=circularity>.91&&Math.min(pw,ph)/Math.max(pw,ph)>.89&&area/(pw*ph)<.86;
   parts.push(part(left,top,pw,ph,'image',round?Math.min(pw,ph)/2:Math.min(6*scale,ph*.08)));
 }
 // Project ink on either side of a thumbnail into baselines, then split each
 // baseline at gaps larger than normal word spacing (prices, distances, etc.).
 const photos=parts.slice();
 for(const photo of photos){
   const top=photo.y0-s.y0,bottom=photo.y1-s.y0;
   const left=photo.x0-s.x0,right=photo.x1-s.x0;
   const a=left<width-right?right+2:2,b=left<width-right?width-3:left-2;
   if(b-a<10)continue;
   const rowHasInk=y=>ink.subarray(y*width+a,y*width+b+1).some(Boolean);
   let y=top;
   while(y<=bottom){
     if(!rowHasInk(y)){y++;continue}
     const y0=y;
     while(y<=bottom&&rowHasInk(y))y++;
     const lineHeight=y-y0;
     if(lineHeight<3||lineHeight>(bottom-top+1)*.45)continue;
     let start=-1,end=-1,minY=y,maxY=y0;
     function finish(){
       if(start>=0&&end-start>=maxY-minY&&maxY-minY>=2)
         parts.push(part(start,minY,end-start+1,maxY-minY+1,'text',(maxY-minY+1)/2));
       start=-1;minY=y;maxY=y0;
     }
     for(let x=a;x<=b;x++){
       if(start>=0&&x-end>Math.max(3,lineHeight*.65))finish();
       for(let yy=y0;yy<y;yy++)if(ink[yy*width+x]){
         if(start<0)start=x;
         end=x;minY=Math.min(minY,yy);maxY=Math.max(maxY,yy);
       }
     }
     finish();
   }
 }
 return parts;
}

// Use fine colour bands for very light surfaces. A closed area alone is
// ambiguous (for example, a text box with a stroke). Verify that the pixels
// outside the body darken and then recover gradually along several sides.
function shadowSurfaces(pixels,w,h,scale,queue){
 const keys=new Int32Array(w*h);
 for(let p=0;p<keys.length;p++){
   const i=p*4,r=pixels[i],g=pixels[i+1],b=pixels[i+2];
   if(Math.min(r,g,b)>=215)keys[p]=((r>>1)<<14)|((g>>1)<<7)|(b>>1);
 }
 const surfaces=[],repeated=[];
 const component=new Int32Array(keys.length);
 const luminance=p=>(pixels[4*p]*77+pixels[4*p+1]*150+pixels[4*p+2]*29)/256;
 for(let seed=0;seed<keys.length;seed++){
   const key=keys[seed];
   if(!key||component[seed])continue;
   let head=0,tail=1,left=w,right=0,top=h,bottom=0;
   const label=seed+1;component[seed]=label;queue[0]=seed;
   function enqueue(p){if(!component[p]&&keys[p]===key){component[p]=label;queue[tail++]=p}}
   while(head<tail){
     const p=queue[head++],x=p%w,y=(p/w)|0;
     left=Math.min(left,x);right=Math.max(right,x);top=Math.min(top,y);bottom=Math.max(bottom,y);
     if(x>0)enqueue(p-1);
     if(x+1<w)enqueue(p+1);
     if(y>0)enqueue(p-w);
     if(y+1<h)enqueue(p+w);
   }
   if(left<1||top<1||right>=w-1||bottom>=h-1||right-left<24||bottom-top<10||
      tail<(right-left+1)*(bottom-top+1)*.50)continue;
   // Medians of central scanlines tolerate JPEG speckles along the edge.
   const xs=[],xe=[],ys=[],ye=[];
   for(let k=0;k<9;k++){
     const f=.22+.07*k,x=Math.round(left+f*(right-left)),y=Math.round(top+f*(bottom-top));
     let a=left,b=right,c=top,e=bottom;
     while(a<=right&&component[y*w+a]!==label)a++;
     while(b>=left&&component[y*w+b]!==label)b--;
     while(c<=bottom&&component[c*w+x]!==label)c++;
     while(e>=top&&component[e*w+x]!==label)e--;
     xs.push(a);xe.push(b);ys.push(c);ye.push(e);
   }
   const median=a=>a.sort((a,b)=>a-b)[Math.floor(a.length/2)];
   const edge=a=>a.sort((a,b)=>a-b);
   const near=(bound,scan)=>Math.abs(bound-scan)<=1?bound:scan;
   const x0=near(left,edge(xs)[1]),x1=near(right,edge(xe)[7]);
   const y0=near(top,edge(ys)[1]),y1=near(bottom,edge(ye)[7]);
   const bw=x1-x0+1,bh=y1-y0+1;
   if(bw<24||bh<10)continue;
   const base=Array.from(pixels.slice(seed*4,seed*4+3)),level=luminance(seed);
   let supported=0,maxDrop=0,extent=0;
   for(const [dx,dy] of [[-1,0],[1,0],[0,-1],[0,1]]){
     let hits=0;
     for(let k=1;k<=7;k++){
       const f=.18+k*.08,x=dx?(dx<0?x0:x1):Math.round(x0+f*(bw-1));
       const y=dy?(dy<0?y0:y1):Math.round(y0+f*(bh-1));
       let peak=0,peakAt=0,halfway=false;
       for(let n=1;n<=40;n++){
         const xx=x+n*dx,yy=y+n*dy;
         if(xx<0||xx>=w||yy<0||yy>=h)break;
         const drop=level-luminance(yy*w+xx);
         if(n<=4&&drop>peak){peak=drop;peakAt=n}
         if(peak<3||n<=peakAt)continue;
         if(drop>=1&&drop<=peak-1)halfway=true;
         if(halfway&&drop<=peak*.55){
           hits++;extent=Math.max(extent,n*2);maxDrop=Math.max(maxDrop,peak);break;
         }
       }
     }
     if(hits>=5)supported++;
   }
   // A textured backdrop (such as a street map) can interrupt the shadow.
   // Accept a media card there only with four coherent boundaries and content.
   let parts;
   const canRepeat=bw>=w*.48&&bw>=bh*3&&bw<=bh*12&&bh>=16&&Math.min(...base)>=240;
   if(supported<2){
     const edges=[[-1,0],[1,0],[0,-1],[0,1]];
     const bordered=edges.every(([dx,dy])=>{
       let hits=0;
       for(let k=1;k<10;k++){
         const x=dx?(dx<0?x0:x1):Math.round(x0+bw*k/10);
         const y=dy?(dy<0?y0:y1):Math.round(y0+bh*k/10);
         const xx=clamp(x+2*dx,0,w-1),yy=clamp(y+2*dy,0,h-1);
         if(component[(y-dy)*w+x-dx]===label&&Math.abs(level-luminance(yy*w+xx))>=3)hits++;
       }
       return hits>=5;
     });
     if(!bordered)continue;
     parts=mediaRowParts(pixels,w,{x0,x1,y0,y1,base},scale);
     if(!parts.some(p=>p.b.type==='text')&&!canRepeat)continue;
   }
   // Fit a quarter circle to several scanlines of each connected corner.
   // The same white pixels outside a rounded corner belong to the backdrop.
   const radii=[];
   for(const [x,y,dx,dy] of [[x0,y0,1,1],[x1,y0,-1,1],[x0,y1,1,-1],[x1,y1,-1,-1]]){
     const estimates=[];
     for(let depth=0;depth<Math.min(bw,bh)*.25;depth++){
       let inset=0;
       while(inset<bw/2&&component[(y+depth*dy)*w+x+inset*dx]!==label)inset++;
       if(inset<1||inset>=bw/2)continue;
       // Subpixel edge coverage shifts the first flat pixel towards the interior.
       const t=depth+.3,edgeInset=inset-.35;
       estimates.push(t+edgeInset+Math.sqrt(2*t*edgeInset));
     }
     radii.push(estimates.length?median(estimates):0);
   }
   radii.sort((a,b)=>a-b);
   const radius=clamp(Math.round((radii[1]+radii[2])/2),0,Math.min(bw,bh)/2);
   const b=newBlock(x0/scale,y0/scale,bw/scale,bh/scale,'Card','card');
   b.r=Math.round(radius/scale);
   const surface={x0,x1,y0,y1,base,radius,b,parts,halo:extent,drop:maxDrop};
   if(supported>=2||parts.some(p=>p.b.type==='text'))surfaces.push(surface);
   if(canRepeat)repeated.push(surface);
 }
 const stacks=floatingCardStack(pixels,w,scale,repeated);
 for(const {card} of stacks.flat()){
   if(!surfaces.includes(card))surfaces.push(card);
 }
 return {surfaces,stacks};
}

function clearShadowHalo(mask,shadowInk,pixels,w,h,s){
 const {x0,x1,y0,y1,radius:r,halo,drop,base}=s;
 const cx=(x0+x1)/2,cy=(y0+y1)/2,halfW=(x1-x0+1)/2,halfH=(y1-y0+1)/2;
 // Walk outwards only through contiguous shadow-coloured pixels. A gap of
 // background ends the run and keeps nearby labels and rules independent.
 function scan(x,y,dx,dy){
   for(let n=0;n<=halo&&x>=0&&x<w&&y>=0&&y<h;n++,x+=dx,y+=dy){
     const p=y*w+x,i=p*4;
     const dark=base.map((v,c)=>v-pixels[i+c]);
     if(Math.max(...dark)<2||Math.min(...dark)<-2||Math.max(...dark)>drop+8)break;
     mask[p]=0;shadowInk[p]=1;
   }
 }
 function inset(distance){return distance<=0?0:r-Math.sqrt(Math.max(0,r*r-distance*distance))}
 for(let x=x0;x<=x1;x++){
   const pad=Math.round(inset(Math.abs(x-cx)-halfW+r));
   scan(x,y0+pad-1,0,-1);scan(x,y1-pad+1,0,1);
 }
 for(let y=y0;y<=y1;y++){
   const pad=Math.round(inset(Math.abs(y-cy)-halfH+r));
   scan(x0+pad-1,y,-1,0);scan(x1-pad+1,y,1,0);
 }
}

// Small keycaps can fall below the minimum size for ordinary cards.
function detectKeyboard(pixels,width,height,scale,queue){
 const light=new Uint8Array(width*height);
 for(let p=0;p<light.length;p++){
   const i=p*4;
   light[p]=Math.min(pixels[i],pixels[i+1],pixels[i+2])>=235;
 }
 const rows=[];
 for(let p=0;p<light.length;p++){
   if(!light[p])continue;
   let count=1,left=width,right=0,top=height,bottom=0;
   queue[0]=p;light[p]=0;
   function visit(index){
     if(light[index]){light[index]=0;queue[count++]=index}
   }
   for(let i=0;i<count;i++){
     const at=queue[i],x=at%width,y=Math.floor(at/width);
     left=Math.min(left,x);right=Math.max(right,x);
     top=Math.min(top,y);bottom=Math.max(bottom,y);
     if(x>0)visit(at-1);
     if(x+1<width)visit(at+1);
     if(y>0)visit(at-width);
     if(y+1<height)visit(at+width);
   }
   const w=right-left+1,h=bottom-top+1;
   if(w<7||w>width*.17||h<9||h/w<.85||h/w>2.7||count<w*h*.45)continue;
   const key={left,right,top,bottom,w,h};
   let row=rows.find(([first])=>Math.abs(first.top-top)<=h*.17&&
     Math.abs(first.w-w)<=w*.22&&Math.abs(first.h-h)<=h*.22);
   if(!row){row=[];rows.push(row)}
   row.push(key);
 }
 const median=values=>values.sort((a,b)=>a-b)[Math.floor(values.length/2)];
 const grid=rows.filter(row=>row.length>=6).map(row=>row.sort((a,b)=>a.left-b.left)).filter(row=>{
   const widths=row.map(key=>key.w),keyWidth=median(widths);
   const gaps=row.slice(1).map((key,i)=>key.left-row[i].left);
   const spacing=median(gaps);
   return spacing>keyWidth&&spacing<keyWidth*1.65&&gaps.filter(gap=>Math.abs(gap-spacing)<=spacing*.13).length>=5;
 }).sort((a,b)=>a[0].top-b[0].top);
 const rowPair=grid.findIndex((row,i)=>{
   const next=grid[i+1];
   if(!next)return false;
   const [a]=row,[b]=next,pitch=b.top-a.top;
   return pitch>a.h&&pitch<a.h*1.9&&Math.abs(a.w-b.w)<a.w*.2&&Math.abs(a.left-b.left)<a.w;
 });
 if(rowPair<0)return null;

 const first=grid[rowPair],second=grid[rowPair+1],anchors=[...first,...second];
 const keyWidth=median(anchors.map(key=>key.w)),keyHeight=median(anchors.map(key=>key.h));
 const firstTop=median(first.map(key=>key.top)),pitch=median(second.map(key=>key.top))-firstTop;
 const left=Math.max(0,Math.min(...anchors.map(key=>key.left))-Math.ceil(keyWidth*.17));
 const right=Math.min(width,Math.max(...anchors.map(key=>key.right))+Math.ceil(keyWidth*.17)+1);
 const top=Math.max(0,Math.round(firstTop-(pitch-keyHeight)*.63));
 const distance=(a,b)=>Math.max(Math.abs(pixels[a]-pixels[b]),Math.abs(pixels[a+1]-pixels[b+1]),Math.abs(pixels[a+2]-pixels[b+2]));
 // Sample panel colour from the spaces between keys and between the first two rows.
 const gapSamples=first.slice(1).map((key,i)=>{
   const x=Math.round((key.left+first[i].right)/2);
   const y=Math.round(firstTop+keyHeight+(pitch-keyHeight)*.55);
   return (y*width+x)*4;
 });
 const base=gapSamples.sort((a,b)=>pixels[a+1]-pixels[b+1])[Math.floor(gapSamples.length/2)];
 const keys=[];
 for(let row=0;row<6;row++){
   const y=firstTop+row*pitch;
   if(y+keyHeight*.7>=height)break;
   // Near the upper edge the glyphs rarely reach the scanline. Vote over
   // several pixels vertically to tolerate blur and one-pixel rounding.
   const scanTop=Math.round(y+keyHeight*.09),scanBottom=Math.round(y+keyHeight*.24);
   const segments=[];
   let start=-1;
   for(let x=left;x<=right;x++){
     let hits=0;
     if(x<right)for(let yy=scanTop;yy<=scanBottom;yy++){
       if(distance((yy*width+x)*4,base)>15)hits++;
     }
     if(hits>(scanBottom-scanTop+1)/2){if(start<0)start=x;continue}
     if(start>=0&&x-start>=keyWidth*.55)segments.push([start,x]);
     start=-1;
   }
   const normal=segments.filter(([a,b])=>Math.abs(b-a-keyWidth)<keyWidth*.3).length;
   if(segments.length<3||segments.reduce((sum,[a,b])=>sum+b-a,0)<(right-left)*.58)break;
   for(const [a,b] of segments){
     const key=newBlock(a/scale,y/scale,(b-a)/scale,keyHeight/scale,'Key');
     key.r=Math.max(1,Math.round(keyWidth*.13/scale));key.color='#f7f7f7';keys.push(key);
   }
   if(normal<6)break;
 }
 if(keys.length<12)return null;

 const bottom=Math.min(height,Math.round((keys.at(-1).y+keys.at(-1).h)*scale+keyHeight*.14));
 const panel=newBlock(left/scale,top/scale,(right-left)/scale,(bottom-top)/scale,'Keyboard','card');
 panel.r=0;panel.color='#cfd1d6';
 return {panel,keys};
}

function analyse(image,detail='all'){
 const scale=Math.min(1,800/Math.max(image.width,image.height)), w=Math.max(1,Math.round(image.width*scale)),h=Math.max(1,Math.round(image.height*scale));let c=document.createElement('canvas');c.width=w;c.height=h;let g=c.getContext('2d',{willReadFrequently:true});g.fillStyle="#fff";g.fillRect(0,0,w,h);g.drawImage(image,0,0,w,h);let d=g.getImageData(0,0,w,h).data;
 // Estimate the backdrop from area and perimeter support so a large inset card
 // does not become the page background just because it contains more pixels.
 const bins=new Map(), grayscale=new Float32Array(w*h);
 for(let y=0;y<h;y++)for(let x=0;x<w;x++){
   const pixel=y*w+x,i=pixel*4;
   grayscale[pixel]=relativeLight(d[i],d[i+1],d[i+2]);
   const border=x===0||y===0||x===w-1||y===h-1;
   if(!border&&(x%3||y%3))continue;
   const key=(d[i]>>4)*256+(d[i+1]>>4)*16+(d[i+2]>>4);
   const bin=bins.get(key)||{score:0,count:0,r:0,g:0,b:0};
   bin.score+=border?1+w*h/(9*(w+h)):1;
   bin.count++;bin.r+=d[i];bin.g+=d[i+1];bin.b+=d[i+2];bins.set(key,bin);
 }
 const backdrop=[...bins.values()].sort((a,b)=>b.score-a.score)[0];
 const bg=[backdrop.r,backdrop.g,backdrop.b].map(sum=>sum/backdrop.count);
 const backgroundLight=relativeLight(...bg);
 // Locate substantial uniform surfaces before foreground detection. They are
 // containers, so their interior is analysed against their own background colour.
 let surfaces=[],iconTiles=[],surfaceSeen=new Uint8Array(w*h),surfaceQueue=new Int32Array(w*h),colorKey=p=>{let i=p*4;return (d[i]>>3)*1024+(d[i+1]>>3)*32+(d[i+2]>>3)};
 for(let p=0;p<w*h;p++){if(surfaceSeen[p]||d[p*4+3]<200)continue;let key=colorKey(p),head=0,tail=0,x0=w,y0=h,x1=0,y1=0,sr=0,sg=0,sb=0;surfaceQueue[tail++]=p;surfaceSeen[p]=1;while(head<tail){let n=surfaceQueue[head++],x=n%w,y=(n/w)|0,i=n*4;x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y);sr+=d[i];sg+=d[i+1];sb+=d[i+2];for(let z of [n-1,n+1,n-w,n+w]){if(z<0||z>=w*h||surfaceSeen[z]||Math.abs(z%w-x)+Math.abs(((z/w)|0)-y)!==1||d[z*4+3]<200||colorKey(z)!==key)continue;surfaceSeen[z]=1;surfaceQueue[tail++]=z}}let bw=x1-x0+1,bh=y1-y0+1,area=bw*bh;
   if(tail/area<.65)continue;
   const base=[sr/tail,sg/tail,sb/tail];
   // A small square with its own background is one icon tile. Detect it
   // at the analysis scale before the icon and text can be joined.
   const tinted=Math.max(...base)-Math.min(...base)>=12;
   if(Math.min(bw,bh)>=Math.max(6,(tinted?12:18)*scale)&&Math.max(bw,bh)<=84*scale&&Math.min(bw,bh)/Math.max(bw,bh)>=.84
      &&x0>=2&&y0>=2&&x1<w-2&&y1<h-2){
     const cx=Math.round((x0+x1)/2),cy=Math.round((y0+y1)/2);
     const outside=[[x0-2,cy],[x1+2,cy],[cx,y0-2],[cx,y1+2]];
     const changes=outside.map(([x,y])=>base.reduce((sum,channel,c)=>sum+Math.abs(channel-d[(y*w+x)*4+c]),0));
     if(changes.every(delta=>delta>=16)){
       let corner=x0;
       while(corner<=x1&&colorKey(y0*w+corner)!==key)corner++;
       const block=newBlock(x0/scale,y0/scale,bw/scale,bh/scale,'','image');
       block.r=Math.round(clamp(corner-x0,0,Math.min(bw,bh)/2)/scale);
       iconTiles.push({x0,y0,x1,y1,base,b:block});
       continue;
     }
   }
   if(bw<48||bh<18||area<w*h*.003||area>w*h*.9)continue;
   let backgroundDiff=Math.abs(base[0]-bg[0])+Math.abs(base[1]-bg[1])+Math.abs(base[2]-bg[2]);if(backgroundDiff<35){if((x0===0&&x1===w-1&&bh>h*.25)||(y0===0&&y1===h-1&&bw>w*.35))continue;let count=0,distinct=0;for(let k=0;k<16;k++){let x=Math.round(x0+(x1-x0)*(k+.5)/16),y=Math.round(y0+(y1-y0)*(k+.5)/16);for(let [xx,yy] of [[x,y0-Math.min(5,y0)],[x,y1+Math.min(5,h-1-y1)],[x0-Math.min(5,x0),y],[x1+Math.min(5,w-1-x1),y]]){if(xx<0||xx>=w||yy<0||yy>=h||(xx>=x0&&xx<=x1&&yy>=y0&&yy<=y1))continue;let i=(yy*w+xx)*4;count++;let delta=Math.abs(d[i]-base[0])+Math.abs(d[i+1]-base[1])+Math.abs(d[i+2]-base[2]);let fx=xx<x0?Math.max(0,x0-10):xx>x1?Math.min(w-1,x1+10):xx,fy=yy<y0?Math.max(0,y0-10):yy>y1?Math.min(h-1,y1+10):yy,fi=(fy*w+fx)*4,farDiff=Math.abs(d[fi]-base[0])+Math.abs(d[fi+1]-base[1])+Math.abs(d[fi+2]-base[2]);if(delta>15&&(delta<100||farDiff>15))distinct++}}if(count<12||distinct/count<.65)continue}let topStart=x0;while(topStart<=x1&&colorKey(y0*w+topStart)!==key)topStart++;let radius=clamp(topStart-x0,0,Math.min(bw,bh)/2);if(radius>Math.min(bw,bh)*.32)continue;let b=newBlock(x0/scale,y0/scale,bw/scale,bh/scale,'Card','card');let color=state.defaultColor.match(/[0-9a-f]{2}/gi).map(v=>Math.round(255-(255-parseInt(v,16))*.75));b.color='#'+color.map(v=>v.toString(16).padStart(2,'0')).join('');b.r=Math.round(radius/scale);surfaces.push({x0,y0,x1,y1,base,radius,b})}
 const {surfaces:elevated,stacks:floatingStacks}=shadowSurfaces(d,w,h,scale,surfaceQueue);
 for(const card of elevated){
   const sameBounds=s=>Math.abs(s.x0-card.x0)<=3&&Math.abs(s.x1-card.x1)<=3&&
     Math.abs(s.y0-card.y0)<=3&&Math.abs(s.y1-card.y1)<=3;
   // Preserve the atomic layer for compact icon tiles.
   const icon=iconTiles.find(sameBounds);
   if(icon){icon.b.r=card.b.r;continue}
   surfaces=surfaces.filter(s=>!sameBounds(s));
   surfaces.push(card);
 }
 surfaces.sort((a,b)=>b.b.w*b.b.h-a.b.w*a.b.h);
 // Detect photograph-like tiles by colour diversity and mid-frequency texture. Keep only
 // locally consistent, high-contrast extremes in those regions (e.g. text over a photo).
 let tileSize=24,cols=Math.ceil(w/tileSize),rows=Math.ceil(h/tileSize),tiles=[];
 for(let ty=0;ty<rows;ty++)for(let tx=0;tx<cols;tx++){let x0=tx*tileSize,y0=ty*tileSize,x1=Math.min(w,x0+tileSize),y1=Math.min(h,y0+tileSize),colors=new Set(),sum=0,sumSq=0,n=0,changes=0,comparisons=0;for(let y=y0;y<y1;y+=2)for(let x=x0;x<x1;x+=2){let i=(y*w+x)*4,l=(d[i]*77+d[i+1]*150+d[i+2]*29)/256;sum+=l;sumSq+=l*l;n++;colors.add((d[i]>>5)*64+(d[i+1]>>5)*8+(d[i+2]>>5));if(x+2<x1){let j=i+8,delta=Math.abs(d[i]-d[j])+Math.abs(d[i+1]-d[j+1])+Math.abs(d[i+2]-d[j+2]);if(delta>18&&delta<270)changes++;comparisons++}}let mean=sum/n,sd=Math.sqrt(Math.max(0,sumSq/n-mean*mean));tiles.push({photo:colors.size>=10&&sd>14&&changes/Math.max(1,comparisons)>.65,mean})}
 let mask=new Uint8Array(w*h);for(let y=1;y<h-1;y++)for(let x=1;x<w-1;x++){let i=(y*w+x)*4,tile=tiles[Math.floor(y/tileSize)*cols+Math.floor(x/tileSize)],diff=Math.abs(d[i]-bg[0])+Math.abs(d[i+1]-bg[1])+Math.abs(d[i+2]-bg[2]);if(d[i+3]<=40)continue;if(!tile.photo){if(diff>95||lightRatio(grayscale[y*w+x],backgroundLight)>1.22)mask[y*w+x]=1;continue}let lum=(d[i]*77+d[i+1]*150+d[i+2]*29)/256;if(Math.abs(lum-tile.mean)<75)continue;let similar=0;for(let delta of [-4,4,-w*4,w*4])if(Math.abs(d[i]-d[i+delta])+Math.abs(d[i+1]-d[i+delta+1])+Math.abs(d[i+2]-d[i+delta+2])<45)similar++;if(similar>=2)mask[y*w+x]=1}
 // Replace the container's fill in the foreground mask with its local contents.
 for(let surface of surfaces){let {x0,y0,x1,y1,base,radius}=surface;for(let y=y0;y<=y1;y++)for(let x=x0;x<=x1;x++){let dx=Math.max(x0+radius-x,0,x-(x1-radius)),dy=Math.max(y0+radius-y,0,y-(y1-radius));if(x-x0<3||x1-x<3||y-y0<3||y1-y<3||dx*dx+dy*dy>radius*radius){mask[y*w+x]=0;continue}let i=(y*w+x)*4,diff=Math.abs(d[i]-base[0])+Math.abs(d[i+1]-base[1])+Math.abs(d[i+2]-base[2]);mask[y*w+x]=d[i+3]>40&&diff>24?1:0}}
 const shadowInk=elevated.length?new Uint8Array(w*h):null;
 for(const card of elevated)clearShadowHalo(mask,shadowInk,d,w,h,card);
 const content=iconLabelPatterns(d,w,h,scale,surfaceQueue,surfaces,iconTiles);
 for(const part of content){
   for(let y=part.y0;y<=part.y1;y++)mask.fill(0,y*w+part.x0,y*w+part.x1+1);
 }
 for(const s of [...surfaces].reverse()){
   const hasNestedCard=surfaces.some(other=>other!==s&&other.x0>s.x0&&other.x1<s.x1&&other.y0>s.y0&&other.y1<s.y1);
   if(hasNestedCard)continue;
   const parts=s.parts??mediaRowParts(d,w,s,scale);
   for(const part of parts){
     if(content.some(p=>p.x0<=part.x1&&part.x0<=p.x1&&p.y0<=part.y1&&part.y0<=p.y1))continue;
     content.push(part);
     for(let y=part.y0-1;y<=part.y1+1;y++)mask.fill(0,y*w+part.x0-1,y*w+part.x1+2);
   }
 }
 // Include the soft edge around the tile so its corner pixels do not
 // become separate layers after grouping the remaining mask.
 for(const {x0,y0,x1,y1} of iconTiles){
   const pad=1;
   const left=Math.max(0,x0-pad),right=Math.min(w,x1+pad+1);
   for(let y=Math.max(0,y0-pad);y<=Math.min(h-1,y1+pad);y++)mask.fill(0,y*w+left,y*w+right);
 }
 // Find connected rectangular outlines before joining nearby text and icons.
 // Removing just the border pixels lets the interior be segmented independently.
 let outlines=[],visited=new Uint8Array(w*h),queue=new Int32Array(w*h);
 for(let p=0;p<w*h;p++){if(!mask[p]||visited[p])continue;let head=0,tail=0;queue[tail++]=p;visited[p]=1;let x0=w,y0=h,x1=0,y1=0;while(head<tail){let v=queue[head++],x=v%w,y=(v/w)|0;x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y);for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++){if(!dx&&!dy)continue;let xx=x+dx,yy=y+dy;if(xx<0||xx>=w||yy<0||yy>=h)continue;let z=yy*w+xx;if(mask[z]&&!visited[z]){visited[z]=1;queue[tail++]=z}}}let bw=x1-x0+1,bh=y1-y0+1;if(tail>bw*bh*.50||bw<30||bh<20||bw>w*.98&&bh>h*.98)continue;let band=Math.max(2,Math.min(10,Math.round(Math.min(bw,bh)*.10))),top=0,bottom=0,left=0,right=0;for(let x=x0;x<=x1;x++){let t=false,b=false;for(let k=0;k<band;k++){t||=!!mask[(y0+k)*w+x];b||=!!mask[(y1-k)*w+x]}top+=t;bottom+=b}for(let y=y0;y<=y1;y++){let l=false,r=false;for(let k=0;k<band;k++){l||=!!mask[y*w+x0+k];r||=!!mask[y*w+x1-k]}left+=l;right+=r}if(top/bw<.68||bottom/bw<.68||left/bh<.68||right/bh<.68)continue;let borderPixels=0;for(let j=0;j<tail;j++){let v=queue[j],x=v%w,y=(v/w)|0;if(x<x0+band||x>x1-band||y<y0+band||y>y1-band){mask[v]=0;borderPixels++}}let b=newBlock(x0/scale,y0/scale,bw/scale,bh/scale,'Outline','outline');b.fillEnabled=false;b.strokeColor=state.defaultColor;b.strokeWidth=clamp(Math.round(borderPixels/(2*(bw+bh))/scale),1,50);b.r=Math.min(14,Math.round(b.h*.14));outlines.push(b)}
 // Outlines already carry their border. Keep standalone rules independent
 // of nearby labels by removing their footprint before glyph dilation.
 const borders=[...outlines,...surfaces.map(s=>s.b)];
 const protectedParts=[...iconTiles,...content];
 const rules=measureRules(image).filter(line=>!elevated.some(s=>{
   const horizontal=line.w>line.h,card=s.b;
   const midX=(line.x+line.w/2)*scale,midY=(line.y+line.h/2)*scale;
   const along=horizontal?midX:midY;
   if(along<(horizontal?s.x0:s.y0)||along>(horizontal?s.x1:s.y1))return false;
   const gap=horizontal?Math.max(s.y0-midY,midY-s.y1):Math.max(s.x0-midX,midX-s.x1);
   if(gap<0||gap>s.halo||line.w>card.w+3/scale||line.h>card.h+3/scale)return false;
   const xx=clamp(Math.floor(midX),0,w-1),yy=clamp(Math.floor(midY),0,h-1);
   return !!shadowInk[yy*w+xx];
 })&&!protectedParts.some(({b})=>
   line.x>=b.x-1&&line.x+line.w<=b.x+b.w+1&&line.y>=b.y-1&&line.y+line.h<=b.y+b.h+1
 )&&!borders.some(b=>{
   const horizontal=line.w>line.h,tolerance=2/scale;
   return horizontal?line.x>=b.x-tolerance&&line.x+line.w<=b.x+b.w+tolerance&&
     Math.min(Math.abs(line.y-b.y),Math.abs(line.y+line.h-b.y-b.h))<tolerance:
     line.y>=b.y-tolerance&&line.y+line.h<=b.y+b.h+tolerance&&
     Math.min(Math.abs(line.x-b.x),Math.abs(line.x+line.w-b.x-b.w))<tolerance;
 }));
 for(const line of rules){
   const vertical=line.h>line.w,padX=vertical?1:0,padY=vertical?0:1;
   const sx=w/image.width,sy=h/image.height;
   const left=Math.max(0,Math.floor(line.x*sx)-padX),right=Math.min(w,Math.ceil((line.x+line.w)*sx)+padX);
   const top=Math.max(0,Math.floor(line.y*sy)-padY),bottom=Math.min(h,Math.ceil((line.y+line.h)*sy)+padY);
   for(let y=top;y<bottom;y++)mask.fill(0,y*w+left,y*w+right);
 }
 // Horizontal dilation joins individual glyphs into lines; vertical dilation joins small gaps.
 let dil=new Uint8Array(w*h),rx=Math.max(2,Math.round(5*scale)),ry=Math.max(1,Math.round(1*scale));for(let y=0;y<h;y++)for(let x=0;x<w;x++)if(mask[y*w+x])for(let yy=Math.max(0,y-ry);yy<=Math.min(h-1,y+ry);yy++)for(let xx=Math.max(0,x-rx);xx<=Math.min(w-1,x+rx);xx++)dil[yy*w+xx]=1;
 let seen=new Uint8Array(w*h),out=[...surfaces.map(s=>s.b),...outlines],q=new Int32Array(w*h);for(let p=0;p<w*h;p++){if(!dil[p]||seen[p])continue;let head=0,tail=0;q[tail++]=p;seen[p]=1;let x0=w,y0=h,x1=0,y1=0,count=0;while(head<tail){let n=q[head++],x=n%w,y=(n/w)|0;if(mask[n]){x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y);count++}for(let z of [n-1,n+1,n-w,n+w]){if(z<0||z>=w*h||seen[z]||!dil[z]||(Math.abs(z%w-x)+Math.abs(((z/w)|0)-y)!==1))continue;seen[z]=1;q[tail++]=z}}let bw=x1-x0+1,bh=y1-y0+1;if(count<4||bw>w*.97&&bh>h*.97)continue;let text=bh<Math.max(26*scale,22)&&bw>bh*1.7, type=text?'text':(bw>55*scale&&bh>45*scale?'image':'block');let b=newBlock(x0/scale,y0/scale,bw/scale,bh/scale,'',type);b.r=type==='text'?Math.round(b.h/2):Math.min(8,Math.round(b.h/5));
 // A hollow component is treated as an outline only when its four edges are present and its interior is mostly background.
 let cw=x1-x0+1,ch=y1-y0+1;if(cw>=16&&ch>=12){let edge=[0,0,0,0],tot=[0,0,0,0],inside=0,insideN=0,band=Math.max(2,Math.round(Math.min(cw,ch)*.12));for(let yy=y0;yy<=y1;yy++)for(let xx=x0;xx<=x1;xx++){let v=mask[yy*w+xx];if(yy<y0+band){tot[0]++;edge[0]+=v}if(yy>y1-band){tot[1]++;edge[1]+=v}if(xx<x0+band){tot[2]++;edge[2]+=v}if(xx>x1-band){tot[3]++;edge[3]+=v}if(xx>=x0+band&&xx<=x1-band&&yy>=y0+band&&yy<=y1-band){insideN++;inside+=v}}let ratios=edge.map((n,i)=>n/tot[i]);if(insideN&&inside/insideN<.10&&ratios.every(v=>v>.10)){b.type='outline';b.fillEnabled=false;b.strokeWidth=clamp(Math.round((count/(2*(cw+ch)))/scale),1,50);b.strokeColor=state.defaultColor;b.r=Math.min(8,Math.round(b.h/5))}}out.push(b)}
 // Separate a compact icon from a neighboring text line even when glyph dilation
 // joined them. A much taller, nearly square leading component is an icon,
 // while short gaps between equally tall glyphs remain part of the text.
 for(let b of [...out]){if(b.type!=='text')continue;let x0=clamp(Math.round(b.x*scale),0,w-1),x1=clamp(Math.round((b.x+b.w)*scale)-1,0,w-1),y0=clamp(Math.round(b.y*scale),0,h-1),y1=clamp(Math.round((b.y+b.h)*scale)-1,0,h-1),columns=[];for(let x=x0;x<=x1;x++){let lo=h,hi=-1;for(let y=y0;y<=y1;y++)if(mask[y*w+x]){lo=Math.min(lo,y);hi=Math.max(hi,y)}columns.push({lo,hi})}let end=0;while(end<columns.length&&columns[end].hi>=0)end++;let next=end;while(next<columns.length&&columns[next].hi<0)next++;if(!end||next===end||next>=columns.length)continue;let first=columns.slice(0,end),rest=columns.slice(next),firstLo=Math.min(...first.map(c=>c.lo)),firstHi=Math.max(...first.map(c=>c.hi)),restLo=Math.min(...rest.map(c=>c.lo)),restHi=Math.max(...rest.map(c=>c.hi)),iconH=firstHi-firstLo+1,restH=restHi-restLo+1;if(end<8||end/iconH<.65||end/iconH>1.5||iconH<restH*1.6||columns.length-next<end*1.3)continue;let icon=newBlock(x0/scale,firstLo/scale,end/scale,iconH/scale,'','image');icon.r=Math.round(Math.min(icon.w,icon.h)*.22);out.push(icon);b.x=Math.round((x0+next)/scale);b.y=Math.round(restLo/scale);b.w=Math.max(3,Math.round((columns.length-next)/scale));b.h=Math.max(3,Math.round(restH/scale));b.r=Math.round(b.h/2)}
 // A tall navigation surface can contain small unfilled icons. Recover their
 // common column independently from text so each icon remains editable.
 for(let surface of surfaces){let c=surface.b;if(c.h<image.height*.6||c.w>image.width*.3||c.h<c.w*2)continue;let lines=out.filter(b=>b.type==='text'&&b.x>=c.x+c.w*.06&&b.x<c.x+c.w*.4&&b.w<c.w*.7&&b.h>=11&&b.h<c.w*.16&&b.y>c.y+c.h*.08&&b.y<c.y+c.h*.8).sort((a,b)=>a.y-b.y);if(lines.length<4)continue;let starts=lines.filter(b=>b.x>c.x+c.w*.2).map(b=>b.x).sort((a,b)=>a-b);if(starts.length<2)continue;let labelX=starts[Math.floor(starts.length/2)],endX=Math.floor((labelX-5)*scale),startX=Math.ceil((c.x+c.w*.06)*scale);if(endX-startX<4)continue;for(let b of lines){let mid=(b.y+b.h/2)*scale,top=clamp(Math.floor(mid-Math.max(b.h*scale*.8,7)),0,h-1),bottom=clamp(Math.ceil(mid+Math.max(b.h*scale*.8,7)),0,h-1),left=w,right=-1,up=h,down=-1,count=0;for(let y=top;y<=bottom;y++)for(let x=startX;x<=endX;x++)if(mask[y*w+x]){left=Math.min(left,x);right=Math.max(right,x);up=Math.min(up,y);down=Math.max(down,y);count++}if(count<5||right<left||down-up<3)continue;let side=Math.max(right-left+1,down-up+1),icon=newBlock(left/scale,up/scale,side/scale,side/scale,'','image');icon.r=Math.round(icon.w*.2);out.push(icon);if(b.x<labelX-5){let tx=clamp(Math.round(labelX*scale),0,w-1),x1=clamp(Math.round((b.x+b.w)*scale)-1,0,w-1),lo=h,hi=-1;for(let y=top;y<=bottom;y++)for(let x=tx;x<=x1;x++)if(mask[y*w+x]){lo=Math.min(lo,y);hi=Math.max(hi,y)}if(hi>=lo){let oldRight=b.x+b.w;b.x=Math.round(labelX);b.w=Math.max(3,Math.round(oldRight-b.x));b.y=Math.round(lo/scale);b.h=Math.max(3,Math.round((hi-lo+1)/scale));b.r=Math.round(b.h/2)}}}}
 // Card surfaces stay subtly visible; their foreground placeholders are darker.
 for(let surface of surfaces){let c=surface.b;for(let b of out){if(b===c||b.type==='card'||b.x+b.w/2<=c.x||b.x+b.w/2>=c.x+c.w||b.y+b.h/2<=c.y||b.y+b.h/2>=c.y+c.h)continue;let darken=color=>'#'+color.match(/[0-9a-f]{2}/gi).map(v=>Math.round(parseInt(v,16)*.92).toString(16).padStart(2,'0')).join('');b.color=darken(state.defaultColor);if(b.strokeWidth)b.strokeColor=darken(state.defaultColor)}}
 // Hairline separators and antialiased card edges are decoration, not
 // content placeholders. Keep short text and thicker progress indicators.
 out=out.filter(b=>{if(b.type==='card'||b.type==='outline'||b.h>3/scale||b.w/b.h<12)return true;return !surfaces.some(({b:c})=>b.w>=c.w*.4&&b.w<=c.w*1.05&&b.x>=c.x-3/scale&&b.x+b.w<=c.x+c.w+3/scale&&b.y>=c.y-3/scale&&b.y+b.h<=c.y+c.h+3/scale)});
 // Suppress antialiased corner pixels that are part of the container, not content.
 out=out.filter(b=>b.type!=='block'||!surfaces.some(({b:c})=>{let r=c.r;if(!r||b.w>r||b.h>r)return false;let nearLeft=b.x-c.x<r,nearRight=c.x+c.w-(b.x+b.w)<r,nearTop=b.y-c.y<r,nearBottom=c.y+c.h-(b.y+b.h)<r;return (nearLeft||nearRight)&&(nearTop||nearBottom)}));
 // Join nearby fragments on the same line inside a filled card (e.g. date and month).
 for(let surface of surfaces){let c=surface.b,changed=true;while(changed){changed=false;let inside=out.filter(b=>b!==c&&b.type!=='card'&&b.type!=='outline'&&b.type!=='image'&&b.x>c.x&&b.x+b.w<c.x+c.w&&b.y>c.y&&b.y+b.h<c.y+c.h).sort((a,b)=>a.x-b.x);outer:for(let i=0;i<inside.length;i++)for(let j=i+1;j<inside.length;j++){let a=inside[i],b=inside[j],gap=b.x-(a.x+a.w),overlap=Math.min(a.y+a.h,b.y+b.h)-Math.max(a.y,b.y);if(gap<0||gap>Math.max(a.h,b.h)*.6||overlap<Math.min(a.h,b.h)*.7||a.w/a.h<1||b.w/b.h<1)continue;let y=Math.min(a.y,b.y),bottom=Math.max(a.y+a.h,b.y+b.h);a.w=b.x+b.w-a.x;a.y=y;a.h=bottom-y;a.type='text';a.r=Math.round(a.h/2);out.splice(out.indexOf(b),1);changed=true;break outer}}}
  const isRowLabel=b=>b.type==='text'&&iconTiles.some(({b:tile})=>{
   const gap=b.x-tile.x-tile.w,centerY=b.y+b.h/2;
   return gap>=0&&gap<=tile.w&&centerY>=tile.y&&centerY<=tile.y+tile.h&&b.h<=tile.h*.45;
 });
 const rowLabels=out.filter(isRowLabel);
 out.sort((a,b)=>a.y-b.y||a.x-b.x);
 if(detail==='essential'){
   const labels=new Set(rowLabels);
   out=simplifyBlocks(out,w/scale,h/scale,labels);
 }
 out.push(...iconTiles.map(tile=>tile.b),...content.map(p=>p.b));
 out=harmonizeCards(out);normalizeNavigationIcons(out,image.width,image.height);
 out.push(...rules.filter(line=>!rowLabels.some(label=>
   line.x>=label.x&&line.x+line.w<=label.x+label.w&&line.y>=label.y&&line.y+line.h<=label.y+label.h
 )));


 const keyboard=detectKeyboard(d,w,h,scale,surfaceQueue);
 if(keyboard){
   const {panel}=keyboard;
   out=out.filter(b=>!(b.x+b.w/2>=panel.x&&b.x+b.w/2<panel.x+panel.w&&
     b.y+b.h/2>=panel.y&&b.y<panel.y+panel.h));
 }
 const preserved=[...borders,...protectedParts.map(part=>part.b)];
 const structuralIds=new Set(preserved.map(block=>block.id));
 const patterns=structuredRowPatterns(d,w,h,scale,rules,preserved);
 const patternCells=[];
 for(const {cells,top,bottom} of patterns){
   if(keyboard&&bottom>keyboard.panel.y)continue;
   out=out.filter(block=>structuralIds.has(block.id)||block.type==='line'||
     block.y+block.h/2<top||block.y+block.h/2>=bottom||!cells.some(cell=>{
       const width=Math.min(cell.x+cell.w,block.x+block.w)-Math.max(cell.x,block.x);
       const height=Math.min(cell.y+cell.h,block.y+block.h)-Math.max(cell.y,block.y);
       return width>0&&height>0&&width*height>=Math.min(cell.w*cell.h,block.w*block.h)*.35;
     }));
   patternCells.push(...cells);
 }
 out.push(...patternCells);

 const floatingContent=[];
 for(const stack of floatingStacks){
   const first=stack[0].card,last=stack.at(-1).card;
   const rowHeight=first.b.h;
   const localMargin=stack.length>=4&&first.b.w>=image.width*.8&&
     last.b.y+last.b.h-first.b.y>=image.height*.65;
   const margin=localMargin?rowHeight*.9:0;
   const left=first.b.x-margin,right=first.b.x+first.b.w+margin;
   const top=first.b.y-margin*.55,bottom=last.b.y+last.b.h+margin*.8;
   const rowIds=new Set(stack.map(({card})=>card.b.id));
   out=out.filter(block=>{
     if(rowIds.has(block.id))return true;
     const x=block.x+block.w*.5,y=block.y+block.h*.5;
     return x<left||x>=right||y<top||y>=bottom;
   });
   floatingContent.push(...stack.flatMap(row=>row.parts));
 }
 out.push(...floatingContent);
 const lightPage=backgroundLight>=.179;
 const bgLevel=lightPage?Math.round(229+21*backgroundLight):Math.round(29+70*backgroundLight);
 state.background=neutralHex(bgLevel);
 const cards=out.filter(b=>b.type==='card').sort((a,b)=>b.w*b.h-a.w*a.h);
 const contains=(a,b)=>a.w*a.h>b.w*b.h&&b.x+b.w/2>a.x&&b.x+b.w/2<a.x+a.w&&b.y+b.h/2>a.y&&b.y+b.h/2<a.y+a.h;
 const surfaceLight=new Map([...surfaces,...iconTiles].map(s=>[s.b.id,relativeLight(...s.base)]));
 const patternIds=new Set(patternCells.map(b=>b.id));
 const contentIds=new Set([...content.map(p=>p.b.id),...patternIds,...floatingContent.map(b=>b.id)]);
 const smallestFirst=[...cards].reverse();
 for(const block of [...cards,...out.filter(b=>b.type!=='card')]){
   const parent=smallestFirst.find(card=>contains(card,block));
   const base=parent?parseInt(parent.color.slice(1,3),16):bgLevel;
   const localLight=surfaceLight.get(parent?.id)??backgroundLight;
   let ratio;
   if(surfaceLight.has(block.id))ratio=lightRatio(localLight,surfaceLight.get(block.id));
   else{
     // Ignore whitespace inside text bounds. Include edge pixels for hollow outlines.
     const ratios=[];
     const left=clamp(Math.floor(block.x*scale),0,w),right=Math.min(w,Math.ceil((block.x+block.w)*scale));
     const top=clamp(Math.floor(block.y*scale),0,h),bottom=Math.min(h,Math.ceil((block.y+block.h)*scale));
     const step=Math.max(1,Math.floor(Math.sqrt((right-left)*(bottom-top)/1800)));
     for(let y=top;y<bottom;y+=step)for(let x=left;x<right;x+=step){
       const pixel=y*w+x,r=lightRatio(grayscale[pixel],localLight);
       if(r>1.04&&(contentIds.has(block.id)||mask[pixel]||block.type==='outline'||block.type==='line'))ratios.push(r);
     }
     ratios.sort((a,b)=>a-b);
     ratio=ratios[Math.floor(ratios.length*.7)]??1;
   }
   const strength=Math.log(ratio)/Math.log(21);
   const distance=block.type==='card'?13+28*strength:17+44*strength;
   // Keep headroom on deeply nested cards on either background.
   const room=lightPage?base:255-base;
   const delta=Math.min(Math.round(distance),Math.ceil(room*.45));
   block.color=neutralHex(base+(lightPage?-delta:delta));
   if(block.strokeWidth)block.strokeColor=block.color;
 }
 // Draw each container before its children regardless of their top edges.
 if(keyboard){
   const {panel,keys}=keyboard;
   out=out.slice(0,299-keys.length);
   out.push(panel,...keys);
 }
 out.sort((a,b)=>contains(a,b)?-1:contains(b,a)?1:(a.y-b.y||a.x-b.x));
 return out.slice(0,300).map((b,i)=>({...b,name:(b===keyboard?.panel?'Keyboard':(b.name==='Key'||patternIds.has(b.id))?b.name:b.type==='line'?'Line':b.type==='text'?'Text':b.type==='image'?'Image':b.type==='outline'?'Outline':b.type==='card'?'Card':'Block')+' '+(i+1)}));
}
// Unify nearby icon layers inside a sidebar without replacing the project.
function normalizeNavigationIcons(blocks,width,height){let count=0;for(let c of blocks.filter(b=>b.type==='card'&&b.h>=height*.6&&b.w<=width*.3&&b.h>=b.w*2)){let icons=blocks.filter(b=>(b.type==='image'||b.type==='block')&&b.fillEnabled!==false&&b.x>=c.x&&b.x+b.w<c.x+c.w*.3&&b.y>c.y+c.h*.08&&b.y<c.y+c.h*.8&&b.w<c.w*.2&&b.w/b.h>=.75&&b.w/b.h<=1.33).sort((a,b)=>a.y-b.y),groups=[];for(let icon of icons){let group=groups[groups.length-1],prev=group?.[group.length-1];if(!prev||icon.y-prev.y>Math.max(icon.h,prev.h)*4||Math.abs(icon.w-prev.w)>Math.max(icon.w,prev.w)*.3||Math.abs((icon.x+icon.w/2)-(prev.x+prev.w/2))>Math.max(icon.w,prev.w)*.5)groups.push([icon]);else group.push(icon)}for(let group of groups){if(group.length<2)continue;let sizes=group.map(b=>Math.max(b.w,b.h)).sort((a,b)=>a-b),centers=group.map(b=>b.x+b.w/2).sort((a,b)=>a-b),side=Math.round(sizes[Math.floor(sizes.length/2)]),center=centers[Math.floor(centers.length/2)],radius=Math.round(side*.2);for(let b of group){let cy=b.y+b.h/2;b.x=Math.round(center-side/2);b.y=Math.round(cy-side/2);b.w=b.h=side;b.r=radius;count++}}}return count}
// Repeated outlined cards act as containers: match children by role and relative
// position, then use a shared median geometry only for well-matched slots.
function harmonizeCards(blocks){
 let result=blocks.map(b=>({...b})),cards=result.filter(b=>(b.type==='outline'||b.type==='card')&&b.w>=30&&b.h>=20);
 let role=b=>b.type==='text'||b.type==='block'&&b.w>b.h*1.1?'text':b.type==='image'?'image':b.type;
 let children=card=>result.filter(b=>b!==card&&b.type!=='outline'&&b.type!=='card'&&b.x+b.w/2>card.x&&b.x+b.w/2<card.x+card.w&&b.y+b.h/2>card.y&&b.y+b.h/2<card.y+card.h&&!cards.some(inner=>inner!==card&&inner.w<card.w&&inner.h<card.h&&b.x+b.w/2>inner.x&&b.x+b.w/2<inner.x+inner.w&&b.y+b.h/2>inner.y&&b.y+b.h/2<inner.y+inner.h));
 let entries=cards.map(card=>({card,items:children(card)})).filter(e=>e.items.length>0);let groups=[];
 function match(a,b){if(Math.abs(a.card.w-b.card.w)>Math.max(a.card.w,b.card.w)*.08||Math.abs(a.card.h-b.card.h)>Math.max(a.card.h,b.card.h)*.08||a.items.length!==b.items.length)return null;let slots=[],used=new Set();for(let item of a.items){let ax=(item.x-a.card.x)/a.card.w,ay=(item.y-a.card.y)/a.card.h,best=null,dist=Infinity;for(let c of b.items){if(used.has(c)||role(item)!==role(c)||Math.min(item.h,c.h)<Math.max(item.h,c.h)*.75||Math.min(item.w,c.w)<Math.max(item.w,c.w)*.55)continue;let d=Math.hypot(ax-(c.x-b.card.x)/b.card.w,ay-(c.y-b.card.y)/b.card.h);if(d<dist){best=c;dist=d}}if(!best||dist>.10)return null;used.add(best);slots.push(best)}return slots}
 for(let e of entries){let matched=false;for(let group of groups){let slots=match(group[0],e);if(slots){group.push({...e,slots});matched=true;break}}if(!matched)groups.push([{...e,slots:e.items}])}
 let median=arr=>{let v=arr.sort((a,b)=>a-b),m=Math.floor(v.length/2);return v.length%2?v[m]:(v[m-1]+v[m])/2};
 for(let group of groups){if(group.length<2)continue;for(let i=0;i<group[0].slots.length;i++){let samples=group.map(e=>({b:e.slots[i],c:e.card})),xs=samples.map(({b,c})=>(b.x-c.x)/c.w),ys=samples.map(({b,c})=>(b.y-c.y)/c.h),ws=samples.map(({b,c})=>b.w/c.w),hs=samples.map(({b,c})=>b.h/c.h),rs=samples.map(({b,c})=>b.r/Math.min(c.w,c.h));let x=median(xs),y=median(ys),w=ws.reduce((a,b)=>a+b,0)/ws.length,h=median(hs),r=median(rs);for(let {b,c} of samples){b.x=Math.round(c.x+x*c.w);b.y=Math.round(c.y+y*c.h);b.w=Math.max(1,Math.min(Math.round(w*c.w),Math.round(c.x+c.w-b.x)));b.h=Math.max(1,Math.min(Math.round(h*c.h),Math.round(c.y+c.h-b.y)));b.r=Math.min(Math.round(r*Math.min(c.w,c.h)),Math.floor(b.w/2),Math.floor(b.h/2))}}}
 return result;
}
// Prioritise the large, structural shapes and the first line of a close text group.
function simplifyBlocks(blocks,width,height,keep){let shortSide=Math.min(width,height),tiny=Math.max(5,shortSide*.018);return blocks.filter(b=>{if(keep.has(b)||b.type==='outline'||b.type==='card')return true;if(b.type==='block'&&Math.max(b.w,b.h)<tiny*1.8)return false;if(b.type!=='text'&&!(b.type==='block'&&b.w>b.h*2))return true;return !blocks.some(a=>{if(a===b||a.type!=='text'||a.y>=b.y)return false;let gap=b.y-(a.y+a.h),overlap=Math.max(0,Math.min(a.x+a.w,b.x+b.w)-Math.max(a.x,b.x));return gap>=-2&&gap<=Math.max(a.h,b.h)*1.2&&overlap>=Math.min(a.w,b.w)*.45&&b.h<=a.h*1.65})})}
async function loadImage(file){if(!file||!['image/png','image/jpeg'].includes(file.type)){toast('Выберите PNG или JPG');return}try{let url=await new Promise((res,rej)=>{let r=new FileReader();r.onload=()=>res(r.result);r.onerror=rej;r.readAsDataURL(file)});let image=await new Promise((res,rej)=>{let im=new Image();im.onload=()=>res(im);im.onerror=rej;im.src=url});snapshot();state.width=image.naturalWidth;state.height=image.naturalHeight;state.image=url;img=image;state.detail=$('detail').value;state.blocks=analyse(image,state.detail);selected=null;multi.clear();$('projectName').textContent=file.name.replace(/\.[^.]+$/,'');fit();renderUI();toast(`Найдено областей: ${state.blocks.length}. Можно исправить вручную.`)}catch(e){toast('Не удалось открыть изображение')}}
let draggedLayer=null;
function reorderLayer(id,targetId,before){
 let list=[...state.blocks].reverse(), from=list.findIndex(b=>b.id===id), target=list.findIndex(b=>b.id===targetId);
 if(from<0||target<0||id===targetId)return false;
 let [item]=list.splice(from,1); target=list.findIndex(b=>b.id===targetId); list.splice(target+(before?0:1),0,item);
 if(list.every((b,i)=>b.id===state.blocks[state.blocks.length-1-i].id))return false;
 snapshot(); state.blocks=list.reverse(); selectBlock(id,false); renderUI(); return true;
}
function renderUI(){let has=!!state.width;$('welcome').classList.toggle('hidden',has);wrap.classList.toggle('hidden',!has);$('dimensions').textContent=has?`${state.width} × ${state.height}`:'No image';$('canvasInfo').textContent=has?`${state.width} × ${state.height} PX`:'DROP AN IMAGE TO START';$('layerCount').textContent=state.blocks.length;$('layers').innerHTML='';if(!state.blocks.length)$('layers').innerHTML='<div class="empty-layers">Загрузите изображение или добавьте блок вручную</div>';[...state.blocks].reverse().forEach(b=>{let el=document.createElement('button');el.className='layer'+(multi.has(b.id)||selected===b.id?' active':'');let shape=document.createElement('span');shape.className='shape';let name=document.createElement('span');name.className='name';name.textContent=b.name;let type=document.createElement('span');type.className='type';type.textContent=b.type.toUpperCase();let grip=document.createElement('span');grip.className='layer-grip';grip.textContent='⠿';grip.setAttribute('aria-hidden','true');el.append(grip,shape,name,type);el.draggable=true;el.title='Перетащите слой или используйте Alt + ↑ / ↓';el.setAttribute('aria-label',b.name+' — перетащите для изменения порядка');el.onclick=e=>{selectBlock(b.id,e.shiftKey);renderUI()};el.ondragstart=e=>{draggedLayer=b.id;e.dataTransfer.effectAllowed='move';e.dataTransfer.setData('text/plain',b.id);el.classList.add('dragging')};el.ondragend=()=>{draggedLayer=null;document.querySelectorAll('.layer').forEach(row=>row.classList.remove('dragging','drop-before','drop-after'))};el.ondragover=e=>{if(!draggedLayer||draggedLayer===b.id)return;e.preventDefault();e.dataTransfer.dropEffect='move';document.querySelectorAll('.layer').forEach(row=>row.classList.remove('drop-before','drop-after'));el.classList.add(e.clientY<el.getBoundingClientRect().top+el.offsetHeight/2?'drop-before':'drop-after')};el.ondrop=e=>{e.preventDefault();e.stopPropagation();let id=draggedLayer,before=e.clientY<el.getBoundingClientRect().top+el.offsetHeight/2;draggedLayer=null;reorderLayer(id,b.id,before);document.querySelectorAll('.layer').forEach(row=>row.classList.remove('dragging','drop-before','drop-after'))};el.onkeydown=e=>{if(!e.altKey||!['ArrowUp','ArrowDown'].includes(e.key))return;e.preventDefault();let list=[...state.blocks].reverse(),i=list.findIndex(x=>x.id===b.id),other=list[i+(e.key==='ArrowUp'?-1:1)];if(other&&reorderLayer(b.id,other.id,e.key==='ArrowUp')){let rows=$('layers').querySelectorAll('.layer');rows[e.key==='ArrowUp'?i-1:i+1]?.focus()}};$('layers').append(el)});let b=state.blocks.find(x=>x.id===selected);$('noSelection').classList.toggle('hidden',!!b);$('properties').classList.toggle('hidden',!b);$('selectionLabel').textContent=b?`${Math.max(1,multi.size)} SELECTED`:'NO SELECTION';if(b){for(let [id,k] of Object.entries({propName:'name',propX:'x',propY:'y',propW:'w',propH:'h',propR:'r',propColor:'color',propStrokeWidth:'strokeWidth',propStrokeColor:'strokeColor'}))$(id).value=b[k]??(k==='strokeWidth'?0:k==='strokeColor'?state.defaultColor:'');for(let [id,k] of Object.entries({propName:'name',propX:'x',propY:'y',propW:'w',propH:'h',propR:'r',propStrokeWidth:'strokeWidth'}))if(multi.size>1&&state.blocks.filter(x=>multi.has(x.id)).some(x=>x[k]!==b[k])){$(id).value='';$(id).placeholder='Разные'}$('propFill').checked=b.fillEnabled!==false;$('propFill').indeterminate=multi.size>1&&state.blocks.filter(x=>multi.has(x.id)).some(x=>(x.fillEnabled!==false)!==(b.fillEnabled!==false))}$('background').value=state.background;$('defaultColor').value=state.defaultColor;$('duration').value=state.duration;$('detail').value=state.detail||'essential';$('durationValue').textContent=state.duration.toFixed(1);document.querySelectorAll('[data-animation]').forEach(x=>x.classList.toggle('active',x.dataset.animation===state.animation));document.querySelectorAll('[data-view]').forEach(x=>x.classList.toggle('active',x.dataset.view===view));renderOverlay()}
function selectedBlocks(){
 return state.blocks.filter(block=>multi.has(block.id));
}

function setSelection(blocks){
 multi=new Set(blocks.map(block=>block.id));
 selected=blocks.at(-1)?.id??null;
}

function duplicateBlocks(blocks){
 return blocks.map(block=>({...block,id:crypto.randomUUID()}));
}

function insertBlocks(blocks){
 if(state.blocks.length+blocks.length>1000){
   toast('В проекте может быть до 1000 слоёв');
   return false;
 }
 snapshot();
 state.blocks.push(...blocks);
 setSelection(blocks);
 renderUI();
 return true;
}

let drawingRectangle=false;
function setRectangleTool(enabled){
 if(enabled&&!state.width){toast('Сначала загрузите изображение');return}
 drawingRectangle=enabled;
 if(enabled&&view==='original')view='skeleton';
 renderUI();
}

function renderOverlay(){
 const overlay=$('overlay');
 overlay.replaceChildren();
 stage.classList.toggle('draw-rectangle',drawingRectangle&&view!=='original');
 stage.classList.toggle('drag-copy',drag?.mode==='duplicate');
 $('drawRectangle').setAttribute('aria-pressed',String(drawingRectangle&&view!=='original'));
 if(!state.width||view==='original')return;
 const chosen=drag?.mode==='duplicate'&&drag.moved?drag.copies:selectedBlocks();
 for(const block of chosen){
   const selection=document.createElement('div');
   selection.className='selection';
   positionOverlay(selection,block);
   if(chosen.length===1&&!drawingRectangle&&drag?.mode!=='duplicate'){
     const handle=document.createElement('span');
     handle.className='handle';
     selection.append(handle);
   }
   overlay.append(selection);
 }
 if(drag?.bounds&&(drag.mode==='marquee'||drag.mode==='draw')){
   const frame=document.createElement('div');
   frame.className=drag.mode==='draw'?'rectangle-preview':'marquee';
   positionOverlay(frame,drag.bounds);
   if(drag.mode==='draw')frame.style.backgroundColor=state.defaultColor;
   overlay.append(frame);
 }
}

function positionOverlay(element,{x,y,w,h}){
 Object.assign(element.style,{left:x*zoom+'px',top:y*zoom+'px',width:w*zoom+'px',height:h*zoom+'px'});
}

function canvasPoint(event){
 const rect=wrap.getBoundingClientRect();
 return {x:(event.clientX-rect.left)/zoom,y:(event.clientY-rect.top)/zoom};
}

function blockAt({x,y}){
 return state.blocks.findLast(block=>x>=block.x&&x<=block.x+block.w&&y>=block.y&&y<=block.y+block.h);
}

stage.addEventListener('pointerdown',event=>{
 if(event.button!==0||!event.isPrimary||drag||!state.width)return;
 // The stage's native scrollbars remain available at any zoom.
 const viewport=stage.getBoundingClientRect();
 if(event.clientX>=viewport.left+stage.clientWidth||event.clientY>=viewport.top+stage.clientHeight)return;
 const point=canvasPoint(event);
 const inside=wrap.contains(event.target);
 if(view==='original'){
   if(!inside){selectBlock(null,false);renderUI()}
   return;
 }
 if(drawingRectangle&&!inside)return;

 stage.focus({preventScroll:true});
 event.preventDefault();
 const hit=inside?blockAt(point):null;
 const resize=inside&&event.target.classList.contains('handle');
 let mode='marquee';
 if(drawingRectangle)mode='draw';
 else if(!event.shiftKey){
   if(resize)mode='resize';
   else if(hit)mode='move';
 }
 if(mode==='move'&&!multi.has(hit.id)){
   setSelection([hit]);
   renderUI();
 }
 const originals=mode==='move'||mode==='resize'?selectedBlocks().map(block=>({
   block,x:block.x,y:block.y,w:block.w,h:block.h
 })):[];
 drag={pointer:event.pointerId,start:point,mode,hit,add:event.shiftKey,originals};
 stage.setPointerCapture(event.pointerId);
 if(event.altKey)startDragCopy();
});

function startDragCopy(){
 if(drag?.mode!=='move')return;
 drag.mode='duplicate';
 drag.copies=duplicateBlocks(drag.originals.map(({block})=>block));
 // If Option was pressed mid-drag, restore the sources and keep the copies
 // under the pointer. Only committed copies are included in the project.
 for(const {block,x,y} of drag.originals){
   block.x=x;block.y=y;
 }
 renderOverlay();
}

function updateGesture(event){
 if(drag?.pointer!==event.pointerId)return;
 if(event.altKey)startDragCopy();
 const point=canvasPoint(event),dx=point.x-drag.start.x,dy=point.y-drag.start.y;
 if(!drag.moved&&Math.hypot(dx,dy)*zoom<4)return;
 drag.moved=true;
 if(drag.mode==='duplicate'){
   drag.copies.forEach((copy,i)=>{
     const original=drag.originals[i];
     copy.x=Math.round(original.x+dx);copy.y=Math.round(original.y+dy);
   });
 }else if(drag.mode==='move'||drag.mode==='resize'){
   drag.before??=JSON.stringify(state);
   for(const original of drag.originals){
     const {block,x,y,w,h}=original;
     if(drag.mode==='move'){
       block.x=Math.round(x+dx);block.y=Math.round(y+dy);
     }else{
       block.w=Math.max(1,Math.round(w+dx));block.h=Math.max(1,Math.round(h+dy));
     }
   }
 }else{
   const clampX=x=>clamp(x,0,state.width),clampY=y=>clamp(y,0,state.height);
   const x=clampX(Math.min(point.x,drag.start.x)),y=clampY(Math.min(point.y,drag.start.y));
   drag.bounds={x,y,w:clampX(Math.max(point.x,drag.start.x))-x,h:clampY(Math.max(point.y,drag.start.y))-y};
 }
 renderOverlay();
}
stage.addEventListener('pointermove',updateGesture);

function cancelGesture(){
 if(!drag)return;
 const gesture=drag;
 drag=null;
 for(const {block,...geometry} of gesture.originals)Object.assign(block,geometry);
 if(stage.hasPointerCapture(gesture.pointer))stage.releasePointerCapture(gesture.pointer);
 renderUI();
}
stage.addEventListener('pointercancel',cancelGesture);
stage.addEventListener('lostpointercapture',event=>{
 if(event.pointerId===drag?.pointer)cancelGesture();
});

stage.addEventListener('pointerup',event=>{
 if(drag?.pointer!==event.pointerId)return;
 updateGesture(event);
 const gesture=drag;
 drag=null;
 if(gesture.mode==='duplicate'){
   if(gesture.moved&&insertBlocks(gesture.copies))return;
 }else if(gesture.mode==='move'||gesture.mode==='resize'){
   const changed=gesture.originals.some(({block,x,y,w,h})=>block.x!==x||block.y!==y||block.w!==w||block.h!==h);
   if(changed)snapshot(gesture.before);
 }else if(gesture.mode==='draw'){
   const bounds=gesture.bounds;
   if(bounds?.w>=1&&bounds.h>=1){
     drawingRectangle=false;
     const x=Math.round(bounds.x),y=Math.round(bounds.y);
     const right=Math.round(bounds.x+bounds.w),bottom=Math.round(bounds.y+bounds.h);
     if(insertBlocks([newBlock(x,y,right-x,bottom-y,'Block '+(state.blocks.length+1))]))return;
   }
 }else if(gesture.bounds?.w&&gesture.bounds.h){
   const {x,y,w,h}=gesture.bounds;
   const contained=state.blocks.filter(block=>block.x>=x&&block.y>=y&&block.x+block.w<=x+w&&block.y+block.h<=y+h);
   setSelection(gesture.add?[...new Set([...selectedBlocks(),...contained])]:contained);
 }else if(!gesture.moved){
   selectBlock(gesture.hit?.id??null,gesture.add);
 }
 renderUI();
});
function draw(target,t,mode='skeleton',blocks=state.blocks){let W=state.width,H=state.height;target.clearRect(0,0,W,H);if(mode==='original'&&img?.complete){target.drawImage(img,0,0,W,H);return}target.fillStyle=state.background;target.fillRect(0,0,W,H);let phase=(t/state.duration)%1;for(const b of blocks){let sw=Math.min(b.strokeWidth||0,b.w,b.h),r=Math.min(b.r,b.w/2,b.h/2),fill=b.fillEnabled!==false;target.save();target.beginPath();target.roundRect(b.x,b.y,b.w,b.h,r);if(fill){target.fillStyle=b.color;target.fill()}if(sw){target.save();target.clip();target.lineWidth=sw*2;target.strokeStyle=b.strokeColor||state.defaultColor;target.stroke();target.restore()}if(state.animation!=='static'&&b.type!=='card'&&(fill||sw)){target.save();target.beginPath();target.roundRect(b.x,b.y,b.w,b.h,r);if(!fill&&sw&&b.w>2*sw&&b.h>2*sw)target.roundRect(b.x+sw,b.y+sw,b.w-2*sw,b.h-2*sw,Math.max(0,r-sw));target.clip('evenodd');if(state.animation==='pulse')target.fillStyle=`rgba(255,255,255,${.35*(1-Math.abs(2*phase-1))})`;else{let center=(-.4+phase*1.8)*W,band=W*.35,grad=target.createLinearGradient(center-band,0,center+band,0);grad.addColorStop(0,'rgba(255,255,255,0)');grad.addColorStop(.5,'rgba(255,255,255,.55)');grad.addColorStop(1,'rgba(255,255,255,0)');target.fillStyle=grad}target.fillRect(b.x,b.y,b.w,b.h);target.restore()}target.restore()}if(mode==='split'&&img?.complete){target.save();target.beginPath();target.rect(0,0,W/2,H);target.clip();target.drawImage(img,0,0,W,H);target.restore();target.fillStyle='#6955e9';target.fillRect(W/2-1,0,2,H)}}
function loop(now){if(state.width){if(canvas.width!==state.width||canvas.height!==state.height){canvas.width=state.width;canvas.height=state.height}draw(ctx,(now-startTime)/1000,view,drag?.copies&&drag.moved?[...state.blocks,...drag.copies]:state.blocks)}requestAnimationFrame(loop)}requestAnimationFrame(loop);
function download(blob,name){let a=document.createElement('a'),url=URL.createObjectURL(blob);a.href=url;a.download=name;a.click();setTimeout(()=>URL.revokeObjectURL(url),3000)}
function svg(){let W=state.width,H=state.height,d=state.duration;let defs=state.animation==='shimmer'?`<defs><linearGradient id="shine" gradientUnits="userSpaceOnUse" x1="${-.75*W}" x2="${-.05*W}"><stop stop-color="white" stop-opacity="0"/><stop offset=".5" stop-color="white" stop-opacity=".55"/><stop offset="1" stop-color="white" stop-opacity="0"/><animateTransform attributeName="gradientTransform" type="translate" from="0 0" to="${1.8*W} 0" dur="${d}s" repeatCount="indefinite"/></linearGradient></defs>`:'';let blocks=state.blocks.map(b=>{let r=Math.min(b.r,b.w/2,b.h/2),sw=Math.min(b.strokeWidth||0,b.w,b.h),fill=b.fillEnabled!==false,attrs=`x="${b.x}" y="${b.y}" width="${b.w}" height="${b.h}" rx="${r}"`,inner=sw&&b.w>2*sw&&b.h>2*sw?`M ${b.x+sw+Math.max(0,r-sw)} ${b.y+sw} h ${Math.max(0,b.w-2*sw-2*Math.max(0,r-sw))} a ${Math.max(0,r-sw)} ${Math.max(0,r-sw)} 0 0 1 ${Math.max(0,r-sw)} ${Math.max(0,r-sw)} v ${Math.max(0,b.h-2*sw-2*Math.max(0,r-sw))} a ${Math.max(0,r-sw)} ${Math.max(0,r-sw)} 0 0 1 -${Math.max(0,r-sw)} ${Math.max(0,r-sw)} h -${Math.max(0,b.w-2*sw-2*Math.max(0,r-sw))} a ${Math.max(0,r-sw)} ${Math.max(0,r-sw)} 0 0 1 -${Math.max(0,r-sw)} -${Math.max(0,r-sw)} v -${Math.max(0,b.h-2*sw-2*Math.max(0,r-sw))} a ${Math.max(0,r-sw)} ${Math.max(0,r-sw)} 0 0 1 ${Math.max(0,r-sw)} -${Math.max(0,r-sw)} Z`:'';let ring=sw?`<svg x="${b.x}" y="${b.y}" width="${b.w}" height="${b.h}" viewBox="${b.x} ${b.y} ${b.w} ${b.h}" overflow="hidden"><rect ${attrs} fill="none" stroke="${b.strokeColor||state.defaultColor}" stroke-width="${sw*2}"/></svg>`:'';let base=(fill?`<rect ${attrs} fill="${b.color}"/>`:'')+ring;let white=state.animation==='shimmer'?'url(#shine)':'white',anim=state.animation==='pulse'?`<animate attributeName="opacity" values="0;0.35;0" dur="${d}s" repeatCount="indefinite"/>`:'';let overlay='';if(state.animation!=='static'&&b.type!=='card'&&(fill||sw)){if(fill)overlay=`<rect ${attrs} fill="${white}"/>`;else if(sw)overlay=`<svg x="${b.x}" y="${b.y}" width="${b.w}" height="${b.h}" viewBox="${b.x} ${b.y} ${b.w} ${b.h}" overflow="hidden"><rect ${attrs} fill="none" stroke="${white}" stroke-width="${sw*2}"/></svg>`;overlay=`<g>${anim}${overlay}</g>`}return base+overlay}).join('');return `<svg xmlns="http://www.w3.org/2000/svg" width="${W}" height="${H}" viewBox="0 0 ${W} ${H}">${defs}<rect width="100%" height="100%" fill="${state.background}"/>${blocks}</svg>`}
// GIF89a: 216 colour-cube entries plus 40 neutral greys preserve light skeleton blocks.
function gifEncode(frames,w,h,delay){let a=[],put=(...v)=>a.push(...v),word=n=>put(n&255,n>>8&255),str=s=>{for(let i=0;i<s.length;i++)put(s.charCodeAt(i))};str('GIF89a');word(w);word(h);put(0xf7,0,0);for(let r=0;r<6;r++)for(let g=0;g<6;g++)for(let b=0;b<6;b++)put(r*51,g*51,b*51);for(let i=0;i<40;i++){let v=Math.round(i*255/39);put(v,v,v)}put(0x21,0xff,11);str('NETSCAPE2.0');put(3,1,0,0,0);for(let pix of frames){put(0x21,0xf9,4,0);word(delay);put(0,0,0x2c);word(0);word(0);word(w);word(h);put(0,8);let bytes=[],acc=0,bits=0;function code(n){acc|=n<<bits;bits+=9;while(bits>=8){bytes.push(acc&255);acc>>>=8;bits-=8}}code(256);for(let i=0;i<pix.length;i+=4){if(i&&i%800===0)code(256);let r=pix[i],g=pix[i+1],b=pix[i+2],ri=Math.round(r/51),gi=Math.round(g/51),bi=Math.round(b/51),grayIndex=Math.round((r+g+b)/3*39/255),gray=Math.round(grayIndex*255/39),cubeError=(r-ri*51)**2+(g-gi*51)**2+(b-bi*51)**2,grayError=(r-gray)**2+(g-gray)**2+(b-gray)**2;code(grayError<=cubeError?216+grayIndex:ri*36+gi*6+bi)}code(257);if(bits)bytes.push(acc&255);for(let i=0;i<bytes.length;i+=255){let chunk=bytes.slice(i,i+255);put(chunk.length);a.push(...chunk)}put(0)}put(0x3b);return new Blob([new Uint8Array(a)],{type:'image/gif'})}
async function exportFile(){if(!state.width){toast('Сначала загрузите изображение');return}let format=$('format').value;if(format==='SVG'){download(new Blob([svg()],{type:'image/svg+xml'}),'skeleton.svg');return}let c=document.createElement('canvas');c.width=state.width;c.height=state.height;let g=c.getContext('2d',{willReadFrequently:true});if(format==='PNG'){draw(g,0);c.toBlob(b=>download(b,'skeleton.png'),'image/png');return}if(state.width>65535||state.height>65535){toast('Размер превышает предел GIF');return}let fps=+$('fps').value,delay=Math.max(1,Math.round(100/fps)),count=state.animation==='static'?1:Math.max(2,Math.round(state.duration*100/delay));if(state.width*state.height*count>150000000){toast('GIF слишком большой: уменьшите FPS или длительность');return}$('export').disabled=true;$('status').textContent='Создание GIF…';await new Promise(r=>setTimeout(r,30));try{let frames=[];for(let i=0;i<count;i++){draw(g,i*state.duration/count);frames.push(g.getImageData(0,0,c.width,c.height).data)}download(gifEncode(frames,c.width,c.height,delay),'skeleton.gif');toast('GIF готов')}catch(e){console.error(e);toast('Не удалось создать GIF')}finally{$('export').disabled=false;$('status').textContent='Готов к работе'}}
$('uploadWelcome').onclick=$('uploadSide').onclick=()=>$('imageInput').click();$('imageInput').onchange=e=>{loadImage(e.target.files[0]);e.target.value=''};for(let event of ['dragenter','dragover'])stage.addEventListener(event,e=>{e.preventDefault();stage.classList.add('drag')});for(let event of ['dragleave','drop'])stage.addEventListener(event,e=>{e.preventDefault();stage.classList.remove('drag')});stage.addEventListener('drop',e=>loadImage(e.dataTransfer.files[0]));
$('add').onclick=()=>{
 if(!state.width){toast('Сначала загрузите изображение');return}
 insertBlocks([newBlock(state.width*.25,state.height*.25,Math.max(20,state.width*.3),Math.max(12,state.height*.04),'Block '+(state.blocks.length+1))]);
};
$('drawRectangle').onclick=()=>setRectangleTool(!drawingRectangle);
$('delete').onclick=()=>{if(!selected)return;snapshot();state.blocks=state.blocks.filter(b=>multi.size?!multi.has(b.id):b.id!==selected);selected=null;multi.clear();renderUI()};
for(let [id,key] of Object.entries({propName:'name',propX:'x',propY:'y',propW:'w',propH:'h',propR:'r',propColor:'color',propStrokeWidth:'strokeWidth',propStrokeColor:'strokeColor'})){let el=$(id);el.addEventListener('focus',()=>{el.dataset.before=JSON.stringify(state)});el.addEventListener('change',()=>{let b=state.blocks.find(x=>x.id===selected);if(!b)return;let val=el.value;if(['x','y','w','h','r','strokeWidth'].includes(key)){val=Number(val);if(!Number.isFinite(val)){renderUI();return}val=Math.round(val);if(['w','h'].includes(key))val=Math.max(1,val);if(key==='r')val=Math.max(0,val);if(key==='strokeWidth')val=clamp(val,0,50)}if(el.dataset.before){history.push(el.dataset.before);if(history.length>60)history.shift();future=[];updateButtons()}for(let item of state.blocks.filter(x=>multi.size?multi.has(x.id):x.id===selected))item[key]=val;renderUI()})}
// Preview palette changes immediately; commit history once when the picker closes.
for(let [id,key] of [['propColor','color'],['propStrokeColor','strokeColor']]){let el=$(id);el.addEventListener('input',()=>{for(let b of state.blocks.filter(x=>multi.size?multi.has(x.id):x.id===selected))b[key]=el.value});}
$('propFill').onchange=e=>{let b=state.blocks.find(x=>x.id===selected);if(!b)return;snapshot();for(let item of state.blocks.filter(x=>multi.size?multi.has(x.id):x.id===selected))item.fillEnabled=e.target.checked;renderUI()};
for(let [id,key] of [['background','background'],['defaultColor','defaultColor']])$(id).onchange=e=>{snapshot();state[key]=e.target.value};$('duration').onchange=e=>{snapshot();state.duration=+e.target.value;$('durationValue').textContent=state.duration.toFixed(1)};$('duration').oninput=e=>{$('durationValue').textContent=(+e.target.value).toFixed(1)};document.querySelectorAll('[data-animation]').forEach(el=>el.onclick=()=>{snapshot();state.animation=el.dataset.animation;startTime=performance.now();renderUI()});document.querySelectorAll('[data-view]').forEach(el=>el.onclick=()=>{view=el.dataset.view;renderUI()});$('undo').onclick=undo;$('redo').onclick=redo;$('zoomIn').onclick=()=>{if(state.width){zoom=Math.min(4,zoom*1.25);size()}};$('zoomOut').onclick=()=>{if(state.width){zoom=Math.max(.05,zoom/1.25);size()}};$('fit').onclick=fit;window.addEventListener('resize',()=>{if(state.width)fit()});$('export').onclick=exportFile;
$('detail').onchange=e=>{if(state.detail!==e.target.value){snapshot();state.detail=e.target.value}};
let ocrWorkerPromise=null;
function loadOCR(){
 if(ocrWorkerPromise)return ocrWorkerPromise;
 ocrWorkerPromise=(async()=>{
   if(!window.Tesseract)await new Promise((resolve,reject)=>{
     const script=document.createElement('script');
     script.src='https://cdn.jsdelivr.net/npm/tesseract.js@5.1.1/dist/tesseract.min.js';
     script.onload=resolve;script.onerror=()=>reject(new Error('OCR library unavailable'));
     document.head.appendChild(script);
   });
   const worker=await Tesseract.createWorker(['rus','eng'],1,{
     logger:message=>{
       if(message.status==='recognizing text')
         $('status').textContent='Распознавание текста: '+Math.round(message.progress*100)+'%';
       else $('status').textContent='Загрузка OCR…';
     }
   });
   await worker.setParameters({tessedit_pageseg_mode:'11'});
   return worker;
 })().catch(error=>{ocrWorkerPromise=null;throw error});
 return ocrWorkerPromise;
}
$('recognizeText').onclick=async()=>{
 if(!state.width||!img?.complete){toast('Сначала загрузите изображение');return}
 const button=$('recognizeText'),image=img,initial=JSON.stringify(state);
 button.disabled=true;$('status').textContent='Загрузка OCR…';
 try{
   const worker=await loadOCR();
   const {data}=await worker.recognize(image,{}, {blocks:true});
   if(img!==image||JSON.stringify(state)!==initial){
     toast('Макет изменился. Запустите OCR ещё раз.');return;
   }
   const lines=(data.blocks||[]).flatMap(block=>block.paragraphs||[])
     .flatMap(paragraph=>paragraph.lines||[])
     .filter(line=>line.confidence>=35&&line.text.trim()&&line.bbox.x1>line.bbox.x0&&line.bbox.y1>line.bbox.y0);
   if(!lines.length){toast('OCR не нашёл текст');return}
   snapshot();
   const boxes=lines.map(line=>{
     const box=line.bbox,b=newBlock(box.x0,box.y0,box.x1-box.x0,box.y1-box.y0,'','text');
     b.r=Math.round(b.h/2);
     const existing=state.blocks.filter(item=>item.type==='text'&&item.x<box.x1&&item.x+item.w>box.x0&&item.y<box.y1&&item.y+item.h>box.y0);
     if(existing.length)b.color=existing[0].color;
     return b;
   });
   state.blocks=state.blocks.filter(item=>item.type!=='text'||!boxes.some(b=>{
     const overlap=Math.max(0,Math.min(item.x+item.w,b.x+b.w)-Math.max(item.x,b.x))*Math.max(0,Math.min(item.y+item.h,b.y+b.h)-Math.max(item.y,b.y));
     return overlap>=item.w*item.h*.5;
   }));
   for(const b of boxes){b.name='Text '+(state.blocks.length+1);state.blocks.push(b)}
   selected=null;multi.clear();renderUI();toast('OCR нашёл строк: '+boxes.length);
 }catch(error){console.error(error);toast('OCR недоступен. Проверьте подключение и попробуйте снова.')}
 finally{button.disabled=false;$('status').textContent='Готов к работе'}
};
$('normalizeIcons').onclick=()=>{if(!state.width){toast('Сначала загрузите изображение');return}let before=JSON.stringify(state),count=normalizeNavigationIcons(state.blocks,state.width,state.height);if(!count){toast('Похожие значки в боковой панели не найдены');return}history.push(before);if(history.length>60)history.shift();future=[];updateButtons();renderUI();toast('Выровнено значков: '+count+' · Отменить: ⌘/Ctrl+Z')};
function regenerate(){
 if(!state.width||!img?.complete){toast('Сначала загрузите изображение');return}
 const mode=$('detail').value;
 snapshot();state.detail=mode;
 state.blocks=analyse(img,mode);
 selected=null;multi.clear();renderUI();
 toast('Распознано областей: '+state.blocks.length+' · Отменить: ⌘/Ctrl+Z');
}
$('regenerate').onclick=regenerate;
function validProjectBlock(block){
 const hex=/^#[0-9a-f]{6}$/i;
 return block&&typeof block.id==='string'&&typeof block.name==='string'&&typeof block.type==='string'&&
   ['x','y','w','h','r'].every(key=>Number.isFinite(block[key]))&&block.w>0&&block.h>0&&block.r>=0&&hex.test(block.color)&&
   (block.fillEnabled===undefined||typeof block.fillEnabled==='boolean')&&
   (block.strokeWidth===undefined||Number.isFinite(block.strokeWidth)&&block.strokeWidth>=0&&block.strokeWidth<=50)&&
   (block.strokeColor===undefined||hex.test(block.strokeColor));
}
$('saveProject').onclick=()=>{if(!state.width){toast('Сначала загрузите изображение');return}download(new Blob([JSON.stringify({version:1,projectName:$('projectName').textContent,...state},null,2)],{type:'application/json'}),'skeleton-project.json')};$('openProject').onclick=()=>$('projectInput').click();$('projectInput').onchange=async e=>{let f=e.target.files[0];e.target.value='';if(!f)return;try{let p=JSON.parse(await f.text());if(p.version!==1||!Number.isInteger(p.width)||!Number.isInteger(p.height)||p.width<1||p.height<1||p.width>20000||p.height>20000||!Array.isArray(p.blocks)||typeof p.image!=='string'||!/^data:image\/(png|jpeg);base64,/.test(p.image)||!/^#[0-9a-f]{6}$/i.test(p.background)||!/^#[0-9a-f]{6}$/i.test(p.defaultColor)||!['shimmer','pulse','static'].includes(p.animation)||!Number.isFinite(p.duration)||p.duration<.1||p.duration>60||p.blocks.length>1000||p.blocks.some(b=>!validProjectBlock(b)))throw Error('Invalid project');let im=new Image();await new Promise((res,rej)=>{im.onload=res;im.onerror=rej;im.src=p.image});if(im.naturalWidth!==p.width||im.naturalHeight!==p.height)throw Error('Image size mismatch');snapshot();state={width:p.width,height:p.height,image:p.image,blocks:p.blocks,background:p.background,defaultColor:p.defaultColor,animation:p.animation,duration:p.duration,detail:['essential','all'].includes(p.detail)?p.detail:'essential'};img=im;selected=null;multi.clear();$('projectName').textContent=typeof p.projectName==='string'?p.projectName:'Project';fit();renderUI();toast('Проект открыт')}catch(err){toast('Неверный или повреждённый файл проекта')}};
const clipboardPrefix='Skeleton Studio blocks v1\n';
const editableTarget=target=>target instanceof Element&&(target.isContentEditable||target.closest('input,textarea,select'));

document.addEventListener('copy',event=>{
 if(editableTarget(event.target)||drag||!event.clipboardData)return;
 const blocks=selectedBlocks();
 if(!blocks.length||String(window.getSelection()))return;
 event.clipboardData.setData('text/plain',clipboardPrefix+JSON.stringify(blocks));
 event.preventDefault();
 toast('Скопировано слоёв: '+blocks.length);
});

document.addEventListener('paste',event=>{
 if(editableTarget(event.target)||drag||!state.width)return;
 const payload=event.clipboardData?.getData('text/plain');
 if(!payload?.startsWith(clipboardPrefix))return;
 event.preventDefault();
 try{
   const blocks=JSON.parse(payload.slice(clipboardPrefix.length));
   if(!Array.isArray(blocks)||!blocks.length||blocks.length>1000||!blocks.every(validProjectBlock)){
     toast('Не удалось вставить слои');
     return;
   }
   insertBlocks(duplicateBlocks(blocks));
 }catch{
   toast('Не удалось вставить слои');
 }
});

document.addEventListener('keydown',event=>{
 if(editableTarget(event.target))return;
 if(event.key==='Escape'){
   if(drag)cancelGesture();
   else if(drawingRectangle)setRectangleTool(false);
   else{selectBlock(null,false);renderUI()}
   return;
 }
 if(drag){
   if(event.key==='Alt'&&drag.mode==='move'){event.preventDefault();startDragCopy()}
   return;
 }
 const key=event.key.toLowerCase();
 if((event.metaKey||event.ctrlKey)&&!event.altKey){
   if(key==='d'&&selected){
     event.preventDefault();
     if(!event.repeat)insertBlocks(duplicateBlocks(selectedBlocks()));
   }else if(key==='z'){
     event.preventDefault();
     event.shiftKey?redo():undo();
   }else if(key==='y'){
     event.preventDefault();
     redo();
   }
 }else if(!event.metaKey&&!event.ctrlKey&&!event.altKey){
   if(event.code==='KeyR'&&state.width&&!event.repeat){
     event.preventDefault();
     setRectangleTool(!drawingRectangle);
   }else if((key==='delete'||key==='backspace')&&selected){
     event.preventDefault();
     $('delete').click();
   }
 }
});
updateButtons();
