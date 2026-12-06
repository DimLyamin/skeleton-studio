'use strict';

// Repeated separators provide row boundaries without requiring OCR. Use the
// pixels inside those boundaries to recover text that the main pass merged.
function structuredRowPatterns(pixels,width,height,scale,rules,protectedBlocks){
 const horizontal=rules.filter(rule=>rule.w*scale>=Math.max(48,width*.12)&&
   rule.w>=rule.h*24&&rule.h*scale<=3);
 const groups=[];
 for(const rule of horizontal){
   const tolerance=Math.max(2/scale,rule.w*.025);
   let group=groups.find(([first])=>Math.abs(rule.x-first.x)<=tolerance&&
     Math.abs(rule.x+rule.w-first.x-first.w)<=tolerance);
   if(!group){group=[];groups.push(group)}
   group.push(rule);
 }
 const patterns=[];
 for(const group of groups){
   if(group.length<3)continue;
   const lines=group.sort((a,b)=>a.y-b.y).filter((line,i)=>!i||(line.y-group[i-1].y)*scale>4);
   if(lines.length<3)continue;
   const left=clamp(Math.round(lines[0].x*scale),0,width),right=clamp(Math.round((lines[0].x+lines[0].w)*scale),0,width);
   let start=0;
   while(start+2<lines.length){
     const pitch=(lines[start+1].y-lines[start].y)*scale;
     if(pitch<13||pitch>height*.26){start++;continue}
     let end=start+1;
     while(end+1<lines.length&&Math.abs((lines[end+1].y-lines[end].y)*scale-pitch)<=pitch*.16)end++;
     if(end-start<2){start++;continue}
     const rows=[];
     // Inspect one interval before the first separator as well. Many lists
     // use dividers below items, with no rule above the first item.
     for(let i=start;i<=end;i++){
       const previous=i>start?lines[i-1]:null;
       const top=Math.max(0,Math.ceil(previous?(previous.y+previous.h)*scale:lines[i].y*scale-pitch));
       const bottom=Math.min(height,Math.floor(lines[i].y*scale));
       const cells=measureRowText(pixels,width,left,right,top,bottom,scale,protectedBlocks);
       rows.push({cells,top,bottom});
     }
     const matched=matchRowPattern(rows,scale);
     if(matched.length)patterns.push(...matched);
     start=end;
   }
 }
 return patterns;
}

function measureRowText(pixels,width,left,right,top,bottom,scale,protectedBlocks){
 const rowWidth=right-left,rowHeight=bottom-top;
 if(rowWidth<1||rowHeight<10)return [];
 const bins=new Map();
 for(let y=top;y<bottom;y+=2)for(let x=left;x<right;x+=3){
   const p=(y*width+x)*4;
   const key=((pixels[p]>>3)<<10)|((pixels[p+1]>>3)<<5)|(pixels[p+2]>>3);
   const bin=bins.get(key)||{count:0,r:0,g:0,b:0};
   bin.count++;bin.r+=pixels[p];bin.g+=pixels[p+1];bin.b+=pixels[p+2];
   bins.set(key,bin);
 }
 const base=[...bins.values()].reduce((mode,bin)=>bin.count>mode.count?bin:mode,{count:0});
 if(base.count<Math.ceil(rowWidth/3)*Math.ceil(rowHeight/2)*.56)return [];
 const r=base.r/base.count,g=base.g/base.count,b=base.b/base.count;
 const ink=new Uint8Array(rowWidth*rowHeight);
 // Use the local fill to pick up quiet labels even on tinted or dark rows.
 for(let y=0;y<rowHeight;y++)for(let x=0;x<rowWidth;x++){
   const p=((y+top)*width+x+left)*4;
   ink[y*rowWidth+x]=Math.max(Math.abs(r-pixels[p]),Math.abs(g-pixels[p+1]),Math.abs(b-pixels[p+2]))>=19;
 }
 for(const block of protectedBlocks){
   if(block.w*scale>rowWidth*.7||block.h*scale>rowHeight*.85)continue;
   const x0=Math.max(left,Math.floor(block.x*scale)),x1=Math.min(right,Math.ceil((block.x+block.w)*scale));
   const y0=Math.max(top,Math.floor(block.y*scale)),y1=Math.min(bottom,Math.ceil((block.y+block.h)*scale));
   if(x1<=x0||y1<=y0)continue;
   for(let y=y0;y<y1;y++)ink.fill(0,(y-top)*rowWidth+x0-left,(y-top)*rowWidth+x1-left);
 }
 const cells=[];
 const hasInk=y=>ink.subarray(y*rowWidth,(y+1)*rowWidth).some(Boolean);
 for(let y=0;y<rowHeight;){
   if(!hasInk(y)){y++;continue}
   const first=y;
   while(y<rowHeight&&hasInk(y))y++;
   const bandHeight=y-first;
   if(bandHeight<3||bandHeight>rowHeight*.56)continue;
   let start=-1,end=-1,minY=y,maxY=first,count=0;
   function finish(){
     const w=end-start+1,h=maxY-minY+1;
     if(start>=0&&w>=h&&h>=3&&count>=w*h*.1){
       const cell=newBlock((left+start)/scale,(top+minY)/scale,w/scale,h/scale,'','text');
       cell.r=Math.floor(cell.h/2);
       cells.push(cell);
     }
     start=-1;minY=y;maxY=first;count=0;
   }
   for(let x=0;x<rowWidth;x++){
     if(start>=0&&x-end>Math.max(3,Math.round(bandHeight*.95)))finish();
     for(let yy=first;yy<y;yy++){
       if(!ink[yy*rowWidth+x])continue;
       if(start<0)start=x;
       end=x;minY=Math.min(minY,yy);maxY=Math.max(maxY,yy);count++;
     }
   }
   finish();
 }
 return cells;
}

function matchRowPattern(rows,scale){
 const tolerance=(a,b)=>Math.max(3/scale,Math.min(a.h,b.h)*.55);
 const aligns=(a,b)=>Math.abs(a.x-b.x)<=tolerance(a,b);
 const stacked=rows.map(({cells})=>cells.find(a=>cells.some(b=>
   b.y>=a.y+a.h&&aligns(a,b)
 )));
 if(stacked.filter(Boolean).length>=2){
   return rows.flatMap(({cells,top,bottom},i)=>{
     const title=stacked[i];
     if(!title||!stacked.some((other,j)=>j!==i&&other&&aligns(title,other)))return [];
     title.name='List title';
     for(const cell of cells){
       if(cell===title)continue;
       cell.name=cell.y>=title.y+title.h&&aligns(cell,title)?'List caption':'List text';
     }
     return [{cells,top:top/scale,bottom:bottom/scale}];
   });
 }
 const table=[];
 for(const row of rows){
   const peers=rows.filter(other=>other!==row);
   const columns=row.cells.filter(cell=>peers.some(peer=>peer.cells.some(other=>
     aligns(cell,other)&&Math.abs((cell.y-other.y)*scale-(row.top-peer.top))<=tolerance(cell,other)*scale
   )));
   if(columns.length<2||columns.at(-1).x-columns[0].x<columns[0].h*3)continue;
   for(const cell of row.cells)cell.name='Table cell';
   table.push({cells:row.cells,top:row.top/scale,bottom:row.bottom/scale});
 }
 return table.length>=2?table:[];
}

// Colour separates compact icons from dark glyphs even when the whitespace
// gap is narrower than the dilation used to join letters into a text line.
function iconLabelPatterns(pixels,width,height,scale,queue,surfaces,tiles){
 const saturated=new Uint8Array(width*height);
 for(let p=0;p<saturated.length;p++){
   const i=p*4,r=pixels[i],g=pixels[i+1],b=pixels[i+2];
   const high=Math.max(r,g,b);
   saturated[p]=high>=135&&high-Math.min(r,g,b)>=30;
 }
 const candidates=tiles.map(({x0,x1,y0,y1},i)=>({x0,x1,y0,y1,tile:tiles[i]}));
 const tileBlocks=tiles.map(({b})=>b);
 const covered=(a,b)=>a.x0<=b.x1&&b.x0<=a.x1&&a.y0<=b.y1&&b.y0<=a.y1;
 for(let seed=0;seed<saturated.length;seed++){
   if(!saturated[seed])continue;
   let count=1,x0=width,y0=height,x1=0,y1=0;
   saturated[seed]=0;queue[0]=seed;
   function visit(p){
     if(saturated[p]){saturated[p]=0;queue[count++]=p}
   }
   for(let i=0;i<count;i++){
     const p=queue[i],x=p%width,y=Math.floor(p/width);
     x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y);
     if(x>0)visit(p-1);
     if(x+1<width)visit(p+1);
     if(y>0)visit(p-width);
     if(y+1<height)visit(p+width);
   }
   const w=x1-x0+1,h=y1-y0+1;
   if(Math.min(w,h)<6||w/h<.55||w/h>1.8||w>width*.22||Math.max(w,h)>120*scale||
      count<w*h*.18)continue;
   const icon={x0,y0,x1,y1};
   const tileIndex=tiles.findIndex(tile=>covered(icon,tile));
   if(tileIndex<0){
     candidates.push(icon);
   }else{
     const tile=tiles[tileIndex];
     // A white hole inside a coloured outline can look like an icon tile at
     // reduced resolution. Use the visible coloured perimeter in that case.
     if(x0<=tile.x0&&y0<=tile.y0&&x1>=tile.x1&&y1>=tile.y1&&
        w<=(tile.x1-tile.x0+1)*1.7&&h<=(tile.y1-tile.y0+1)*1.7){
       candidates[tileIndex]={...icon,tile,inkSeed:seed};
     }
   }
 }
 const parts=[];
 for(const icon of candidates){
   const {x0,x1,y0,y1,tile}=icon;
   const w=x1-x0+1,h=y1-y0+1;
   const surface=surfaces.findLast(s=>s.x0<x0&&x1<s.x1&&s.y0<y0&&y1<s.y1);
   const top=Math.max((surface?.y0??-1)+1,y0-Math.round(h*.34));
   const bottom=Math.min(surface?.y1??height,y1+Math.ceil(h*.95)+1);
   const labels=[];
   for(const direction of [1,-1]){
     const edge=direction>0?x1+1:x0;
     const left=direction>0?edge+1:Math.max((surface?.x0??-1)+1,edge-w*10);
     const right=direction>0?Math.min(surface?.x1??width,edge+w*10):edge-1;
     if(right-left<w)continue;
     const gutter=direction>0?edge:edge-1;
     let light=0;
     for(let y=y0;y<=y1;y++){
       const i=(y*width+gutter)*4;
       if(Math.min(pixels[i],pixels[i+1],pixels[i+2])>=215)light++;
     }
     if(light<h*.68)continue;
     const text=measureRowText(pixels,width,left,right,top,bottom,scale,tileBlocks);
     const gap=b=>direction>0?b.x*scale-edge:edge-(b.x+b.w)*scale;
     const adjacent=text.filter(b=>b.w>=b.h*1.6&&b.h*scale<=h*1.05&&gap(b)>=-scale&&gap(b)<=w*.85);
     const title=adjacent.find(b=>{
       const mid=(b.y+b.h*.5)*scale;
       return mid>=y0-h*.2&&mid<=y1+h*.12;
     });
     if(!title)continue;
     // Prefer dark text as the anchor. This keeps coloured letters, graphics
     // and neighbour icons from being treated as the label of another icon.
     const tx=Math.round(title.x*scale),ty=Math.round(title.y*scale);
     const tw=Math.round(title.w*scale),th=Math.round(title.h*scale);
     let dark=0;
     for(let y=ty;y<ty+th;y++)for(let x=tx;x<tx+tw;x++){
       const i=(y*width+x)*4;
       const lo=Math.min(pixels[i],pixels[i+1],pixels[i+2]);
       const hi=Math.max(pixels[i],pixels[i+1],pixels[i+2]);
       if(lo<150&&hi-lo<=42)dark++;
     }
     if(dark<tw*th*.08)continue;
     labels.push(title,...adjacent.filter(b=>b!==title&&b.y>=title.y+title.h-1&&
       Math.abs(b.x-title.x)*scale<=w*.4));
     break;
   }
   if(!labels.length)continue;
   if(tile&&icon.inkSeed!==undefined){
     Object.assign(tile,{x0,x1,y0,y1,base:Array.from(pixels.slice(icon.inkSeed*4,icon.inkSeed*4+3))});
     Object.assign(tile.b,{x:Math.round(x0/scale),y:Math.round(y0/scale),w:Math.round(w/scale),h:Math.round(h/scale),
       r:Math.round(Math.min(w,h)*.18/scale)});
   }else if(!tile){
     const b=newBlock(x0/scale,y0/scale,w/scale,h/scale,'','image');
     b.r=Math.round(Math.min(w,h)*.18/scale);
     parts.push({...icon,b});
   }
   for(const b of labels){
     const part={x0:Math.round(b.x*scale),y0:Math.round(b.y*scale),
       x1:Math.round((b.x+b.w)*scale)-1,y1:Math.round((b.y+b.h)*scale)-1,b};
     if(!parts.some(other=>covered(part,other)))parts.push(part);
   }
 }
 return parts;
}

// A stack of similarly sized light cards can be more reliable than an
// isolated shadow on a map. Require matching geometry and visible contents.
function floatingCardStack(pixels,width,scale,candidates){
 const rows=[];
 for(const card of candidates){
   const {x0,x1,y0,y1}=card,h=y1-y0+1;
   const innerTop=y0+Math.max(2,Math.round(h*.13));
   const innerBottom=y1-Math.max(2,Math.round(h*.11))+1;
   const scanLeft=x0+Math.max(2,Math.round(h*.09));
   const scanRight=Math.min(x1,scanLeft+Math.round(h*.57));
   let left=scanRight,right=-1,top=innerBottom,bottom=-1;
   for(let y=innerTop;y<innerBottom;y++)for(let x=scanLeft;x<scanRight;x++){
     const i=(y*width+x)*4;
     const high=Math.max(pixels[i],pixels[i+1],pixels[i+2]);
     const low=Math.min(pixels[i],pixels[i+1],pixels[i+2]);
     if(high<145||high-low<48)continue;
     left=Math.min(left,x);right=Math.max(right,x);
     top=Math.min(top,y);bottom=Math.max(bottom,y);
   }
   const iw=right-left+1,ih=bottom-top+1;
   if(iw<h*.14||ih<h*.14||iw>h*.46||ih>h*.48)continue;
   const textLeft=right+Math.max(2,Math.ceil(h*.05));
   const text=measureRowText(pixels,width,textLeft,x1-Math.round(h*.1),innerTop,innerBottom,scale,[]);
   const [title,caption]=text;
   if(text.length!==2||title.w*scale<h*.4||caption.w*scale<h*.7||
      title.x*scale-right>h*.26||Math.abs(title.x-caption.x)*scale>Math.max(2,h*.09)||
      title.y+title.h>caption.y+1||Math.abs((title.y+title.h*.5)*scale-(top+bottom)*.5)>h*.23)continue;
   const icon=newBlock(left/scale,top/scale,iw/scale,ih/scale,'','image');
   icon.r=Math.round(Math.min(iw,ih)*.22/scale);
   rows.push({card,parts:[icon,title,caption]});
 }
 rows.sort((a,b)=>a.card.y0-b.card.y0);
 const stacks=[];
 for(const row of rows){
   const c=row.card,h=c.y1-c.y0+1;
   let stack=stacks.find(items=>{
     const first=items[0].card,prev=items.at(-1).card;
     const gap=c.y0-prev.y1-1,previousGap=items.length>1?prev.y0-items.at(-2).card.y1-1:gap;
     return Math.abs(c.x0-first.x0)<=h*.12&&Math.abs(c.x1-first.x1)<=h*.12&&
       Math.abs(h-(first.y1-first.y0+1))<=h*.14&&gap>=1&&gap<=h*.55&&
       Math.abs(gap-previousGap)<=Math.max(2,h*.13);
   });
   if(!stack){stack=[];stacks.push(stack)}
   stack.push(row);
 }
 return stacks.filter(stack=>stack.length>=3);
}
