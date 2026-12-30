
const ten = Array.from({length:180},(_,i)=>10n**BigInt(i));
const goodSuffix = x => x >=6n && x <=9n;
function goodDigits(x,min,max) {
  if(x<0n)return false;
  do { const d=x%10n;if(d<min||d>max)return false;x/=10n; }while(x);
  return true;
}
function sqrt(n) {
  if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}
}
function max(a,b){return a>b?a:b;}
function min(a,b){return a<b?a:b;}
function intervals(n,k,m,limit){
  let states=[], t=ten[n];
  for(let d=0n;d<=333n;d++){
    if(!goodDigits(d,0n,3n))continue;
    const low=max(1n,(d*t+m+20n)/20n),high=min(limit,((d+1n)*t+m)/20n);
    if(low>high||low*low>=(m+1n)*t*t||high*high<m*t*t)continue;
    states.push([d,m]);
  }
  for(let j=1;j<=k;j++){
    const next=[], width=ten[n-j], scale=ten[2*n-j];
    for(const [p,s] of states) for(let u=0n;u<4n;u++){
      const P=10n*p+u;
      const low=max(1n,(P*width+m+20n)/20n),high=min(limit,((P+1n)*width+m)/20n);
      if(low>high)continue;
      const lo=min(9n,max(6n,low*low/scale-10n*s));
      const hi=min(9n,high*high/scale-10n*s);
      if(low*low>=scale*(10n*s+10n))continue;
      for(let d=lo;d<=hi;d++) next.push([P,10n*s+d]);
    }
    states=next;
    if(!states.length)return [];
  }
  const width=ten[n-k],scale=ten[2*n-k],result=[];
  for(const [p,s] of states){
    const B0=p*width, B1=(p+1n)*width-1n;
    const sq0=s*scale,sq1=(s+1n)*scale-1n;
    const u=sqrt(sq0),v=sqrt(sq1);
    const lo=max(max(1n,(B0+m+20n)/20n),u+(u*u===sq0?0n:1n));
    const hi=min(min(limit,(B1+m+1n)/20n),v);
    if(lo<=hi)result.push([lo,hi]);
  }
  return result;
}
function tails(k,m){
  let states=[0n];
  for(let j=0;j<k;j++){
    const next=[], height=ten[j],mod=10n*height;
    for(const a of states)for(let d=0n;d<10n;d++){
      const q=a+d*height;
      if(!goodSuffix(q*q/height%10n))continue;
      const B=((20n*q-m-1n)%mod+mod)%mod;
      if(B/height>3n)continue;
      next.push(q);
    }
    states=next;
    if(!states.length)break;
  }
  return states.sort((a,b)=>a<b?-1:a>b?1:0);
}
function lowerBound(a,v){let l=0,h=a.length;while(l<h){const mid=(l+h)>>1;if(a[mid]<v)l=mid+1;else h=mid;}return l;}

const allowBlock=Array.from({length:1000},(_,x)=>x>=666&& x%10>=6&&(Math.floor(x/10)%10)>=6);
function middleOK(z,n) {
  while(n>=3){if(!allowBlock[Number(z%1000n)])return false;z/=1000n;n-=3;}
  while(n>0){if(z%10n<6n)return false;z/=10n;n--;}
  return true;
}

function tryOdd(n,k=Math.floor(n/2),overlap=3){
  const t=ten[n],limit=10n*((5n*t+1n)/3n)-6n;
  const tailDigits=n-k+overlap;
  if(tailDigits>2*n-k)throw Error("overlap beyond the square block");
  const radix=ten[tailDigits], stat={n,k,possibleM:0,leading:0,trailing:0,checked:0,found:[]};
  for(let m=0n;m<289n;m++){
    if(!goodSuffix(m%10n))continue;
    const top=intervals(n,k,m,limit);if(!top.length)continue;
    ++stat.possibleM;stat.leading+=top.length;
    const tail=tails(tailDigits,m);stat.trailing+=tail.length;
    for(const [a,b] of top)for(let q=a/radix;q<=b/radix;q++){
      const lo=max(0n,a-q*radix),hi=min(radix-1n,b-q*radix);
      for(let i=lowerBound(tail,lo);i<tail.length&&tail[i]<=hi;i++){
        const offset=q*radix+tail[i];
        stat.checked++;
        if(middleOK(offset*offset/radix,n-overlap)){
          const x=10n*t*t-offset;
          if(!goodDigits(x*x,6n,9n))throw Error("candidate failed raw square validation");
          stat.found.push({offset:String(offset),x:String(x)});
        }
      }
    }
  }
  return stat;
}


for (const raw of process.argv.slice(2)) {
  const [n, overlap] = raw.split(":").map(Number);
  if (!Number.isInteger(n) || n < 5 || n > 50) throw Error("expected n between 5 and 50");
  if (!Number.isInteger(overlap) || overlap < 0 || overlap > n) throw Error("expected overlap between zero and n");
  const start=performance.now(), result=tryOdd(n, Math.floor(n/2), overlap);
  console.log(JSON.stringify({...result,seconds:(performance.now()-start)/1000}));
}
