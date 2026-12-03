// Independent referee check (std only, exact i128 rationals): all inscribed squares of a polygon
// by solving, for each ordered quadruple of edges, the 4x4 linear system of the square
// (p1+p3 = p2+p4, p3-p1 = J(p4-p2)), then cyclic test and midpoint radii of the arcs T_i.
use std::cmp::Ordering;
#[derive(Clone,Copy,Debug)] struct Q{n:i128,d:i128}
fn gcd(a:i128,b:i128)->i128{ if b==0 {a.abs()} else {gcd(b,a%b)} }
impl Q{ fn new(n:i128,d:i128)->Q{ let g=gcd(n,d).max(1); let s= if d<0 {-1} else {1}; Q{n:s*n/g,d:s*d/g} }
 fn i(n:i128)->Q{Q{n,d:1}} fn add(self,o:Q)->Q{Q::new(self.n*o.d+o.n*self.d,self.d*o.d)}
 fn sub(self,o:Q)->Q{Q::new(self.n*o.d-o.n*self.d,self.d*o.d)} fn mul(self,o:Q)->Q{Q::new(self.n*o.n,self.d*o.d)}
 fn div(self,o:Q)->Q{Q::new(self.n*o.d,self.d*o.n)} fn z(self)->bool{self.n==0}
 fn cmp(self,o:Q)->Ordering{(self.n*o.d).cmp(&(o.n*self.d))} fn f(self)->f64{self.n as f64/self.d as f64}}
type P=(Q,Q);
fn d2(a:P,b:P)->Q{let x=a.0.sub(b.0);let y=a.1.sub(b.1);x.mul(x).add(y.mul(y))}
fn main(){
 let a:Vec<String>=std::env::args().collect();
 let v:Vec<P>=a[1].split(';').map(|s|{let c:Vec<Q>=s.split(',').map(|t|{let p:Vec<&str>=t.split('/').collect(); Q::new(p[0].parse().unwrap(), if p.len()>1 {p[1].parse().unwrap()} else {1})}).collect();(c[0],c[1])}).collect();
 let rlo2=Q::new(a[2].parse().unwrap(),a[3].parse().unwrap()); let rhi2=Q::new(a[4].parse().unwrap(),a[5].parse().unwrap());
 let n=v.len(); let e=|k:usize|->P{(v[(k+1)%n].0.sub(v[k].0),v[(k+1)%n].1.sub(v[k].1))};
 let mut sq:Vec<([usize;4],[Q;4])>=vec![]; let mut sing=0; let mut singcons=0;
 for e1 in 0..n{for e2 in 0..n{for e3 in 0..n{for e4 in 0..n{
  let es=[e1,e2,e3,e4]; let d:Vec<P>=es.iter().map(|&k|e(k)).collect(); let b:Vec<P>=es.iter().map(|&k|v[k]).collect();
  // rows: x: p1-p2+p3-p4=0 ; y same ; (p3-p1)_x = -(p4-p2)_y ; (p3-p1)_y = (p4-p2)_x   [J(x,y)=(-y,x)]
  let z=Q::i(0); let neg=|q:Q|z.sub(q);
  let mut m=vec![
   vec![d[0].0,neg(d[1].0),d[2].0,neg(d[3].0), neg(b[0].0.sub(b[1].0).add(b[2].0).sub(b[3].0))],
   vec![d[0].1,neg(d[1].1),d[2].1,neg(d[3].1), neg(b[0].1.sub(b[1].1).add(b[2].1).sub(b[3].1))],
   vec![neg(d[0].0),neg(d[1].1),d[2].0,d[3].1, neg(b[2].0.sub(b[0].0).add(b[3].1.sub(b[1].1)))],
   vec![neg(d[0].1),d[1].0,d[2].1,neg(d[3].0), neg(b[2].1.sub(b[0].1).sub(b[3].0.sub(b[1].0)))]];
  let mut rank=0; let mut piv=vec![];
  for c in 0..4{ let mut r=rank; while r<4 && m[r][c].z(){r+=1} if r==4 {continue} m.swap(rank,r);
   let p=m[rank][c]; for k in 0..5{m[rank][k]=m[rank][k].div(p)}
   for r2 in 0..4{ if r2!=rank && !m[r2][c].z(){ let f=m[r2][c]; for k in 0..5{ let t=m[rank][k].mul(f); m[r2][k]=m[r2][k].sub(t)} } }
   piv.push(c); rank+=1 }
  if rank<4 { sing+=1; let cons=(rank..4).all(|r|m[r][4].z()); if cons { singcons+=1; println!("SINGULAR CONSISTENT edges {:?} rank {}",es,rank);} continue }
  let t:[Q;4]=[m[0][4],m[1][4],m[2][4],m[3][4]];
  if t.iter().all(|x| x.cmp(Q::i(0))!=Ordering::Less && x.cmp(Q::i(1))==Ordering::Less) {
   // nondegenerate?
   let pt=|k:usize|->P{(b[k].0.add(t[k].mul(d[k].0)),b[k].1.add(t[k].mul(d[k].1)))};
   if d2(pt(0),pt(1)).z(){continue}
   sq.push((es,t)); }
 }}}}
 println!("edge quadruples {} singular {} singular-and-consistent {}",n*n*n*n,sing,singcons);
 // dedupe: keep the labelling whose first corner has the smallest (edge,t) position; each square appears 4 times (one orientation only: J fixed) 
 let key=|s:&([usize;4],[Q;4]),k:usize|->(usize,f64){(s.0[k],s.1[k].f())};
 let mut uniq=vec![];
 for s in &sq{ let k0=key(s,0); if (1..4).all(|k|{let kk=key(s,k); kk.0>k0.0||(kk.0==k0.0&&s.1[k].cmp(s.1[0])==Ordering::Greater)}) {uniq.push(*s)} }
 println!("labelled solutions {} distinct squares (first corner minimal) {}",sq.len(),uniq.len());
 let (mut ml,mut conf,mut und,mut cyc)=(0,0,0,0);
 for s in &uniq{
  let pt=|k:usize|->P{(v[s.0[k]].0.add(s.1[k].mul(e(s.0[k]).0)),v[s.0[k]].1.add(s.1[k].mul(e(s.0[k]).1)))};
  let pos=|k:usize|->(usize,Q){(s.0[k],s.1[k])};
  let lt=|a:(usize,Q),b:(usize,Q)|a.0<b.0||(a.0==b.0&&a.1.cmp(b.1)==Ordering::Less);
  // boundary order of corners 1..3 after corner 0 (minimal)
  let fwd=lt(pos(1),pos(2))&&lt(pos(2),pos(3)); let bwd=lt(pos(3),pos(2))&&lt(pos(2),pos(1));
  let side2=d2(pt(0),pt(1));
  if !(fwd||bwd){ println!("square side {:.6} NOT cyclic, edges {:?}",side2.f().sqrt(),s.0); continue } cyc+=1;
  let y:[usize;4]= if fwd {[0,1,2,3]} else {[0,3,2,1]};
  // T_i: from y_i forward (boundary direction) through the others to y_{i-1}; vertices strictly inside
  let mut mu:Option<Q>=None; let mut fts=vec![];
  for i in 0..4{ let (pa,pb)=(pos(y[i]),pos(y[(i+3)%4])); let (ca,cb)=(pt(y[i]),pt(y[(i+3)%4]));
   let m=(ca.0.add(cb.0).div(Q::i(2)),ca.1.add(cb.1).div(Q::i(2))); let mut ft=side2.div(Q::i(4));
   // walk vertices from edge pa.0+1 ... up to edge pb.0 (start vertices), forward
   let mut k=(pa.0+1)%n; let wraps = !lt(pa,pb); let mut steps=0;
   let cnt = if !wraps { pb.0 - pa.0 } else { pb.0 + n - pa.0 };
   while steps<cnt { let dd=d2(v[k],m); if dd.cmp(ft)==Ordering::Greater {ft=dd} k=(k+1)%n; steps+=1 }
   // a corner exactly at a vertex (t=0) of pb is the end itself: distance side/2, harmless
   fts.push(ft); mu=Some(match mu{Some(x)=> if ft.cmp(x)==Ordering::Less {ft} else {x},None=>ft}); }
  let mu=mu.unwrap();
  let st= if mu.cmp(rhi2)!=Ordering::Less {ml+=1;"m-large"} else if mu.cmp(rlo2)==Ordering::Less {conf+=1;"CONFINED"} else {und+=1;"UNDECIDED"};
  println!("square side {:.6} edges {:?} corner0 ({:.4},{:.4}) mu {:.6} FT {:?} : {}",side2.f().sqrt(),s.0,pt(0).0.f(),pt(0).1.f(),mu.f().sqrt(),fts.iter().map(|x|(x.f().sqrt()*1e4).round()/1e4).collect::<Vec<_>>(),st);
 }
 println!("RESULT distinct {} cyclic {} m-large {} confined {} undecided {}",uniq.len(),cyc,ml,conf,und);
}
