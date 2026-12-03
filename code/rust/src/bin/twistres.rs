// Illustration only. Plain f64. EVERYTHING PRINTED IS FLOATING POINT, UNCONFIRMED.
// Prediction test: integer triple (a,b,k) of equal parity -> leading-order start -> Newton on the
// square equations of the logarithmic spiral e^{(i-kappa)t}, t0=0, unknowns (t1,t2,t3,kappa),
// orientation z1-z3 = i(z0-z2).
use std::f64::consts::PI;
fn z(k:f64,t:f64)->(f64,f64){let r=(-k*t).exp();(r*t.cos(),r*t.sin())}
fn f(x:[f64;4])->[f64;4]{let k=x[3];let z0=(1.0,0.0);let z1=z(k,x[0]);let z2=z(k,x[1]);let z3=z(k,x[2]);
 // i(z0-z2) = (-(y0-y2), x0-x2)
 [z0.0+z2.0-z1.0-z3.0, z0.1+z2.1-z1.1-z3.1, z1.0-z3.0+(z0.1-z2.1), z1.1-z3.1-(z0.0-z2.0)]}
fn solve4(mut a:[[f64;5];4])->Option<[f64;4]>{for i in 0..4{let mut p=i;for r in i+1..4{if a[r][i].abs()>a[p][i].abs(){p=r;}}a.swap(i,p);if a[i][i].abs()<1e-300{return None;}
 for r in 0..4{if r!=i{let q=a[r][i]/a[i][i];for c in i..5{a[r][c]-=q*a[i][c];}}}}
 Some([a[0][4]/a[0][0],a[1][4]/a[1][1],a[2][4]/a[2][2],a[3][4]/a[3][3]])}
fn newton(mut x:[f64;4])->Option<([f64;4],f64)>{for _ in 0..80{let fx=f(x);let mut a=[[0.0;5];4];
  for j in 0..4{let h=1e-7;let mut p=x;p[j]+=h;let mut m=x;m[j]-=h;let fp=f(p);let fm=f(m);for i in 0..4{a[i][j]=(fp[i]-fm[i])/(2.0*h);}}
  for i in 0..4{a[i][4]=-fx[i];} let d=solve4(a)?; let mut s=1.0; let n:f64=d.iter().map(|v|v*v).sum::<f64>().sqrt(); if n>0.5{s=0.5/n;}
  for j in 0..4{x[j]+=s*d[j];} if !x.iter().all(|v|v.is_finite()){return None;}}
 let r=f(x).iter().fold(0.0f64,|m,v|m.max(v.abs())); Some((x,r))}
fn main(){
 println!("ALL NUMBERS BELOW: floating point, unconfirmed (f64, Newton, no enclosures). Illustration only.");
 let cert=[0.010253217190158077,0.011416758708564341,0.013087436925354472,0.016036382297031904,0.02269500020820841,0.024263499022630913,0.026608666962060717,0.027057166036257146,0.030978117777112888,0.034754213855486126,0.035308470953414318,0.037747889436319878,0.038354466475286751,0.04548892462105939,0.048630402958552488,0.05241184736630434,0.05401468934364595,0.054748688146482288,0.05510136103717382,0.055275119394270975,0.10027465611797834];
 // validation: start exactly at a certified solution (s=+1 labelling) -> must stay
 let v=newton([12.206859805655368,-0.6664176447442134,-6.610186535640996,0.038354466475286751]).unwrap();
 println!("validation (start at certified 0.0383544665): kappa {:.12}, residual {:.1e}",v.0[3],v.1);
 let v=newton([12.3,-0.6,-6.5,0.03]); println!("validation, negative: generic non-solution start has residual before Newton {:.3} (not zero)",f([12.3,-0.6,-6.5,0.03]).iter().fold(0.0f64,|m,x|m.max(x.abs()))); let _=v;
 println!("triple (a,b,k), sign, lead kappa0 = 2k/(pi(a^2-b^2)), Newton kappa, final A/pi B/pi Delta/pi, |z0-z2| , match with certified list");
 let mut found:Vec<(f64,i32,i32,i32)>=vec![];
 for a in 0..=14i32{for b in -16..=16i32{for k in -8..=8i32{ if k==0{continue;} if (a-b).rem_euclid(2)!=0||(a-k).rem_euclid(2)!=0{continue;}
  if a*a==b*b{continue;} let k0=2.0*(k as f64)/(PI*((a*a-b*b) as f64)); if k0<0.0085||k0>0.12{continue;}
  if k0*PI*((a.abs().max(b.abs())) as f64)>1.0{continue;}
  for &sg in &[1.0,-1.0]{ let (af,bf,kf)=(a as f64,b as f64,k as f64);
   let aa=PI*af+sg*k0*PI*bf; let bb=PI*bf-sg*k0*PI*af; let dl=PI*kf+sg*k0*k0*PI*PI*af*bf;
   let x=[(bb-aa-dl)/2.0,-aa,(-aa-dl-bb)/2.0,k0];
   if let Some((y,r))=newton(x){ if r<1e-11&&y[3]>1e-4{ let aa=-y[1];let bb=y[0]-y[2];let dl=y[1]-y[0]-y[2];
     let same=((aa/PI).round() as i32==a)&&((bb/PI).round() as i32==b)&&((dl/PI).round() as i32==k);
     let d02=((1.0-z(y[3],y[1]).0).powi(2)+z(y[3],y[1]).1.powi(2)).sqrt(); if d02<1e-6{continue;}
     let m=cert.iter().find(|c|((*c)-y[3]).abs()<1e-9);
     if same{ if !found.iter().any(|q|(q.0-y[3]).abs()<1e-10){found.push((y[3],a,b,k));}
      println!(" ({:2},{:3},{:2}) sg={:+} k0={:.6} -> kappa={:.10} ({:+.1}%)  A/pi={:+.4} B/pi={:+.4} D/pi={:+.4} diag {:.3}  {}",a,b,k,sg as i32,k0,y[3],100.0*(k0/y[3]-1.0),aa/PI,bb/PI,dl/PI,d02,
        match m{Some(c)=>format!("= certified {:.10}",c),None=>"NOT in certified list (new, unconfirmed)".to_string()});}}}
  }}}}
 let hit=cert.iter().filter(|c|found.iter().any(|q|(q.0-**c).abs()<1e-9)).count();
 println!("certified values reproduced from an integer triple: {} of 21; distinct Newton limits in class: {}",hit,found.len());
 for c in cert.iter(){ if !found.iter().any(|q|(q.0-*c).abs()<1e-9){println!("  not reproduced: {:.10}",c);} }
}
