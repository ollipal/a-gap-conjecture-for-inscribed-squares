// Illustration only. Plain f64. EVERYTHING PRINTED IS FLOATING POINT, UNCONFIRMED.
use std::f64::consts::PI;
#[derive(Clone,Copy,Debug)] struct C{re:f64,im:f64}
impl C{fn new(a:f64,b:f64)->C{C{re:a,im:b}} fn conj(self)->C{C::new(self.re,-self.im)}
 fn abs(self)->f64{self.re.hypot(self.im)} fn n2(self)->f64{self.re*self.re+self.im*self.im}

 fn exp(self)->C{let e=self.re.exp();C::new(e*self.im.cos(),e*self.im.sin())}
 fn cosh(self)->C{C::new(self.re.cosh()*self.im.cos(),self.re.sinh()*self.im.sin())}}
use std::ops::*;
impl Add for C{type Output=C;fn add(self,o:C)->C{C::new(self.re+o.re,self.im+o.im)}}
impl Sub for C{type Output=C;fn sub(self,o:C)->C{C::new(self.re-o.re,self.im-o.im)}}
impl Mul for C{type Output=C;fn mul(self,o:C)->C{C::new(self.re*o.re-self.im*o.im,self.re*o.im+self.im*o.re)}}
impl Mul<f64> for C{type Output=C;fn mul(self,o:f64)->C{C::new(self.re*o,self.im*o)}}
impl Div for C{type Output=C;fn div(self,o:C)->C{let d=o.n2();let n=self*o.conj();C::new(n.re/d,n.im/d)}}
const I:C=C{re:0.0,im:1.0};
// curve: point, derivative, primitive f of radial lambda (f' = Im(conj z z')/2)
struct Curve{z:Box<dyn Fn(f64)->C>,dz:Box<dyn Fn(f64)->C>,f:Box<dyn Fn(f64)->f64>}
// W_P(u0,u1,u2,u3) = f1+f3-f0-f2 - (Im(conj z0 z1)+Im(conj z2 z3))/2 + |z0+z1-z2-z3|^2/8  (orientation z1-z3 = i(z0-z2))
fn wp(c:&Curve,u:[f64;4])->f64{let z:Vec<C>=u.iter().map(|&t|(c.z)(t)).collect();
 let s=z[0]+z[1]-z[2]-z[3];
 (c.f)(u[1])+(c.f)(u[3])-(c.f)(u[0])-(c.f)(u[2]) -0.5*((z[0].conj()*z[1]).im+(z[2].conj()*z[3]).im)+s.n2()/8.0}
fn gradwp(c:&Curve,u:[f64;4])->[f64;4]{let z:Vec<C>=u.iter().map(|&t|(c.z)(t)).collect();let d:Vec<C>=u.iter().map(|&t|(c.dz)(t)).collect();
 let s=z[0]+z[1]-z[2]-z[3]; let fp=|j:usize|0.5*(z[j].conj()*d[j]).im;
 [-fp(0)-0.5*(d[0].conj()*z[1]).im+0.25*(s.conj()*d[0]).re,
   fp(1)-0.5*(z[0].conj()*d[1]).im+0.25*(s.conj()*d[1]).re,
  -fp(2)-0.5*(d[2].conj()*z[3]).im-0.25*(s.conj()*d[2]).re,
   fp(3)-0.5*(z[2].conj()*d[3]).im-0.25*(s.conj()*d[3]).re]}
fn fdgrad(c:&Curve,u:[f64;4])->[f64;4]{let h=1e-5;let mut g=[0.0;4];for j in 0..4{let mut a=u;let mut b=u;a[j]+=h;b[j]-=h;g[j]=(wp(c,a)-wp(c,b))/(2.0*h);}g}
fn maxabs(v:&[f64])->f64{v.iter().fold(0.0,|m,x|m.max(x.abs()))}
fn sqdefect(c:&Curve,u:[f64;4])->f64{let z:Vec<C>=u.iter().map(|&t|(c.z)(t)).collect();
 ((z[0]+z[2]-z[1]-z[3]).abs()).max(((z[1]-z[3])-I*(z[0]-z[2])).abs())}
fn solve4(mut a:[[f64;5];4])->[f64;4]{for i in 0..4{let mut p=i;for r in i+1..4{if a[r][i].abs()>a[p][i].abs(){p=r;}}a.swap(i,p);
 for r in 0..4{if r!=i{let f=a[r][i]/a[i][i];for k in i..5{a[r][k]-=f*a[i][k];}}}}
 [a[0][4]/a[0][0],a[1][4]/a[1][1],a[2][4]/a[2][2],a[3][4]/a[3][3]]}
fn main(){
 println!("ALL NUMBERS BELOW: floating point, unconfirmed (f64, no enclosures). Illustration only.");
 // ---- Validation 1: ellipse (2cos t, sin t), exact square corners (+-2/sqrt5, +-2/sqrt5); f(t)=t
 let ell=Curve{z:Box::new(|t|C::new(2.0*t.cos(),t.sin())),dz:Box::new(|t|C::new(-2.0*t.sin(),t.cos())),f:Box::new(|t|t)};
 let t0=(2.0f64).atan(); // cos=1/sqrt5, sin=2/sqrt5
 let u=[t0,PI-t0,PI+t0,2.0*PI-t0];
 println!("V1 ellipse known square: square defect {:.2e}, |grad W_P| (analytic) {:.2e}, W_P - (f1+f3-f0-f2) = {:.2e}",sqdefect(&ell,u),maxabs(&gradwp(&ell,u)),wp(&ell,u)-((ell.f)(u[1])+(ell.f)(u[3])-(ell.f)(u[0])-(ell.f)(u[2])));
 let v=[0.3,1.9,3.3,5.5]; let ga=gradwp(&ell,v);let gf=fdgrad(&ell,v);
 println!("V1 ellipse generic point: analytic grad {:?}\n                           finite-diff   {:?}",ga,gf);
 let un=[t0+0.01,PI-t0,PI+t0,2.0*PI-t0];
 println!("V1 negative case (t0 moved by 0.01, not a square): |grad W_P| = {:.3e} (must be far from 0)",maxabs(&gradwp(&ell,un)));
 // ---- Validation 2: spiral t^(-1/2), certified square C1 (midpoints of the certified enclosures), s=+1
 let sp=Curve{z:Box::new(|t|C::new(t.cos(),t.sin())*t.powf(-0.5)),
   dz:Box::new(|t|(C::new(-t.sin(),t.cos())*t.powf(-0.5))+(C::new(t.cos(),t.sin())*(-0.5*t.powf(-1.5)))),f:Box::new(|t|0.5*t.ln())};
 let c1=[125.754061906983955,139.95438417214403,122.72513276732514,111.667782348840155];
 println!("V2 spiral t^-1/2 at certified square C1: square defect {:.2e}, |grad W_P| {:.2e}, critical value W_P = {:.9}, (f1+f3-f0-f2) = {:.9}",
   sqdefect(&sp,c1),maxabs(&gradwp(&sp,c1)),wp(&sp,c1),0.5*((c1[1]*c1[3])/(c1[0]*c1[2])).ln());
 let v=[20.0,23.1,17.2,15.5];println!("V2 generic point: analytic grad {:?}\n                  finite-diff   {:?}",gradwp(&sp,v),fdgrad(&sp,v));
 // ---- Check 3: dBt = E1 dpsi1 + E3 dpsi3 on g=1/theta, pattern (j,-j)
 let g=|x:f64|1.0/x; let gg=|x:f64|x.ln();
 let geom=|m:f64,eta:f64,j:f64|{let u0=m+(PI+eta)/2.0;let u2=m-(PI+eta)/2.0;let r0=g(u0).sqrt();let r2=g(u2).sqrt();
   let sg=(r0+r2)/2.0;let de=(r2-r0)/2.0;let s=(eta/2.0).sin();let k=(eta/2.0).cos();
   let o1=(de*(k-s)/(sg*(k+s))).atan();let o3=(de*(k+s)/(sg*(k-s))).atan();
   let p1=sg*sg*(1.0+eta.sin())+de*de*(1.0-eta.sin());let p3=sg*sg*(1.0-eta.sin())+de*de*(1.0+eta.sin());
   let ps1=m+PI+2.0*PI*j+o1;let ps3=m-2.0*PI*j-o3;
   (gg(u0)+gg(u2)-gg(ps1)-gg(ps3),ps1,ps3,p1-g(ps1),p3-g(ps3))};
 for &(m,eta,j) in &[(130.0,-0.2,2.0),(100.0,0.3,2.0),(1000.0,-0.05,5.0)]{let h=1e-5;
   let (_,_,_,e1,e3)=geom(m,eta,j);
   let a=geom(m+h,eta,j);let b=geom(m-h,eta,j);let c=geom(m,eta+h,j);let d=geom(m,eta-h,j);
   let dm=(a.0-b.0)/(2.0*h);let de_=(c.0-d.0)/(2.0*h);
   let rm=e1*(a.1-b.1)/(2.0*h)+e3*(a.2-b.2)/(2.0*h);let re=e1*(c.1-d.1)/(2.0*h)+e3*(c.2-d.2)/(2.0*h);
   println!("C3 m={} eta={} j={}: dBt/dm {:.6e} vs E1 psi1_m+E3 psi3_m {:.6e}; dBt/deta {:.6e} vs {:.6e}",m,eta,j,dm,rm,de_,re);}
 // ---- Check 4: the 21 certified resonances of log spirals (midpoints of certified enclosures)
 let res:[(f64,f64,f64,f64,f64);21]=[
 (0.010253217190158077,1.0,12.136593892626953,-25.582571894709469,-31.559178795423033),
 (0.011416758708564341,-1.0,-8.13747997463284,-28.458475608889407,-23.520992513404994),
 (0.013087436925354472,1.0,18.645620904521128,-0.3999738854137646,-12.764622465129379),
 (0.016036382297031904,-1.0,-8.133490511575227,-22.145447713400325,-17.206525346844177),
 (0.02269500020820841,1.0,12.15710747914761,-6.828639564245932,-12.795596569514788),
 (0.024263499022630913,1.0,37.160070647693585,-0.9963025966864915,-13.060951428666759),
 (0.026608666962060717,1.0,55.815479177021366,-1.256323520467408,-13.191882617218594),
 (0.027057166036257146,-1.0,-8.118475471181493,-15.788484575319729,-10.844108417456656),
 (0.030978117777112888,1.0,18.121929142775818,-7.152576490673783,-12.960724582465067),
 (0.034754213855486126,1.0,24.103591773658507,-7.376488299799565,-13.082003755764023),
 (0.035308470953414318,-1.0,32.459837867482012,-5.084074932765953,-11.98364381394878),
 (0.037747889436319878,1.0,35.794596320216485,-7.734331650120161,-13.283262058234067),
 (0.038354466475286751,1.0,12.206859805655368,-0.6664176447442134,-6.610186535640996),
 (0.04548892462105939,1.0,14.717084229458657,-2.264564093916713,-7.434068345767451),
 (0.048630402958552488,1.0,18.268863023103446,-0.9973092491170159,-6.77469092921722),
 (0.05241184736630434,1.0,24.37565287690528,-1.191629320135581,-6.873009756955314),
 (0.05401468934364595,1.0,30.485753300133841,-1.316941380957875,-6.937119100217617),
 (0.054748688146482288,1.0,36.56744615484349,-1.40363913324651,-6.981787570527997),
 (0.05510136103717382,1.0,42.57672327687241,-1.468996556264357,-7.015622919573412),
 (0.055275119394270975,1.0,47.455839281472656,-1.611937250275777,-7.090069869783821),
 (0.10027465611797834,-1.0,3.771607157655979,-4.018208205343644,-5.078914619119259)];
 println!("C4 resonances: kappa*, s, A/pi, B/pi, Delta/pi, turns spanned, residuals of e^(w Delta)=cosh(wB), e^(-w Delta)=cosh(wA), lead-order kappa = 2 Delta/(A^2-B^2) [meaningful only if kappa*max(|A|,|B|) small]");
 for &(ka,s,t1,t2,t3) in &res{ let (t1,t3)=if s>0.0{(t1,t3)}else{(t3,t1)};
   let a=-t2; let b=t1-t3; let dl=t2-t1-t3; let w=C::new(-ka,1.0);
   let r1=((w*dl).exp()-(w*b).cosh()).abs(); let r2=((w*(-dl)).exp()-(w*a).cosh()).abs();
   let mx=[0.0,t1,t2,t3].iter().cloned().fold(f64::MIN,f64::max);let mn=[0.0,t1,t2,t3].iter().cloned().fold(f64::MAX,f64::min);
   println!(" {:.10} s={:+} A/pi={:+.4} B/pi={:+.4} D/pi={:+.4} turns={:.2} res {:.1e} {:.1e} lead {:.6} kA={:.2} kB={:.2}",ka,s,a/PI,b/PI,dl/PI,(mx-mn)/(2.0*PI),r1,r2,2.0*dl/(a*a-b*b),ka*a.abs(),ka*b.abs());}
 // ---- Check 5: Theorem R illustrated. Pitch kappa(th)=k0(1+e tanh(th/L)) crossing the resonance k0=0.0270571660...
 let k0=0.027057166036257146;let e=0.05;let lam=300.0;
 let lg=move|t:f64|-(k0*(t+e*lam*((t/lam).cosh()).ln())); // log r
 let zz=move|t:f64|C::new(t.cos(),t.sin())*lg(t).exp();
 let fsq=|x:[f64;4]|{let z0=zz(x[0]);let z1=zz(x[0]+x[1]);let z2=zz(x[0]+x[2]);let z3=zz(x[0]+x[3]);
   let a=(z0+z2-z1-z3)/z0;let b=((z3-z1)+I*(z2-z0))/z0;[a.re,a.im,b.re,b.im]}; // s=-1: P3-P1 = -i(P2-P0)
 for &start in &[-200.0,0.0,150.0]{
 let mut x=[start,-8.118475471181493,-15.788484575319729,-10.844108417456656];
 for _ in 0..60{let f=fsq(x);let mut a=[[0.0;5];4];for j in 0..4{let h=1e-6;let mut xp=x;xp[j]+=h;let mut xm=x;xm[j]-=h;let fp=fsq(xp);let fm=fsq(xm);for i in 0..4{a[i][j]=(fp[i]-fm[i])/(2.0*h);}}
   for i in 0..4{a[i][4]=-f[i];} let d=solve4(a);for j in 0..4{x[j]+=d[j];}}
 let f=fsq(x);println!("C5 variable-pitch spiral (pitch from {:.5} to {:.5} through k*={:.5}), Newton from u={}: u={:.6}, t=({:.6},{:.6},{:.6}), residual {:.1e}, local pitch at u {:.7}",
   k0*(1.0-e),k0*(1.0+e),k0,start,x[0],x[1],x[2],x[3],maxabs(&f),k0*(1.0+e*(x[0]/lam).tanh()));}
}
