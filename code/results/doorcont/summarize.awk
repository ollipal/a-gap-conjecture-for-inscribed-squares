# summary of a `doorcont scan` file (tab separated); see the header line of the file for the columns
BEGIN{FS="\t"; minle=1e9; minld=1e9; minpr=1e9; minthm=1e9; minSw=1e9; minSg=1e9; minM=1e9; bSw=1e9; bSg=1e9; bM=1e9}
$1=="ROW"{
  n++; if($13%2==1)odd++; else even++;
  if($31==1)par++;
  if($14==0)nomix++;
  if($28+0<minle){minle=$28+0; sle=$2}
  if($25+0<minld){minld=$25+0}
  if($29+0<minpr){minpr=$29+0; spr=$2}
  if($30+0<minthm){minthm=$30+0; sthm=$2}
  if($11+0<minSw){minSw=$11+0; sSw=$2}
  if($12+0<minSg){minSg=$12+0; sSg=$2}
  if($14>0 && $15+0<minM){minM=$15+0; sM=$2}
  both=($20%2==1 && $22%2==1); if(both){bo++; if($14==0)bonomix++}
  one=(($20%2)!=($22%2)); if(one){on++; if($14==0)onnomix++}
  if($20%2==0 && $22%2==0){ze++; if($14==0)zenomix++}
  if($20+$22>0 && $14==0)doornomix++;
  # blunt door, deep, large rooms: (P) flag, eta >= w, rho >= w
  if($5==1 && $26>=1 && $27>=1 && $7>=1 && $8>=1){
    b++; if($14==0)bnomix++; if($20+$22>0 && $14==0)bdoornomix++;
    if($11+0<bSw){bSw=$11+0; tSw=$2} if($12+0<bSg){bSg=$12+0; tSg=$2}
    if($14>0 && $15+0<bM){bM=$15+0; tM=$2}
    if($16+0<bMmin || bMmin==""){ if($14>0){bMmin=$16+0; tMmin=$2} }
    if($30+0<bthm || bthm==""){bthm=$30+0}
  }
}
END{
  print "rows", n, "| odd number of squares", odd, "even", even+0, "| parity_ok (all three polygons odd, pure = room squares minus door squares)", par;
  print "no mixed square:", nomix, "| a room has a door square and J has no mixed square:", doornomix+0;
  print "door squares odd in both rooms:", bo+0, "of which without mixed square", bonomix+0;
  print "door squares odd in exactly one room:", on+0, "of which without mixed square", onnomix+0;
  print "door squares even in both rooms:", ze+0, "of which without mixed square", zenomix+0;
  print "LEMMA  min over samples of (smallest mixed square)/min(w,etaA,etaB):", minle, "(seed", sle ")   with depths dA,dB instead:", minld, "   [claim: >= 0.70711]";
  print "CONVEX min over samples of (smallest pure square)/(sqrt2 rho of its room):", minpr, "(seed", spr ")   [claim: >= 1]";
  print "THEOREM min over samples of (smallest square)/bound:", minthm, "(seed", sthm ")   [claim: >= 1]";
  print "all rows: min S/w", minSw, "(seed", sSw ")  min S/g", minSg, "(seed", sSg ")  min (largest mixed)/w", minM, "(seed", sM ")";
  print "blunt, eta >= w, rho >= w:", b+0, "rows | no mixed square", bnomix+0, "| door square but no mixed square", bdoornomix+0;
  print "   min S/w", bSw, "(seed", tSw ")  min S/g", bSg, "(seed", tSg ")  min (largest mixed)/w", bM, "(seed", tM ")  min (smallest mixed)/w", bMmin, "(seed", tMmin ")  min smallest/bound", bthm;
}
