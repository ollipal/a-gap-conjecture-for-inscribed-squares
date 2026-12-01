# summary of a `doorcont hub` file (tab separated)
BEGIN{FS="\t"; minl=1e9; mint=1e9; minS=1e9; bS=1e9}
$1=="HUB"{
  n++; if($8%2==1)odd++; if($15==1)par++;
  if($9==0)nopure++; if($10==0)nononpure++;
  if($13+0<minl){minl=$13+0; sl=$2}
  if($14+0<mint){mint=$14+0; st=$2}
  if($7+0<minS){minS=$7+0; sS=$2}
  if($6>=1 && $5>=1){b++; if($7+0<bS){bS=$7+0; tS=$2}}
}
END{
  print "rows", n, "| odd number of squares", odd, "| parity_ok (J and rooms odd, pure = sum of room squares minus door squares)", par;
  print "no pure square:", nopure+0, "| no non-pure square:", nononpure+0;
  print "LEMMA  min (smallest non-pure square)/min(shortest door, delta):", minl, "(seed", sl ")   [claim for rooms with (P): >= 0.70711]";
  print "THEOREM min (smallest square)/bound:", mint, "(seed", st ")   [claim: >= 1]";
  print "min S/(shortest door):", minS, "(seed", sS ")   | delta >= door and rho >= door:", b+0, "rows, min S/door", bS, "(seed", tS ")";
}
