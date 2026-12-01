#!/bin/bash
# Assemble rows.tsv from raw/: name, n, cyclic squares, S_cyc (largest cyclic side), rho_lo,
# r_R forward/backward (exact thresholds, rlarge check), g and g_g (FLOATING POINT), ratios.
D=$(dirname "$0")
printf "name\tn\tcyclic\tfamilies\tScyc\trho_lo\trRf\trRb\tg_fp\tgg_fp\tg/rho\tgg/g\tScyc/g\trR/g(min dir)\trR/rho(min dir)\n"
grep -v "^#" $D/polys.txt | while IFS='|' read -r name poly; do id=$(echo "$name" | tr -c 'A-Za-z0-9\n' '_')
  rl=$D/raw/$id.rl; gp=$D/raw/$id.gap; gg=$D/raw/$id.gg
  n=$(echo "$poly" | tr ';' '\n' | wc -l)
  g=$(grep -o " g [0-9.]*" $gp 2>/dev/null | tail -1 | awk '{print $2}')
  g2=$(grep -o " g [0-9.]*" $gg 2>/dev/null | tail -1 | awk '{print $2}')
  if grep -q "^VERDICT" $rl 2>/dev/null; then
    rho=$(grep -o "rho in \[[0-9.]*" $rl | head -1 | sed 's/.*\[//')
    fam=$(grep -o "sliding families [0-9]*" $rl | awk '{print $3}')
    awk -v name="$name" -v n=$n -v rho=$rho -v fam=$fam -v g="$g" -v g2="$g2" '
      / cyclic /{c++; for(i=1;i<=NF;i++){if($i=="side")s=$(i+1); if($i=="theta_f")tf=$(i+1); if($i=="theta_b")tb=$(i+1)}; if(s>S)S=s; if(tf>F)F=tf; if(tb>B)B=tb}
      END{m=(F<B)?F:B; if(g=="")g="NA"; if(g2=="")g2="NA";
        printf "%s\t%d\t%d\t%s\t%.6g\t%.6g\t%.6g\t%.6g\t%s\t%s\t%s\t%s\t%s\t%s\t%.4f\n", name,n,c,fam,S,rho,F,B,g,g2,
          (g=="NA"?"NA":sprintf("%.4f",g/rho)), (g=="NA"||g2=="NA"?"NA":sprintf("%.4f",g2/g)), (g=="NA"?"NA":sprintf("%.4f",S/g)), (g=="NA"?"NA":sprintf("%.4f",m/g)), m/rho}' $rl
  else printf "%s\t%d\tNA(rlarge timeout)\t\t\t\t\t\t%s\t%s\n" "$name" $n "${g:-NA}" "${g2:-NA}"; fi
done
