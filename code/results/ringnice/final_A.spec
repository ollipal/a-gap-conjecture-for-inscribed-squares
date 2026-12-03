# final_A: 9 pieces (2 arcs of the unit circle, 1 arc of radius R, 6 segments); all corners in fifths
R1 2.415
DELTA 1/1000
inner 0 1/2          # arc from (1,0) to (-3/5,4/5), split at (3/5,4/5) for the certificate
inner 1/2 2
v -12/5 -1/5
inner -3 -3/5        # arc from (-4/5,-3/5) to (8/17,-15/17)
v -3/5 -11/5
outer -5/7 -1/5      # arc of radius R between the directions (12,-35) and (12,-5)
v 6/5 -3/5
