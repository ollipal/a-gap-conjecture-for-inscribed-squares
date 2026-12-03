# final_C: as final_B with the second arc ending at (60,-91)/109 (larger margin); the segment leaving the first arc at (-3/5,4/5) is tangent to the unit circle
R1 2.415
DELTA 1/1000
inner 0 1/2          # arc from (1,0) to (-3/5,4/5), split at (3/5,4/5) for the certificate
inner 1/2 2
v -11/5 -2/5         # = (-3/5,4/5) + 2 (-4/5,-3/5), on the tangent line -3x + 4y = 5
inner -3 -7/13       # arc from (-4/5,-3/5) to (60/109,-91/109)
v -3/5 -11/5
outer -5/7 -1/5      # arc of radius R between the directions (12,-35) and (12,-5)
v 11/10 -1/2
