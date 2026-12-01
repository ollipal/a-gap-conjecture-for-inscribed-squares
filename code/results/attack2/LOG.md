# Designed attacks on the gap conjecture, second campaign: log

One block per family: the best member (smallest floating-point S/g), with its exact polygon.
All evaluations of all members are in `evals.tsv` (columns: family, parameters, n, squares, squares with a counting pair of corners, tau, S, rho, g, S/g, polygon; floating point, `gapattack eval`). Proved enclosures (`gapx`) are in `proved.tsv` and `proved_<family>.txt`.

## F01_H_one_room_scaled

- idea: H(m) with one room scaled by k (0.25 to 8)
- members evaluated: 27
- best member: room=0 k=8 (n = 16)
- squares 17, sliding families 0; proved S/g in (2.56608, 2.568648); smallest tau in the family 2.4810
- greedy descent from the best member (float): S/g = 1.87050; end point is not a simple polygon in exact arithmetic (corners touch), discarded
- why it failed: room-sized squares return as soon as the rooms are unequal; the largest is non-local across the big room
- polygon: `-1604,15;15,15;-128,-21;-9561,-2;-9594,-9584;39,-9587;12,-95;41,-12;55,-1396;1249,-1603;1238,14;71,11;-10,101;25,1206;-1403,1190;-1595,597`

## F02_H_two_rooms_scaled

- idea: H(m) with two rooms scaled
- members evaluated: 18
- best member: fixed=1 k=0.25 (n = 16)
- squares 17, sliding families 0; proved S/g in (8.501823, 8.510333); smallest tau in the family 2.4485
- why it failed: same: squares of the size of the larger rooms
- polygon: `-404,15;15,15;-128,-21;-261,-2;-294,-284;39,-287;12,-95;41,-12;55,-1396;1249,-1603;1238,14;71,11;-10,101;25,306;-353,290;-395,147`

## F03_H_rooms_geometric

- idea: H(m), rooms in geometric progression
- members evaluated: 20
- best member: perm=[2, 0, 1] q=3 (n = 16)
- squares 17, sliding families 0; proved S/g in (25.370753, 25.396149); smallest tau in the family 2.2935
- why it failed: hub squares stay; the gap is set by a doorway or slit, S/g large
- polygon: `-1604,15;15,15;-128,-21;-3561,-2;-3594,-3584;39,-3587;12,-95;41,-12;55,-12596;10849,-14403;10838,14;71,11;-10,101;25,1206;-1403,1190;-1595,597`

## F04_P_one_room_scaled

- idea: P(m) with one room scaled
- members evaluated: 21
- best member: room=0 k=5 (n = 13)
- squares 11, sliding families 0; proved S/g in (4.00654, 4.010551); smallest tau in the family 2.5149
- greedy descent from the best member (float): S/g = 2.30174; end point is not a simple polygon in exact arithmetic (corners touch), discarded
- why it failed: room-sized squares return
- polygon: `-480,3;-3,-3;-1797,-1;-1802,-1799;4,-1802;3,-16;7,-421;368,-478;365,1;9,0;0,9;4,361;-428,361`

## F05_P_rooms_geometric

- idea: P(m), rooms in geometric progression
- members evaluated: 12
- best member: perm=[2, 0, 1] q=3 (n = 13)
- squares 5, sliding families 0; proved S/g in (23.777655, 23.801456); smallest tau in the family 2.3357
- why it failed: the single hub square stays non-local; g is the doorway
- polygon: `-480,3;-3,-3;-1077,-1;-1082,-1079;4,-1082;3,-16;7,-3781;3248,-4318;3245,1;9,0;0,9;4,361;-428,361`

## F06_H_rooms_as_wedges

- idea: H(m) with rooms replaced by thin wedges
- members evaluated: 28
- best member: mask=5 t=0.5 (n = 11)
- squares 17, sliding families 0; proved S/g in (31.661581, 31.693274); smallest tau in the family 2.8679
- why it failed: wedge apexes are acute corners with long sides, so g is tiny; hub squares stay
- polygon: `15,15;-128,-21;-597,-592;12,-95;41,-12;55,-1396;1249,-1603;1238,14;71,11;-10,101;-798,299`

## F07_arm_family_G

- idea: Devigili's arm family G(m), small rooms and arm rescaled
- members evaluated: 60
- best member: m=300 small=1 arm=0.3 (n = 16)
- squares 5, sliding families 0; proved S/g in (6.137831, 6.143975); smallest tau in the family 3.1609
- greedy descent from the best member (float): S/g = 1.76950; proved enclosure of the end point (1.768844, 1.770615)
- why it failed: the hub doorways still count at threshold rho; g stays a doorway width
- polygon: `-9900,15;-15,8;-128,-21;-1761,-2;-1794,-1784;39,-1787;12,-95;41,-12;55,-2096;1849,-2403;1838,14;71,11;-10,101;25,1806;-11340,1715;-22680,1564`

## F08_H_L_shaped_room

- idea: H(m) with an L-shaped room
- members evaluated: 15
- best member: room=1 s=0.15 (n = 18)
- squares 7, sliding families 0; proved S/g in (2.932383, 2.935318); smallest tau in the family 3.1053
- greedy descent from the best member (float): S/g = 1.54242; proved enclosure of the end point (1.542417, 1.54396)
- why it failed: squares of the size of the notch and of the room appear
- polygon: `-1604,15;15,15;-128,-21;-1161,-2;-1194,-1184;39,-1187;12,-95;41,-12;55,-1396;1070,-1572;1068,-1329;1247,-1360;1238,14;71,11;-10,101;25,1206;-1403,1190;-1595,597`

## F09_pinwheel_3_rooms

- idea: pinwheel hub, 3 rooms, thin slits
- members evaluated: 27
- best member: h=150 d=0.15 cap=1.25 (n = 12)
- squares 51, sliding families 0; proved S/g in (8.56348, 8.572052); smallest tau in the family 4.4707
- why it failed: many hub squares, all across slits whose two sides are long arcs: non-local
- polygon: `144,44;895,435;277,1218;-621,782;-115,104;-827,559;-1189,-368;-359,-936;-30,-151;-73,-1003;914,-849;991,149`

## F10_pinwheel_4_rooms

- idea: pinwheel hub, 4 rooms
- members evaluated: 27
- best member: h=150 d=0.15 cap=1.25 (n = 16)
- squares 37, sliding families 0; proved S/g in (11.834833, 11.84668); smallest tau in the family 5.3505
- why it failed: same
- polygon: `139,39;903,433;578,1111;-154,990;-50,149;-433,896;-1108,580;-992,-148;-139,-48;-903,-437;-588,-1107;146,-986;41,-139;440,-903;1107,-583;992,144`

## F11_pinwheel_5_rooms

- idea: pinwheel hub, 5 rooms
- members evaluated: 27
- best member: h=150 d=0.15 cap=1.25 (n = 20)
- squares 97, sliding families 0; proved S/g in (12.346986, 12.359346); smallest tau in the family 5.6335
- why it failed: same
- polygon: `147,42;902,431;744,997;167,990;-1,152;-134,989;-718,1027;-882,461;-141,45;-983,182;-1199,-368;-712,-704;-84,-123;-476,-879;-22,-1252;444,-894;86,-118;692,-720;1184,-400;989,151`

## F12_pinwheel_6_rooms

- idea: pinwheel hub, 6 rooms
- members evaluated: 27
- best member: h=150 d=0.15 cap=1.25 (n = 24)
- squares 149, sliding families 0; proved S/g in (13.880904, 13.894799); smallest tau in the family 5.7295
- why it failed: same
- polygon: `143,49;898,429;845,921;369,930;38,147;75,992;-374,1197;-625,787;-108,102;-831,564;-1219,274;-992,-152;-146,-39;-896,-433;-847,-915;-369,-933;-36,-146;-74,-997;372,-1197;627,-785;110,-105;831,-568;1217,-273;991,148`

## F13_pinwheel_unequal

- idea: pinwheel hub, unequal rooms
- members evaluated: 60
- best member: k=5 q=5 h=100 (n = 15)
- squares 183, sliding families 0; proved S/g in (4.78564, 4.790431); smallest tau in the family 2.8815
- greedy descent from the best member (float): S/g = 2.56036; end point is not a simple polygon in exact arithmetic (corners touch), discarded
- why it failed: same; large rooms add room-sized squares
- polygon: `101,35;4710,1663;269,4990;3,104;-30,1003;-929,360;-93,36;-958,287;-629,-770;-54,-78;-566,-820;541,-838;60,-85;603,-799;967,256`

## F14_pinwheel_long_wedge

- idea: pinwheel hub with one long thin wedge room
- members evaluated: 18
- best member: angle=0.4 length=40 h=100 (n = 9)
- squares 55, sliding families 0; proved S/g in (6.39883, 6.405235); smallest tau in the family 2.8338
- why it failed: the wedge apex makes g small; hub squares stay
- polygon: `97,18;38948,9120;33673,21583;86,54;805,593;-933,-358;-94,-35;-909,-417;988,172`

## F15_chamber_with_pocket_hubs

- idea: big chamber with one to three small three-room hubs in pockets
- members evaluated: 27
- best member: w=8 b=50 hubs=2 (n = 57)
- squares 296, sliding families 44; proved S/g in (1.618876, 1.620497); smallest tau in the family 2.0847
- greedy descent from the best member (float): S/g = 1.58635; end point is not a simple polygon in exact arithmetic (corners touch), discarded
- why it failed: the chamber keeps its own squares of side about sqrt2 rho; they are non-local
- polygon: `986,170;818,463;848,481;863,454;845,444;870,400;913,425;888,469;870,457;856,484;881,499;892,481;935,505;910,549;867,524;877,506;851,491;837,517;855,528;829,570;786,546;811,503;830,513;844,487;814,470;646,763;4,999;-639,769;-810,477;-839,495;-825,521;-807,510;-781,553;-825,578;-850,535;-832,525;-847,499;-873,514;-863,532;-905,558;-930,514;-888,489;-876,506;-850,492;-866,466;-884,476;-909,433;-866,408;-841,451;-858,462;-844,488;-814,470;-985,178;-868,-497;-346,-938;338,-942;864,-504`

## F16_two_hubs_on_a_corridor

- idea: two small hubs joined by a corridor
- members evaluated: 8
- best member: w=60 b=150 l=300 (n = 52)
- squares 129, sliding families 63; proved S/g in (12.601386, 12.614); smallest tau in the family 5.1414
- why it failed: squares across the corridor and in the hubs; many sliding families
- polygon: `-300,-122;298,-131;305,-35;364,-33;356,-122;310,-122;313,-272;464,-273;467,-130;416,-129;416,-37;507,-34;511,-83;660,-80;659,71;509,68;509,21;424,22;419,117;464,113;464,260;312,265;317,116;358,116;361,27;303,27;297,122;-303,127;-297,34;-360,31;-356,125;-315,120;-316,269;-469,269;-466,123;-423,126;-421,38;-508,35;-512,76;-663,78;-661,-71;-513,-70;-511,-26;-421,-24;-421,-122;-464,-122;-467,-266;-319,-267;-320,-118;-360,-112;-355,-25;-298,-24`

## F17_tapered_band

- idea: tapered band (quadrilateral with non-parallel long sides)
- members evaluated: 16
- best member: aspect=4 taper=0.5 (n = 4)
- squares 3, sliding families 2; proved S/g in (1.891103, 1.910205); smallest tau in the family 2.8284
- greedy descent from the best member (float): S/g = 1.87777; proved enclosure of the end point (1.878972, 1.897951)
- why it failed: a square sits at the wide end with corners on three sides; g = rho
- polygon: `0,-500;4000,-250;4000,240;0,510`

## F18_kite_and_triangle

- idea: kites and thin triangles
- members evaluated: 19
- best member: triangle apex=60 skew=0 (n = 3)
- squares 3, sliding families 0; proved S/g in (1.856402, 1.858261); smallest tau in the family 2.4941
- why it failed: one square with a side on the longest side; non-local (diagonal reach 2 rho or more)
- polygon: `0,0;1732,-1000;1732,1000`

## F19_tapered_band_pocket_caps

- idea: tapered band with pockets as end caps
- members evaluated: 8
- best member: aspect=6 taper=0.95 pocket=150 (n = 20)
- squares 14, sliding families 14; proved S/g in (2.521472, 2.523996); smallest tau in the family 2.8284
- why it failed: the band keeps its end square; pockets add small squares
- polygon: `1,-500;6001,-477;6003,-31;6059,-31;6060,-85;6209,-84;6212,63;6060,66;6057,10;6001,10;5999,458;1,508;1,26;-58,26;-58,82;-207,77;-213,-71;-61,-69;-59,-14;-3,-13`

## F20_zigzag_band

- idea: zigzag band with tapering width
- members evaluated: 48
- best member: segments=2 turn=60 taper=0.8 pointed=false (n = 6)
- squares 9, sliding families 0; proved S/g in (1.939517, 1.941458); smallest tau in the family 6.2069
- why it failed: squares at the bends, with corners on both walls of the band
- polygon: `254,-433;2596,1046;4992,-350;5396,347;2597,1954;-247,432`

## F21_spiral_band

- idea: spiral band
- members evaluated: 18
- best member: turns=0.75 taper=1 pointed=true (n = 14)
- squares 11, sliding families 0; proved S/g in (3.723894, 3.727622); smallest tau in the family 8.3051
- why it failed: squares across the band at each turn
- polygon: `1705,1286;564,2209;-1001,2198;-2285,1155;-2638,-556;-1803,-2188;-2,-2471;-1110,-1458;-1645,-426;-1430,637;-665,1257;229,1260;854,762;1502,2`

## F22_open_ring

- idea: ring that almost closes
- members evaluated: 24
- best member: span=270 taper=0.5 radius=1500 (n = 28)
- squares 5, sliding families 0; proved S/g in (5.39678, 5.402183); smallest tau in the family 7.6271
- why it failed: squares across the band and across the opening
- polygon: `1750,45;1652,629;1342,1184;843,1600;223,1817;-437,1790;-1058,1533;-1548,1067;-1846,460;-1909,-235;-1723,-901;-1303,-1466;-699,-1848;-91,-1991;88,-1006;-364,-957;-685,-781;-936,-493;-1066,-128;-1067,266;-921,638;-641,935;-279,1123;143,1167;554,1060;907,801;1153,438;1258,-44`

## F23_keyhole_spike

- idea: round chamber with a long thin spike
- members evaluated: 9
- best member: length=2 base=700 (n = 13)
- squares 3, sliding families 0; proved S/g in (4.211067, 4.215283); smallest tau in the family 2.0648
- why it failed: the chamber keeps the square of its inscribed circle
- polygon: `995,103;1013,63;2699,1185;733,705;749,669;213,974;-399,916;-862,506;-995,-102;-748,-669;-210,-973;399,-919;867,-502`

## F24_rosette_of_pockets

- idea: rosette of pockets around a disc
- members evaluated: 24
- best member: pockets=2 mouth=15 room=200 (n = 28)
- squares 23, sliding families 6; proved S/g in (1.758246, 1.760006); smallest tau in the family 2.0723
- greedy descent from the best member (float): S/g = 1.51427; end point is not a simple polygon in exact arithmetic (corners touch), discarded
- why it failed: pockets do not count; the disc keeps squares of side about sqrt2 rho
- polygon: `999,50;922,290;937,294;964,205;1116,256;1054,445;902,397;932,308;917,304;841,542;455,891;-49,999;-542,839;-889,457;-999,-50;-922,-290;-937,-293;-964,-206;-1116,-254;-1054,-446;-904,-395;-932,-309;-916,-304;-840,-543;-455,-890;49,-1000;544,-841;889,-455`

## F25_comb_tapered_teeth

- idea: comb with tapered teeth shorter than rho
- members evaluated: 18
- best member: teeth=2 height=0.3 width=0.8 (n = 10)
- squares 5, sliding families 0; proved S/g in (2.052336, 2.054411); smallest tau in the family 2.9025
- why it failed: the body keeps its squares
- polygon: `5,-5;3997,3;3999,1999;3795,2003;3017,2297;2202,1997;1804,2002;1018,2294;203,2001;4,2001`

## F26_star_thin_points

- idea: star with thin points shorter than rho
- members evaluated: 24
- best member: points=5 length=0.2 width=0.6 (n = 15)
- squares 5, sliding families 0; proved S/g in (1.545178, 1.54674); smallest tau in the family 2.2553
- greedy descent from the best member (float): S/g = 1.46923; proved enclosure of the end point (1.469214, 1.470699)
- why it failed: the central disc keeps its squares
- polygon: `931,-366;1197,-3;925,373;637,774;367,1138;-64,993;-531,847;-970,709;-971,253;-967,-250;-968,-701;-539,-840;-59,-1001;376,-1142;635,-768`

## F27_disc_exterior_slits

- idea: disc with deep exterior slits
- members evaluated: 32
- best member: slits=1 depth=0.3 halfwidth=0.05 (n = 15)
- squares 5, sliding families 0; proved S/g in (1.778818, 1.780599); smallest tau in the family 2.3689
- why it failed: slits lower g; the disc keeps squares, some using the slit walls
- polygon: `997,70;949,276;665,228;916,370;826,557;436,901;-67,995;-562,832;-900,437;-1000,-68;-832,-562;-440,-901;68,-997;561,-831;899,-439`

## F28_disc_exterior_wedges

- idea: disc with exterior wedges
- members evaluated: 24
- best member: wedges=1 depth=0.4 halfwidth=0.35 (n = 15)
- squares 1, sliding families 1; proved S/g in (1.818228, 1.820048); smallest tau in the family 2.5531
- why it failed: same
- polygon: `1000,68;985,95;565,196;836,531;829,560;436,900;-68,998;-560,829;-900,436;-999,-70;-827,-561;-437,-896;70,-1000;562,-827;898,-437`

## F29_sawtooth_disc

- idea: sawtooth disc (many short acute teeth)
- members evaluated: 18
- best member: teeth=15 depth=0.05 skew=0.8 (n = 30)
- squares 15, sliding families 0; proved S/g in (1.439569, 1.441025); smallest tau in the family 2.0499
- greedy descent from the best member (float): S/g = 1.43375; proved enclosure of the end point (1.433731, 1.435181)
- why it failed: g stays near rho; squares of side near sqrt2 rho persist
- polygon: `1000,3;889,337;915,404;675,665;672,743;347,887;307,954;-45,946;-106,992;-423,851;-497,866;-736,601;-810,589;-917,254;-979,211;-941,-143;-976,-207;-801,-513;-809,-586;-520,-791;-503,-864;-153,-939;-103,-996;240,-922;307,-951;591,-741;669,-741;841,-437;915,-405;946,-58`

## F30_lens_and_teardrop

- idea: lens (two cusps) and teardrop
- members evaluated: 16
- best member: lens thickness=0.9 arcpoints=6 (n = 12)
- squares 1, sliding families 0; proved S/g in (1.502147, 1.503665); smallest tau in the family 2.0461
- greedy descent from the best member (float): S/g = 1.41422; proved enclosure of the end point (1.414209, 1.415638)
- why it failed: one square, across the widest part; g = rho or set by the cusp
- polygon: `-999,0;-832,-456;-472,-783;-2,-898;472,-781;835,-456;1000,-1;780,377;426,631;0,721;-428,632;-781,376`

## F31_crescent

- idea: crescent
- members evaluated: 8
- best member: offset=900 inner_radius=950 (n = 18)
- squares 1, sliding families 0; proved S/g in (2.623829, 2.626456); smallest tau in the family 3.0482
- why it failed: one square across the thick part
- polygon: `502,862;64,999;-392,920;-766,644;-972,231;-971,-231;-764,-642;-396,-920;64,-997;505,-864;301,-735;133,-562;19,-353;-41,-120;-42,121;16,354;136,564;302,735`

## F32_random_convex

- idea: random convex polygons (control)
- members evaluated: 12
- best member: seed=5 n=5 (n = 5)
- squares 1, sliding families 0; proved S/g in (1.759828, 1.76159); smallest tau in the family 2.4469
- why it failed: one square, of side at least sqrt2 rho
- polygon: `1351,637;-825,882;-1752,29;-418,-971;1390,-609`

## F33_orthogonal_shapes

- idea: orthogonal L, T, U, plus shapes
- members evaluated: 12
- best member: T arm=0.7 (n = 8)
- squares 3, sliding families 0; proved S/g in (1.647526, 1.649175); smallest tau in the family 2.4428
- greedy descent from the best member (float): S/g = 1.61071; proved enclosure of the end point (1.610697, 1.612325)
- why it failed: squares in the junction
- polygon: `13,880;11,2984;3012,3021;2984,904;2530,914;2547,-9;427,23;451,915`

## F34_dumbbell

- idea: dumbbell, corridor shorter or longer than rho
- members evaluated: 18
- best member: corridor_width=400 corridor_length=100 second_room=0.3 (n = 12)
- squares 9, sliding families 0; proved S/g in (2.667692, 2.670362); smallest tau in the family 2.5320
- why it failed: room squares, and squares across the corridor
- polygon: `5,-1010;2011,-990;1997,-189;2104,-204;2100,-291;2703,-298;2697,294;2093,305;2111,211;2003,195;2000,1009;-1,1002`

## F35_shrinking_chain_of_rooms

- idea: chain of rooms shrinking geometrically
- members evaluated: 12
- best member: rooms=3 ratio=0.25 doorway=150 (n = 20)
- squares 9, sliding families 0; proved S/g in (3.190663, 3.193857); smallest tau in the family 2.8042
- why it failed: the largest room keeps its squares
- polygon: `2,-1003;1989,-987;2002,-87;2080,-63;2080,-256;2578,-258;2574,-81;2641,-88;2640,-75;2761,-76;2770,49;2653,67;2652,84;2562,73;2566,249;2089,243;2084,73;1991,74;2002,986;-5,1005`

## F36_H_perturbed

- idea: H(m) and P(m) with random perturbations
- members evaluated: 60
- best member: seed=3 amplitude=2 (n = 16)
- squares 5, sliding families 0; proved S/g in (4.69923, 4.703933); smallest tau in the family 3.1525
- why it failed: the hub squares persist under perturbation
- polygon: `-1605,13;15,15;-128,-22;-1160,-2;-1194,-1183;40,-1186;13,-95;41,-13;57,-1396;1249,-1601;1238,14;69,10;-12,102;26,1206;-1403,1190;-1595,597`

## F37_H_rooms_with_pockets

- idea: H(m) with pockets smaller than rho on its rooms
- members evaluated: 18
- best member: room=100 mouth=15 which=1 (n = 24)
- squares 13, sliding families 5; proved S/g in (79.698556, 79.778334); smallest tau in the family 3.1551
- why it failed: pockets add squares, none removed; g a slit
- polygon: `-1604,14;15,15;-128,-21;-1161,-2;-1178,-586;-1191,-585;-1191,-542;-1291,-541;-1294,-641;-1194,-642;-1193,-600;-1178,-600;-1195,-1184;38,-1187;12,-95;40,-12;55,-1396;1248,-1602;1238,14;71,10;-10,101;25,1206;-1403,1189;-1595,597`

## F38_pinwheel_alternating

- idea: pinwheel hub with rooms of alternating size
- members evaluated: 12
- best member: k=5 q=0.5 h=80 (n = 20)
- squares 131, sliding families 0; proved S/g in (32.487111, 32.519631); smallest tau in the family 4.8694
- why it failed: hub squares across slits
- polygon: `81,25;942,338;663,876;48,997;-3,76;-17,504;-319,452;-469,184;-72,24;-960,279;-1051,-327;-625,-779;-51,-69;-286,-416;-12,-552;270,-417;44,-65;609,-792;1039,-360;966,255`

## F39_pinwheel_wide_wedges

- idea: pinwheel hubs with wide exterior wedges
- members evaluated: 360
- best member: k=4 h=400 d=0.5 cap=1.2 (n = 16)
- squares 1, sliding families 0; proved S/g in (1.432417, 1.433865); smallest tau in the family 3.5253
- greedy descent from the best member (float): S/g = 1.41421; proved enclosure of the end point (1.414199, 1.415629)
- why it failed: becomes a star; ends at one square with S = sqrt2 g
- polygon: `381,123;691,711;562,1059;202,980;-117,387;-715,701;-1065,560;-984,202;-384,-119;-697,-717;-561,-1063;-202,-980;114,-386;720,-692;1060,-566;981,-193`

## F40_41gon_affine

- idea: the 41-gon stretched in four directions
- members evaluated: 32
- best member: stretch=0.9 direction=1.2 (n = 41)
- squares 21, sliding families 0; proved S/g in (2.915466, 2.918384); smallest tau in the family 3.2130
- why it failed: stretching unbalances the hub; room-sized squares return
- polygon: `8448,-1629;17416,-4382;29694,462;20884,11179;10214,14509;3899,10347;3710,13404;7997,15190;2823,30198;-6345,25617;-15691,24643;-13201,14865;-11131,11259;-9621,8558;-8769,6974;-12946,7601;-24148,11085;-28030,12234;-29800,12393;-30947,12713;-34234,10027;-43293,2502;-42047,-30211;-28699,-41698;-27246,-42690;-23517,-29088;-20740,-31618;-22248,-29428;-21492,-26132;-19453,-23240;-12366,-17765;-4196,-5007;-2659,-10605;7964,-26130;11726,-16295;11353,-16606;10863,-16982;14239,-13168;11777,-8832;13968,-10685;13339,-9781`

## F40_41gon_perturbed

- idea: the 41-gon with random perturbations
- members evaluated: 240
- best member: seed=53 amplitude=20 (n = 41)
- squares 9, sliding families 0; proved S/g in (1.004083, 1.014225); smallest tau in the family 2.2438
- why it failed: the largest square stays the hub square; its side is a counting pair
- polygon: `8503,-1460;17493,-4153;30127,1621;21620,13043;10903,16299;4359,11500;4253,14826;8697,16957;4007,33227;-5486,27835;-15009,26443;-12829,15814;-10863,11947;-9457,9021;-8628,7313;-12834,7841;-24070,11238;-27968,12361;-29764,12478;-30937,12770;-34362,9727;-43815,1135;-43789,-34718;-30687,-46816;-29242,-47833;-24969,-32771;-22230,-35444;-23682,-33115;-22789,-29474;-20599,-26218;-13194,-19924;-4443,-5641;-3096,-11747;7104,-28367;11296,-17440;10882,-17782;10402,-18226;13963,-13918;11612,-9240;13772,-11185;13183,-10220`

## F40_41gon_radial

- idea: the 41-gon with rooms pulled towards or pushed from the hub
- members evaluated: 50
- best member: q=0.95 r0=20000 (n = 41)
- squares 7, sliding families 0; proved S/g in (1.070672, 1.071744); smallest tau in the family 2.3128
- why it failed: same, until the rooms are small, then larger squares appear
- polygon: `8829,-1633;17554,-4170;29527,1647;21415,12952;10987,16391;4507,11811;4367,15111;8767,17091;3913,32583;-5411,27550;-14750,26047;-12898,15867;-11062,12087;-9717,9203;-8954,7481;-13093,7943;-23797,11149;-27443,12181;-29116,12261;-30186,12544;-33412,9523;-42148,1189;-41538,-32764;-29084,-44206;-27719,-45179;-24002,-31416;-21365,-33951;-22788,-31748;-22024,-28375;-20023,-25383;-13032,-19629;-4609,-5967;-3140,-11943;6933,-27623;11200,-17273;10810,-17620;10299,-18040;13889,-13828;11718,-9347;13779,-11201;13213,-10271`

## F41_hub_radial

- idea: H(m) and P(m) with rooms pulled towards the hub
- members evaluated: 64
- best member: H q=0.3 r0=400 (n = 16)
- squares 33, sliding families 0; proved S/g in (69.128503, 69.197701); smallest tau in the family 4.3773
- why it failed: room-sized squares return
- polygon: `-580,6;-87,117;-271,-40;-525,-1;-414,-429;34,-554;-19,-257;133,-113;40,-582;423,-517;587,6;227,53;-70,252;28,557;-458,405;-553,214`

## F42_random_hubs

- idea: 600 random hubs (random angles, radii, slit widths)
- members evaluated: 548
- best member: seed=144 k=3 (n = 12)
- squares 5, sliding families 0; proved S/g in (2.237544, 2.239783); smallest tau in the family 2.2517
- greedy descent from the best member (float): S/g = 1.85715; proved enclosure of the end point (1.857131, 1.859008)
- why it failed: hub squares across slits; never all local
- polygon: `377,130;841,741;149,1328;-650,909;-334,218;-666,134;-730,-350;-314,-604;-41,-397;159,-564;550,-434;586,-18`

## F43_random_blobs_pockets_slits

- idea: 400 random blobs with random pockets and slits
- members evaluated: 400
- best member: seed=126 n=8 features=0 (n = 8)
- squares 1, sliding families 0; proved S/g in (1.420665, 1.422101); smallest tau in the family 2.0768
- greedy descent from the best member (float): S/g = 1.41434; proved enclosure of the end point (1.414328, 1.415758)
- why it failed: blob keeps a square of side about sqrt2 rho
- polygon: `1195,49;675,838;197,1045;-706,583;-1109,244;-528,-784;116,-1062;998,-686`

## F44_hub_with_tapered_arms

- idea: hubs some of whose rooms are long tapered arms
- members evaluated: 108
- best member: k=3 h=60 arms=3 length=4 shoulder=300 (n = 12)
- squares 15, sliding families 0; proved S/g in (5.31308, 5.318399); smallest tau in the family 3.8442
- why it failed: arm ends make g small; hub squares stay
- polygon: `58,20;255,157;246,1176;-159,253;-42,41;-261,139;-1139,-381;-140,-266;-15,-58;4,-296;900,-796;296,18`

## F45_sawtooth_dense

- idea: sawtooth discs, dense scan
- members evaluated: 1400
- best member: teeth=6 depth=0.02 skew=0 (n = 12)
- squares 3, sliding families 0; proved S/g in (1.416292, 1.417724); smallest tau in the family 2.0068
- why it failed: ends at S = sqrt2 g
- polygon: `998,1;848,491;500,865;0,980;-499,868;-848,489;-1001,2;-850,-489;-500,-866;0,-978;499,-865;849,-489`

## F46_star_dense

- idea: stars, dense scan
- members evaluated: 495
- best member: points=4 length=0.05 width=0.7 (n = 12)
- squares 1, sliding families 0; proved S/g in (1.417878, 1.419312); smallest tau in the family 2.0103
- why it failed: ends at S = sqrt2 g
- polygon: `850,-522;1047,-1;853,522;524,855;-2,1050;-521,855;-851,523;-1050,-2;-850,-525;-524,-850;3,-1049;525,-853`

## F47_chamber_one_pocket_hub_dense

- idea: chamber with one small pocket hub, dense scan
- members evaluated: 116
- best member: w=5 b=25 sides=9 at=0.5 (n = 33)
- squares 145, sliding families 33; proved S/g in (1.528579, 1.530109); smallest tau in the family 2.0847
- greedy descent from the best member (float): S/g = 1.47715; end point is not a simple polygon in exact arithmetic (corners touch), discarded
- why it failed: the chamber keeps its squares
- polygon: `986,170;817,464;832,473;840,459;831,455;844,433;865,446;853,467;844,462;837,475;850,483;855,474;876,486;864,508;843,496;847,487;834,480;827,493;836,498;823,519;801,507;814,485;823,490;830,477;815,468;646,763;4,1000;-639,769;-984,178;-868,-496;-346,-938;338,-941;864,-504`

## F48_lens_dense

- idea: lenses, dense scan
- members evaluated: 288
- best member: thickness=0.96 arcpoints=12 asymmetry=1 (n = 24)
- squares 1, sliding families 0; proved S/g in (1.441442, 1.442899); smallest tau in the family 2.0385
- why it failed: ends near S = sqrt2 g at the thick end of the scan
- polygon: `-999,0;-956,-250;-853,-484;-695,-680;-488,-831;-251,-926;0,-961;253,-926;488,-831;693,-680;851,-481;956,-250;1000,0;959,251;855,485;693,683;489,834;254,930;1,961;-251,929;-488,833;-694,682;-852,482;-956,250`

## F49_orthogonal_dense

- idea: orthogonal shapes, dense scan
- members evaluated: 369
- best member: T arm=0.55 length=0.75 (n = 8)
- squares 1, sliding families 0; proved S/g in (1.611564, 1.613193); smallest tau in the family 2.4403
- why it failed: squares in the junction
- polygon: `11,584;9,2237;3010,2267;2987,604;2309,611;2323,-7;657,18;676,612`

## F50_H_one_room_dense

- idea: H(m), one room scaled, dense in k and m
- members evaluated: 585
- best member: m=2000 room=0 k=1.0 (n = 16)
- squares 7, sliding families 0; proved S/g in (2.910673, 2.913586); smallest tau in the family 2.3646
- why it failed: minimum at k = 1 (the balanced hub) for every m
- polygon: `-16004,15;15,15;-128,-21;-11961,-2;-11994,-11984;39,-11987;12,-95;41,-12;55,-13996;12049,-16003;12038,14;71,11;-10,101;25,12006;-14003,11990;-15995,5997`

## F51_descent_from_41gon

- idea: greedy descent of S/g from the 41-gon
- members evaluated: 1
- best member: descent (n = 41)
- squares 7, sliding families 0; proved S/g in (1.0, 1.001001); smallest tau in the family 2.2445
- why it failed: ends at S = g exactly: two neighbouring corners of the largest square are polygon corners and are the closest counting pair
- polygon: `8520,-1441;17459,-4193;30139,1602;21612,13029;10958,16301;4355,11492;4206,14777;8674,16950;4012,33252;-5419,27858;-14962,26447;-12853,15853;-10853,11937;-9463,9051;-8578,7327;-12850,7854;-24104,11256;-28006,12388;-29796,12453;-30989,12790;-34348,9764;-43770,1122;-43787,-34682;-30718,-46792;-29249,-47797;-24963,-32803;-22278,-35428;-23704,-33123;-22752,-29458;-20621,-26211;-13215,-19965;-4413,-5606;-3134,-11741;7122,-28338;11304,-17428;10864,-17782;10409,-18194;14003,-13943;11583,-9233;13766,-11204;13156,-10186`

