# mprimex: certified recount of mprime cases (run2)

Prediction tested: Q + T odd (Q cyclic squares outside the loop, T special trapezoids on the loop).
Float status is that of `results/mprime/run2.txt`; the exact columns are certified by interval arithmetic
(see the header of `src/bin/mprimex.rs`). This file is rewritten after every finished case.

## Tally (float status of mprime -> certified verdict)

| float status | certified verdict | cases |
|---|---|---|
| AMBIGUOUS | CORRECTED | 29 |
| GRIDS_DIFFER | CORRECTED | 20 |
| OK | CONFIRMED | 63 |
| VIOLATION | MISCOUNT | 89 |

Verdicts: MISCOUNT = float said VIOLATION, certified count has odd parity; CONFIRMED = float OK and the certified Q, T agree;
CORRECTED = certified parity odd but Q or T differ from float; GENUINE_VIOLATION = certified parity even with nothing undecided;
UNDECIDED = some box or inequality could not be decided; TIMEOUT; MISMATCH = the case could not be reproduced.

## Cases

| # | polygon | dir | loop | n | float | exact | parity | undecided | min a/b-1 | min margin | boxes | time | verdict |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 139 | dumbbell (neck-idea) | fwd | const 0.45 arc | 12 | Q=5 T=2 OK | Q=5 of 11 cyclic, T=2 (2 zeros of the system) | odd | 0 | 2.09e0 | 1.18e-1 | 2042 | 0.1s | CONFIRMED |
| 141 | dumbbell (neck-idea) | fwd | const 0.4 edge | 12 | Q=5 T=4 OK | Q=5 of 11 cyclic, T=4 (7 zeros of the system) | odd | 0 | 1.01e0 | 5.46e-3 | 2350 | 0.1s | CONFIRMED |
| 172 | flared L (neck-idea) | fwd | const 0.33 arc | 6 | Q=2 T=1 OK | Q=2 of 3 cyclic, T=1 (2 zeros of the system) | odd | 0 | 1.52e-2 | 3.07e-2 | 809 | 0.1s | CONFIRMED |
| 174 | flared L (neck-idea) | fwd | const 0.25 warp | 6 | Q=2 T=1 OK | Q=2 of 3 cyclic, T=1 (2 zeros of the system) | odd | 0 | 1.52e-2 | 3.07e-2 | 1648 | 0.1s | CONFIRMED |
| 206 | chain of 3 rooms, corridors 0.3, 0.6 | fwd | const 0.33 arc | 20 | Q=3 T=2 OK | Q=3 of 15 cyclic, T=2 (2 zeros of the system) | odd | 0 | 6.61e-1 | 9.33e-2 | 2119 | 0.3s | CONFIRMED |
| 208 | chain of 3 rooms, corridors 0.3, 0.6 | fwd | const 0.25 warp | 20 | Q=8 T=1 OK | Q=8 of 15 cyclic, T=1 (1 zeros of the system) | odd | 0 | 6.93e-1 | 3.12e-2 | 2037 | 0.5s | CONFIRMED |
| 212 | chain of 3 rooms, corridors 0.3, 0.6 | fwd | trig arc | 20 | Q=5 T=4 AMBIGUOUS | Q=5 of 15 cyclic, T=4 (4 zeros of the system) | odd | 0 | 1.91e-2 | 9.27e-3 | 2977 | 0.2s | CORRECTED |
| 238 | comb, 3 flared teeth | fwd | const 0.07 arc | 16 | Q=47 T=2 OK | Q=47 of 51 cyclic, T=2 (2 zeros of the system) | odd | 0 | 7.72e-2 | 8.94e-2 | 4708 | 0.2s | CONFIRMED |
| 240 | comb, 3 flared teeth | fwd | const 0.33 arc | 16 | Q=29 T=2 OK | Q=29 of 51 cyclic, T=2 (3 zeros of the system) | odd | 0 | 1.89e-2 | 3.81e-2 | 2727 | 0.3s | CONFIRMED |
| 243 | comb, 3 flared teeth | fwd | const 0.4 edge | 16 | Q=23 T=4 AMBIGUOUS | Q=23 of 51 cyclic, T=4 (5 zeros of the system) | odd | 0 | 1.57e-1 | 1.27e-2 | 3062 | 0.2s | CORRECTED |
| 247 | comb, 3 flared teeth | fwd | trig arc | 16 | Q=33 T=1 VIOLATION | Q=33 of 51 cyclic, T=2 (2 zeros of the system) | odd | 0 | 4.10e-3 | 8.22e-3 | 3625 | 0.9s | MISCOUNT |
| 248 | comb, 3 flared teeth | fwd | trig warp | 16 | Q=31 T=1 VIOLATION | Q=31 of 51 cyclic, T=2 (2 zeros of the system) | odd | 0 | 3.30e-3 | 6.60e-3 | 5191 | 1.0s | MISCOUNT |
| 252 | comb, 3 flared teeth | fwd | trig edge | 16 | Q=34 T=2 VIOLATION | Q=34 of 51 cyclic, T=3 (3 zeros of the system) | odd | 0 | 1.20e-4 | 2.40e-4 | 3909 | 0.8s | MISCOUNT |
| 253 | comb, 3 flared teeth | fwd | exit 0.15 arc | 16 | Q=46 T=3 OK | Q=46 of 51 cyclic, T=3 (3 zeros of the system) | odd | 0 | 7.11e-2 | 3.63e-2 | 324934 | 23.9s | CONFIRMED |
| 254 | comb, 3 flared teeth | fwd | exit 0.3 arc | 16 | Q=35 T=3 VIOLATION | Q=35 of 51 cyclic, T=4 (4 zeros of the system) | odd | 0 | 1.18e-2 | 1.08e-2 | 902862 | 25.5s | MISCOUNT |
| 266 | comb, 3 flared teeth | rev | trig warp | 16 | Q=35 T=4 GRIDS_DIFFER | Q=35 of 51 cyclic, T=4 (5 zeros of the system) | odd | 0 | 8.01e-2 | 4.31e-2 | 4058 | 1.4s | CORRECTED |
| 269 | comb, 3 flared teeth | rev | trig edge | 16 | Q=32 T=3 GRIDS_DIFFER | Q=32 of 51 cyclic, T=3 (3 zeros of the system) | odd | 0 | 1.05e-2 | 2.11e-2 | 3379 | 1.0s | CORRECTED |
| 270 | comb, 3 flared teeth | rev | exit 0.15 arc | 16 | Q=46 T=3 GRIDS_DIFFER | Q=46 of 51 cyclic, T=3 (3 zeros of the system) | odd | 0 | 7.11e-2 | 4.87e-2 | 357926 | 19.5s | CORRECTED |
| 271 | comb, 3 flared teeth | rev | exit 0.3 arc | 16 | Q=35 T=4 OK | Q=35 of 51 cyclic, T=4 (4 zeros of the system) | odd | 0 | 1.18e-2 | 2.66e-3 | 1043492 | 30.2s | CONFIRMED |
| 275 | pentagon (1,2),(3,5),(8,0),(7,7),(0,8) | fwd | const 0.45 arc | 5 | Q=0 T=1 OK | Q=0 of 1 cyclic, T=1 (1 zeros of the system) | odd | 0 | 1.24e-2 | 2.49e-2 | 1272 | 0.1s | CONFIRMED |
| 292 | pentagon (1,2),(3,5),(8,0),(7,7),(0,8) | rev | const 0.45 arc | 5 | Q=0 T=1 OK | Q=0 of 1 cyclic, T=1 (1 zeros of the system) | odd | 0 | 1.24e-2 | 2.49e-2 | 1036 | 0.1s | CONFIRMED |
| 377 | Pochuev 10-gon | fwd | const 0.45 arc | 10 | Q=0 T=1 OK | Q=0 of 1 cyclic, T=1 (1 zeros of the system) | odd | 0 | 2.77e-2 | 5.61e-2 | 1469 | 0.2s | CONFIRMED |
| 394 | Pochuev 10-gon | rev | const 0.45 arc | 10 | Q=0 T=1 OK | Q=0 of 1 cyclic, T=1 (1 zeros of the system) | odd | 0 | 2.77e-2 | 5.61e-2 | 1569 | 0.1s | CONFIRMED |
| 444 | three rooms P(20), 13-gon | fwd | const 0.33 arc | 13 | Q=1 T=4 OK | Q=1 of 1 cyclic, T=4 (4 zeros of the system) | odd | 0 | 2.51e-1 | 6.68e-2 | 3355 | 0.1s | CONFIRMED |
| 446 | three rooms P(20), 13-gon | fwd | const 0.25 warp | 13 | Q=1 T=2 OK | Q=1 of 1 cyclic, T=2 (3 zeros of the system) | odd | 0 | 1.89e-1 | 1.54e-1 | 3026 | 0.3s | CONFIRMED |
| 478 | three rooms P(40) | fwd | const 0.33 arc | 13 | Q=1 T=6 OK | Q=1 of 1 cyclic, T=6 (6 zeros of the system) | odd | 0 | 1.46e-1 | 1.66e-2 | 3850 | 0.1s | CONFIRMED |
| 482 | three rooms P(40) | fwd | trig arc | 13 | Q=1 T=2 OK | Q=1 of 1 cyclic, T=2 (2 zeros of the system) | odd | 0 | 5.72e-2 | 9.18e-2 | 3289 | 0.5s | CONFIRMED |
| 512 | three rooms P(80) | fwd | const 0.33 arc | 13 | Q=1 T=6 OK | Q=1 of 1 cyclic, T=6 (6 zeros of the system) | odd | 0 | 7.94e-2 | 1.59e-2 | 4229 | 0.4s | CONFIRMED |
| 514 | three rooms P(80) | fwd | const 0.25 warp | 13 | Q=1 T=4 OK | Q=1 of 1 cyclic, T=4 (5 zeros of the system) | odd | 0 | 6.07e-2 | 6.66e-3 | 2914 | 0.3s | CONFIRMED |
| 546 | three rooms, neck 5.8 | fwd | const 0.33 arc | 20 | Q=1 T=6 OK | Q=1 of 1 cyclic, T=6 (6 zeros of the system) | odd | 0 | 2.34e-1 | 1.80e-2 | 5401 | 1.0s | CONFIRMED |
| 548 | three rooms, neck 5.8 | fwd | const 0.25 warp | 20 | Q=1 T=2 OK | Q=1 of 1 cyclic, T=2 (2 zeros of the system) | odd | 0 | 1.93e0 | 3.47e-3 | 6434 | 1.7s | CONFIRMED |
| 558 | three rooms, neck 5.8 | fwd | trig edge | 20 | Q=1 T=6 AMBIGUOUS | Q=1 of 1 cyclic, T=6 (7 zeros of the system) | odd | 0 | 1.76e-2 | 1.20e-3 | 8553 | 0.5s | CORRECTED |
| 566 | three rooms, neck 5.8 | rev | const 0.4 edge | 20 | Q=1 T=2 AMBIGUOUS | Q=1 of 1 cyclic, T=2 (2 zeros of the system) | odd | 0 | 4.96e-2 | 5.23e-2 | 8762 | 0.4s | CORRECTED |
| 574 | three rooms, neck 5.8 | rev | trig edge | 20 | Q=1 T=8 AMBIGUOUS | Q=1 of 1 cyclic, T=8 (14 zeros of the system) | odd | 0 | 3.84e-2 | 3.43e-3 | 24047 | 2.0s | CORRECTED |
| 580 | three rooms, free delta 0.25 | fwd | const 0.33 arc | 26 | Q=5 T=6 OK | Q=5 of 5 cyclic, T=6 (6 zeros of the system) | odd | 0 | 2.50e-1 | 1.80e-2 | 6464 | 0.7s | CONFIRMED |
| 584 | three rooms, free delta 0.25 | fwd | trig arc | 26 | Q=5 T=2 OK | Q=5 of 5 cyclic, T=2 (3 zeros of the system) | odd | 0 | 6.53e-2 | 7.04e-2 | 6644 | 2.0s | CONFIRMED |
| 614 | hub 16-gon, m = 1 | fwd | const 0.33 arc | 16 | Q=3 T=4 OK | Q=3 of 7 cyclic, T=4 (5 zeros of the system) | odd | 0 | 2.24e-1 | 6.15e-2 | 7947 | 0.2s | CONFIRMED |
| 616 | hub 16-gon, m = 1 | fwd | const 0.25 warp | 16 | Q=4 T=4 VIOLATION | Q=4 of 7 cyclic, T=5 (5 zeros of the system) | odd | 0 | 1.39e-3 | 2.79e-3 | 7310 | 0.5s | MISCOUNT |
| 617 | hub 16-gon, m = 1 | fwd | const 0.4 edge | 16 | Q=3 T=2 OK | Q=3 of 7 cyclic, T=2 (5 zeros of the system) | odd | 0 | 2.60e-2 | 2.72e-2 | 8036 | 1.6s | CONFIRMED |
| 620 | hub 16-gon, m = 1 | fwd | trig arc | 16 | Q=4 T=2 VIOLATION | Q=4 of 7 cyclic, T=3 (3 zeros of the system) | odd | 0 | 6.53e-3 | 9.59e-3 | 5891 | 0.9s | MISCOUNT |
| 621 | hub 16-gon, m = 1 | fwd | trig arc | 16 | Q=4 T=4 VIOLATION | Q=4 of 7 cyclic, T=5 (6 zeros of the system) | odd | 0 | 6.53e-3 | 1.31e-2 | 8726 | 1.7s | MISCOUNT |
| 624 | hub 16-gon, m = 1 | fwd | trig warp | 16 | Q=4 T=4 VIOLATION | Q=4 of 7 cyclic, T=5 (5 zeros of the system) | odd | 0 | 6.53e-3 | 1.31e-2 | 8983 | 0.4s | MISCOUNT |
| 637 | hub 16-gon, m = 1 | rev | trig arc | 16 | Q=4 T=0 VIOLATION | Q=4 of 7 cyclic, T=1 (2 zeros of the system) | odd | 0 | 6.53e-3 | 1.31e-2 | 6190 | 0.5s | MISCOUNT |
| 638 | hub 16-gon, m = 1 | rev | trig arc | 16 | Q=4 T=0 VIOLATION | Q=4 of 7 cyclic, T=1 (1 zeros of the system) | odd | 0 | 4.53e-3 | 9.08e-3 | 4705 | 0.5s | MISCOUNT |
| 639 | hub 16-gon, m = 1 | rev | trig warp | 16 | Q=4 T=2 VIOLATION | Q=4 of 7 cyclic, T=3 (5 zeros of the system) | odd | 0 | 6.53e-3 | 1.31e-2 | 13454 | 1.8s | MISCOUNT |
| 640 | hub 16-gon, m = 1 | rev | trig warp | 16 | Q=3 T=4 GRIDS_DIFFER | Q=3 of 7 cyclic, T=6 (6 zeros of the system) | odd | 0 | 1.63e-3 | 3.26e-3 | 19044 | 9.6s | CORRECTED |
| 648 | hub 16-gon, m = 10 | fwd | const 0.33 arc | 16 | Q=3 T=4 OK | Q=3 of 7 cyclic, T=4 (5 zeros of the system) | odd | 0 | 2.15e-2 | 4.35e-2 | 19716 | 1.3s | CONFIRMED |
| 650 | hub 16-gon, m = 10 | fwd | const 0.25 warp | 16 | Q=3 T=2 OK | Q=3 of 7 cyclic, T=2 (3 zeros of the system) | odd | 0 | 1.86e-3 | 3.73e-3 | 3763 | 0.5s | CONFIRMED |
| 651 | hub 16-gon, m = 10 | fwd | const 0.4 edge | 16 | Q=3 T=2 AMBIGUOUS | Q=3 of 7 cyclic, T=2 (4 zeros of the system) | odd | 0 | 2.50e-3 | 2.90e-3 | 31718 | 2.3s | CORRECTED |
| 652 | hub 16-gon, m = 10 | fwd | trig arc | 16 | Q=4 T=4 VIOLATION | Q=4 of 7 cyclic, T=5 (7 zeros of the system) | odd | 0 | 6.33e-4 | 1.27e-3 | 9048 | 1.7s | MISCOUNT |
| 654 | hub 16-gon, m = 10 | fwd | trig arc | 16 | Q=4 T=6 VIOLATION | Q=4 of 7 cyclic, T=7 (8 zeros of the system) | odd | 0 | 4.08e-4 | 8.17e-4 | 35582 | 5.8s | MISCOUNT |
| 658 | hub 16-gon, m = 10 | fwd | trig warp | 16 | Q=4 T=2 VIOLATION | Q=4 of 7 cyclic, T=3 (3 zeros of the system) | odd | 0 | 1.72e-4 | 3.44e-4 | 20381 | 4.0s | MISCOUNT |
| 669 | hub 16-gon, m = 10 | rev | trig arc | 16 | Q=4 T=0 VIOLATION | Q=4 of 7 cyclic, T=1 (4 zeros of the system) | odd | 0 | 6.33e-4 | 1.27e-3 | 13405 | 1.6s | MISCOUNT |
| 672 | hub 16-gon, m = 10 | rev | trig arc | 16 | Q=4 T=4 VIOLATION | Q=4 of 7 cyclic, T=5 (7 zeros of the system) | odd | 0 | 3.32e-4 | 6.64e-4 | 17639 | 1.8s | MISCOUNT |
| 676 | hub 16-gon, m = 10 | rev | trig edge | 16 | Q=3 T=6 AMBIGUOUS | Q=3 of 7 cyclic, T=6 (10 zeros of the system) | odd | 0 | 1.15e-3 | 1.42e-3 | 20552 | 2.3s | CORRECTED |
| 677 | hub 16-gon, m = 10 | rev | trig edge | 16 | Q=3 T=6 AMBIGUOUS | Q=3 of 7 cyclic, T=6 (9 zeros of the system) | odd | 0 | 1.86e-3 | 9.36e-5 | 23515 | 2.4s | CORRECTED |
| 681 | widest_27gon | fwd | const 0.2 arc | 27 | Q=1 T=2 OK | Q=1 of 5 cyclic, T=2 (5 zeros of the system) | odd | 0 | 1.73e-4 | 3.47e-4 | 4988 | 0.1s | CONFIRMED |
| 683 | widest_27gon | fwd | const 0.45 arc | 27 | Q=1 T=2 OK | Q=1 of 5 cyclic, T=2 (2 zeros of the system) | odd | 0 | 1.29e0 | 5.33e-2 | 4736 | 0.4s | CONFIRMED |
| 689 | widest_27gon | fwd | trig arc | 27 | Q=2 T=4 VIOLATION | Q=2 of 5 cyclic, T=5 (6 zeros of the system) | odd | 0 | 2.67e-3 | 5.35e-3 | 9550 | 0.4s | MISCOUNT |
| 697 | widest_27gon | rev | const 0.07 arc | 27 | Q=3 T=1 GRIDS_DIFFER | Q=3 of 5 cyclic, T=2 (2 zeros of the system) | odd | 0 | 1.36e-3 | 2.72e-3 | 7924 | 0.9s | CORRECTED |
| 714 | widest_best_K2 | fwd | const 0.07 arc | 30 | Q=4 T=0 VIOLATION | Q=4 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 8.80e-5 | 1.76e-4 | 8099 | 0.6s | MISCOUNT |
| 716 | widest_best_K2 | fwd | const 0.33 arc | 30 | Q=1 T=2 OK | Q=1 of 5 cyclic, T=2 (5 zeros of the system) | odd | 0 | 1.92e-2 | 3.88e-2 | 5423 | 0.2s | CONFIRMED |
| 717 | widest_best_K2 | fwd | const 0.45 arc | 30 | Q=1 T=2 OK | Q=1 of 5 cyclic, T=2 (7 zeros of the system) | odd | 0 | 1.17e1 | 7.81e-3 | 11947 | 1.3s | CONFIRMED |
| 723 | widest_best_K2 | fwd | trig arc | 30 | Q=2 T=2 VIOLATION | Q=2 of 5 cyclic, T=3 (11 zeros of the system) | odd | 0 | 1.61e-3 | 3.22e-3 | 13524 | 4.7s | MISCOUNT |
| 726 | widest_best_K2 | fwd | trig warp | 30 | Q=2 T=0 VIOLATION | Q=2 of 5 cyclic, T=1 (1 zeros of the system) | odd | 0 | 1.61e-3 | 3.22e-3 | 28706 | 4.5s | MISCOUNT |
| 727 | widest_best_K2 | fwd | trig edge | 30 | Q=2 T=0 VIOLATION | Q=2 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 9.12e-4 | 1.82e-3 | 9724 | 2.5s | MISCOUNT |
| 729 | widest_best_K2 | fwd | exit 0.15 arc | 30 | Q=4 T=0 VIOLATION | Q=4 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 8.80e-5 | 1.76e-4 | 705092 | 27.8s | MISCOUNT |
| 731 | widest_best_K2 | rev | const 0.07 arc | 30 | Q=4 T=0 VIOLATION | Q=4 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 8.80e-5 | 1.76e-4 | 8190 | 0.8s | MISCOUNT |
| 739 | widest_best_K2 | rev | trig arc | 30 | Q=2 T=2 VIOLATION | Q=2 of 5 cyclic, T=3 (3 zeros of the system) | odd | 0 | 9.12e-4 | 1.82e-3 | 9575 | 1.3s | MISCOUNT |
| 742 | widest_best_K2 | rev | trig warp | 30 | Q=2 T=2 VIOLATION | Q=2 of 5 cyclic, T=3 (4 zeros of the system) | odd | 0 | 8.80e-5 | 1.76e-4 | 12010 | 3.6s | MISCOUNT |
| 743 | widest_best_K2 | rev | trig warp | 30 | Q=2 T=2 VIOLATION | Q=2 of 5 cyclic, T=3 (5 zeros of the system) | odd | 0 | 1.61e-3 | 3.22e-3 | 15685 | 3.7s | MISCOUNT |
| 746 | widest_best_K2 | rev | exit 0.15 arc | 30 | Q=4 T=0 VIOLATION | Q=4 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 8.80e-5 | 1.76e-4 | 386331 | 21.9s | MISCOUNT |
| 749 | widest_best_K3 | fwd | const 0.2 arc | 30 | Q=3 T=2 OK | Q=3 of 7 cyclic, T=2 (3 zeros of the system) | odd | 0 | 6.35e-3 | 1.27e-2 | 4419 | 0.4s | CONFIRMED |
| 750 | widest_best_K3 | fwd | const 0.33 arc | 30 | Q=3 T=0 AMBIGUOUS | Q=3 of 7 cyclic, T=0 (3 zeros of the system) | odd | 0 | inf | inf | 4812 | 0.2s | CORRECTED |
| 751 | widest_best_K3 | fwd | const 0.45 arc | 30 | Q=3 T=2 OK | Q=3 of 7 cyclic, T=2 (3 zeros of the system) | odd | 0 | 8.54e-1 | 1.14e-1 | 5227 | 0.8s | CONFIRMED |
| 767 | widest_best_K3 | rev | const 0.33 arc | 30 | Q=3 T=0 AMBIGUOUS | Q=3 of 7 cyclic, T=0 (1 zeros of the system) | odd | 0 | inf | inf | 4682 | 0.3s | CORRECTED |
| 778 | widest_best_K3 | rev | trig edge | 30 | Q=3 T=4 AMBIGUOUS | Q=3 of 7 cyclic, T=4 (5 zeros of the system) | odd | 0 | 7.86e-2 | 4.67e-3 | 18675 | 1.8s | CORRECTED |
| 782 | area_force_P160orig_best | fwd | const 0.07 arc | 29 | Q=3 T=1 GRIDS_DIFFER | Q=3 of 5 cyclic, T=2 (2 zeros of the system) | odd | 0 | 1.01e-2 | 2.03e-2 | 7123 | 0.9s | CORRECTED |
| 784 | area_force_P160orig_best | fwd | const 0.33 arc | 29 | Q=1 T=6 OK | Q=1 of 5 cyclic, T=6 (9 zeros of the system) | odd | 0 | 1.13e-2 | 1.50e-3 | 5377 | 1.2s | CONFIRMED |
| 787 | area_force_P160orig_best | fwd | const 0.4 edge | 29 | Q=1 T=6 OK | Q=1 of 5 cyclic, T=6 (12 zeros of the system) | odd | 0 | 1.83e-2 | 6.43e-3 | 8973 | 0.6s | CONFIRMED |
| 793 | area_force_P160orig_best | fwd | trig warp | 29 | Q=2 T=7 GRIDS_DIFFER | Q=2 of 5 cyclic, T=7 (10 zeros of the system) | odd | 0 | 1.01e-2 | 2.03e-2 | 8576 | 3.0s | CORRECTED |
| 799 | area_force_P160orig_best | rev | const 0.07 arc | 29 | Q=3 T=1 GRIDS_DIFFER | Q=3 of 5 cyclic, T=2 (2 zeros of the system) | odd | 0 | 1.01e-2 | 2.03e-2 | 6831 | 0.9s | CORRECTED |
| 808 | area_force_P160orig_best | rev | trig arc | 29 | Q=2 T=4 VIOLATION | Q=2 of 5 cyclic, T=5 (9 zeros of the system) | odd | 0 | 1.01e-2 | 1.44e-2 | 10067 | 1.5s | MISCOUNT |
| 809 | area_force_P160orig_best | rev | trig warp | 29 | Q=1 T=3 GRIDS_DIFFER | Q=1 of 5 cyclic, T=4 (8 zeros of the system) | odd | 0 | 1.11e-2 | 2.23e-2 | 35076 | 9.5s | CORRECTED |
| 812 | area_force_P160orig_best | rev | trig edge | 29 | Q=1 T=6 AMBIGUOUS | Q=1 of 5 cyclic, T=6 (12 zeros of the system) | odd | 0 | 8.20e-3 | 1.35e-3 | 11580 | 0.3s | CORRECTED |
| 814 | area_force_P160orig_best | rev | exit 0.15 arc | 29 | Q=3 T=0 GRIDS_DIFFER | Q=3 of 5 cyclic, T=2 (2 zeros of the system) | odd | 0 | 1.01e-2 | 2.03e-2 | 444621 | 18.7s | CORRECTED |
| 818 | area_cont_theta0.12_P160_best | fwd | const 0.33 arc | 27 | Q=5 T=6 OK | Q=5 of 13 cyclic, T=6 (9 zeros of the system) | odd | 0 | 6.54e-2 | 1.68e-2 | 12272 | 0.4s | CONFIRMED |
| 822 | area_cont_theta0.12_P160_best | fwd | trig arc | 27 | Q=9 T=2 OK | Q=9 of 13 cyclic, T=2 (3 zeros of the system) | odd | 0 | 1.21e0 | 7.03e-3 | 7893 | 0.3s | CONFIRMED |
| 823 | area_cont_theta0.12_P160_best | fwd | trig arc | 27 | Q=8 T=0 VIOLATION | Q=8 of 13 cyclic, T=1 (3 zeros of the system) | odd | 0 | 1.65e-5 | 3.30e-5 | 20506 | 1.9s | MISCOUNT |
| 827 | area_cont_theta0.12_P160_best | fwd | trig warp | 27 | Q=8 T=4 VIOLATION | Q=8 of 13 cyclic, T=5 (6 zeros of the system) | odd | 0 | 3.68e-6 | 7.36e-6 | 72183 | 11.6s | MISCOUNT |
| 828 | area_cont_theta0.12_P160_best | fwd | trig warp | 27 | Q=8 T=2 VIOLATION | Q=8 of 13 cyclic, T=3 (4 zeros of the system) | odd | 0 | 1.65e-5 | 3.30e-5 | 60347 | 11.7s | MISCOUNT |
| 829 | area_cont_theta0.12_P160_best | fwd | trig edge | 27 | Q=7 T=4 AMBIGUOUS | Q=7 of 13 cyclic, T=4 (10 zeros of the system) | odd | 0 | 3.64e-3 | 7.30e-3 | 110265 | 3.8s | CORRECTED |
| 837 | area_cont_theta0.12_P160_best | rev | const 0.25 warp | 27 | Q=8 T=2 VIOLATION | Q=8 of 13 cyclic, T=3 (5 zeros of the system) | odd | 0 | 1.65e-5 | 3.30e-5 | 58103 | 9.9s | MISCOUNT |
| 840 | area_cont_theta0.12_P160_best | rev | trig arc | 27 | Q=8 T=2 VIOLATION | Q=8 of 13 cyclic, T=3 (4 zeros of the system) | odd | 0 | 3.68e-6 | 7.36e-6 | 35360 | 4.0s | MISCOUNT |
| 842 | area_cont_theta0.12_P160_best | rev | trig arc | 27 | Q=8 T=2 VIOLATION | Q=8 of 13 cyclic, T=3 (4 zeros of the system) | odd | 0 | 1.65e-5 | 3.30e-5 | 28396 | 2.8s | MISCOUNT |
| 852 | area_cont_theta0.12_P40_best | fwd | const 0.33 arc | 27 | Q=3 T=6 OK | Q=3 of 7 cyclic, T=6 (8 zeros of the system) | odd | 0 | 2.43e-1 | 1.15e-2 | 14199 | 1.8s | CONFIRMED |
| 854 | area_cont_theta0.12_P40_best | fwd | const 0.25 warp | 27 | Q=3 T=6 OK | Q=3 of 7 cyclic, T=6 (6 zeros of the system) | odd | 0 | 5.58e-3 | 1.12e-2 | 6623 | 1.0s | CONFIRMED |
| 858 | area_cont_theta0.12_P40_best | fwd | trig arc | 27 | Q=4 T=4 VIOLATION | Q=4 of 7 cyclic, T=5 (7 zeros of the system) | odd | 0 | 1.84e-4 | 3.67e-4 | 17496 | 1.8s | MISCOUNT |
| 862 | area_cont_theta0.12_P40_best | fwd | trig warp | 27 | Q=4 T=6 VIOLATION | Q=4 of 7 cyclic, T=7 (9 zeros of the system) | odd | 0 | 1.84e-4 | 3.67e-4 | 39010 | 5.2s | MISCOUNT |
| 863 | area_cont_theta0.12_P40_best | fwd | trig edge | 27 | Q=3 T=4 AMBIGUOUS | Q=3 of 7 cyclic, T=4 (8 zeros of the system) | odd | 0 | 1.83e-3 | 3.27e-3 | 56374 | 3.1s | CORRECTED |
| 864 | area_cont_theta0.12_P40_best | fwd | trig edge | 27 | Q=3 T=2 AMBIGUOUS | Q=3 of 7 cyclic, T=2 (5 zeros of the system) | odd | 0 | 6.97e-3 | 3.64e-4 | 21023 | 0.9s | CORRECTED |
| 871 | area_cont_theta0.12_P40_best | rev | const 0.25 warp | 27 | Q=4 T=2 VIOLATION | Q=4 of 7 cyclic, T=3 (3 zeros of the system) | odd | 0 | 1.84e-4 | 3.67e-4 | 14273 | 1.6s | MISCOUNT |
| 872 | area_cont_theta0.12_P40_best | rev | const 0.4 edge | 27 | Q=3 T=2 AMBIGUOUS | Q=3 of 7 cyclic, T=2 (4 zeros of the system) | odd | 0 | 2.34e1 | 2.44e-3 | 80662 | 3.0s | CORRECTED |
| 874 | area_cont_theta0.12_P40_best | rev | trig arc | 27 | Q=4 T=6 VIOLATION | Q=4 of 7 cyclic, T=7 (9 zeros of the system) | odd | 0 | 1.84e-4 | 3.67e-4 | 19143 | 3.1s | MISCOUNT |
| 876 | area_cont_theta0.12_P40_best | rev | trig arc | 27 | Q=4 T=2 VIOLATION | Q=4 of 7 cyclic, T=3 (3 zeros of the system) | odd | 0 | 1.84e-4 | 3.67e-4 | 14954 | 1.9s | MISCOUNT |
| 877 | area_cont_theta0.12_P40_best | rev | trig warp | 27 | Q=4 T=4 VIOLATION | Q=4 of 7 cyclic, T=5 (5 zeros of the system) | odd | 0 | 1.84e-4 | 3.67e-4 | 18093 | 3.3s | MISCOUNT |
| 886 | rooms_m40_lam0.95 | fwd | const 0.33 arc | 13 | Q=3 T=4 OK | Q=3 of 3 cyclic, T=4 (4 zeros of the system) | odd | 0 | 3.21e-1 | 6.24e-2 | 4270 | 0.1s | CONFIRMED |
| 888 | rooms_m40_lam0.95 | fwd | const 0.25 warp | 13 | Q=3 T=2 OK | Q=3 of 3 cyclic, T=2 (2 zeros of the system) | odd | 0 | 4.47e-1 | 7.44e-2 | 3334 | 0.1s | CONFIRMED |
| 920 | rooms_m160_lam0.95 | fwd | const 0.33 arc | 13 | Q=1 T=6 OK | Q=1 of 1 cyclic, T=6 (6 zeros of the system) | odd | 0 | 2.62e-1 | 1.17e-2 | 5810 | 0.6s | CONFIRMED |
| 922 | rooms_m160_lam0.95 | fwd | const 0.25 warp | 13 | Q=1 T=2 OK | Q=1 of 1 cyclic, T=2 (2 zeros of the system) | odd | 0 | 2.32e0 | 4.08e-2 | 4116 | 1.1s | CONFIRMED |
| 957 | rooms_m640_lam0.2 | fwd | const 0.4 edge | 13 | Q=0 T=3 OK | Q=0 of 1 cyclic, T=3 (5 zeros of the system) | odd | 0 | 1.87e0 | 9.05e-2 | 4981 | 0.4s | CONFIRMED |
| 962 | rooms_m640_lam0.2 | fwd | trig warp | 13 | Q=1 T=2 OK | Q=1 of 1 cyclic, T=2 (2 zeros of the system) | odd | 0 | 1.97e-1 | 4.89e-2 | 2627 | 0.4s | CONFIRMED |
| 988 | three rooms P(171) | fwd | const 0.33 arc | 13 | Q=1 T=6 OK | Q=1 of 1 cyclic, T=6 (6 zeros of the system) | odd | 0 | 3.86e-2 | 1.35e-2 | 4400 | 0.4s | CONFIRMED |
| 990 | three rooms P(171) | fwd | const 0.25 warp | 13 | Q=1 T=4 OK | Q=1 of 1 cyclic, T=4 (4 zeros of the system) | odd | 0 | 8.20e-2 | 2.20e-2 | 2458 | 0.3s | CONFIRMED |
| 1022 | three rooms P(640) | fwd | const 0.33 arc | 13 | Q=3 T=6 OK | Q=3 of 3 cyclic, T=6 (7 zeros of the system) | odd | 0 | 1.07e-2 | 1.21e-2 | 4540 | 0.2s | CONFIRMED |
| 1024 | three rooms P(640) | fwd | const 0.25 warp | 13 | Q=3 T=2 OK | Q=3 of 3 cyclic, T=2 (4 zeros of the system) | odd | 0 | 8.71e-3 | 1.75e-2 | 3296 | 1.0s | CONFIRMED |
| 1056 | three rooms P(5000) | fwd | const 0.33 arc | 13 | Q=3 T=6 OK | Q=3 of 3 cyclic, T=6 (7 zeros of the system) | odd | 0 | 1.37e-3 | 2.75e-3 | 4554 | 0.5s | CONFIRMED |
| 1058 | three rooms P(5000) | fwd | const 0.25 warp | 13 | Q=3 T=2 OK | Q=3 of 3 cyclic, T=2 (2 zeros of the system) | odd | 0 | 2.65e-4 | 5.30e-4 | 2276 | 0.5s | CONFIRMED |
| 1090 | hub 16-gon, m = 127 | fwd | const 0.33 arc | 16 | Q=7 T=4 OK | Q=7 of 13 cyclic, T=4 (5 zeros of the system) | odd | 0 | 1.75e-3 | 3.50e-3 | 62430 | 3.4s | CONFIRMED |
| 1092 | hub 16-gon, m = 127 | fwd | const 0.25 warp | 16 | Q=8 T=3 OK | Q=8 of 13 cyclic, T=3 (4 zeros of the system) | odd | 0 | 7.63e-3 | 1.53e-2 | 4460 | 0.7s | CONFIRMED |
| 1099 | hub 16-gon, m = 127 | fwd | trig warp | 16 | Q=10 T=2 VIOLATION | Q=10 of 13 cyclic, T=3 (3 zeros of the system) | odd | 0 | 8.33e-5 | 1.67e-4 | 131417 | 28.7s | MISCOUNT |
| 1100 | hub 16-gon, m = 127 | fwd | trig warp | 16 | Q=6 T=2 VIOLATION | Q=6 of 13 cyclic, T=3 (3 zeros of the system) | odd | 0 | 3.04e-5 | 6.07e-5 | 180488 | 42.6s | MISCOUNT |
| 1101 | hub 16-gon, m = 127 | fwd | trig edge | 16 | Q=7 T=6 AMBIGUOUS | Q=7 of 13 cyclic, T=6 (8 zeros of the system) | odd | 0 | 6.31e-4 | 1.88e-4 | 96628 | 13.9s | CORRECTED |
| 1102 | hub 16-gon, m = 127 | fwd | trig edge | 16 | Q=8 T=5 AMBIGUOUS | Q=8 of 13 cyclic, T=5 (6 zeros of the system) | odd | 0 | 4.32e-4 | 3.51e-4 | 74739 | 5.1s | CORRECTED |
| 1104 | hub 16-gon, m = 127 | fwd | exit 0.3 arc | 16 | Q=11 T=0 GRIDS_DIFFER | Q=11 of 13 cyclic, T=2 (2 zeros of the system) | odd | 0 | 3.04e-5 | 6.07e-5 | 2863427 | 215.9s | CORRECTED |
| 1111 | hub 16-gon, m = 127 | rev | trig arc | 16 | Q=8 T=2 VIOLATION | Q=8 of 13 cyclic, T=3 (8 zeros of the system) | odd | 0 | 3.04e-5 | 6.07e-5 | 161089 | 23.4s | MISCOUNT |
| 1113 | hub 16-gon, m = 127 | rev | trig arc | 16 | Q=9 T=1 VIOLATION | Q=9 of 13 cyclic, T=2 (5 zeros of the system) | odd | 0 | 3.04e-5 | 6.07e-5 | 131284 | 12.7s | MISCOUNT |
| 1118 | hub 16-gon, m = 127 | rev | trig edge | 16 | Q=9 T=5 AMBIGUOUS | Q=9 of 13 cyclic, T=6 (16 zeros of the system) | odd | 0 | 3.04e-5 | 6.07e-5 | 434119 | 59.8s | CORRECTED |
| 1119 | hub 16-gon, m = 127 | rev | trig edge | 16 | Q=7 T=4 AMBIGUOUS | Q=7 of 13 cyclic, T=4 (6 zeros of the system) | odd | 0 | 1.35e0 | 6.21e-5 | 220671 | 11.0s | CORRECTED |
| 1124 | quasi_prod_K2best_best | fwd | const 0.33 arc | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 15984 | 1.4s | MISCOUNT |
| 1125 | quasi_prod_K2best_best | fwd | const 0.45 arc | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 17274 | 1.3s | MISCOUNT |
| 1126 | quasi_prod_K2best_best | fwd | const 0.25 warp | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 22738 | 3.1s | MISCOUNT |
| 1127 | quasi_prod_K2best_best | fwd | const 0.4 edge | 16 | Q=1 T=2 AMBIGUOUS | Q=1 of 5 cyclic, T=2 (4 zeros of the system) | odd | 0 | 7.01e-3 | 1.84e-4 | 363494 | 40.0s | CORRECTED |
| 1128 | quasi_prod_K2best_best | fwd | trig arc | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 26837 | 4.4s | MISCOUNT |
| 1129 | quasi_prod_K2best_best | fwd | trig arc | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 16998 | 2.6s | MISCOUNT |
| 1130 | quasi_prod_K2best_best | fwd | trig arc | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 17132 | 3.1s | MISCOUNT |
| 1131 | quasi_prod_K2best_best | fwd | trig arc | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 17668 | 2.0s | MISCOUNT |
| 1135 | quasi_prod_K2best_best | fwd | trig edge | 16 | Q=2 T=1 AMBIGUOUS | Q=2 of 5 cyclic, T=1 (3 zeros of the system) | odd | 0 | 2.59e-3 | 5.19e-3 | 456308 | 25.9s | CORRECTED |
| 1136 | quasi_prod_K2best_best | fwd | trig edge | 16 | Q=2 T=5 AMBIGUOUS | Q=2 of 5 cyclic, T=5 (7 zeros of the system) | odd | 0 | 2.59e-3 | 1.64e-4 | 316334 | 15.5s | CORRECTED |
| 1138 | quasi_prod_K2best_best | fwd | exit 0.3 arc | 16 | Q=0 T=1 GRIDS_DIFFER | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 720447 | 64.7s | CORRECTED |
| 1141 | quasi_prod_K2best_best | rev | const 0.33 arc | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 15812 | 1.6s | MISCOUNT |
| 1142 | quasi_prod_K2best_best | rev | const 0.45 arc | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 19945 | 1.7s | MISCOUNT |
| 1143 | quasi_prod_K2best_best | rev | const 0.25 warp | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 23132 | 6.8s | MISCOUNT |
| 1144 | quasi_prod_K2best_best | rev | const 0.4 edge | 16 | Q=1 T=2 AMBIGUOUS | Q=1 of 5 cyclic, T=2 (3 zeros of the system) | odd | 0 | 7.01e-3 | 1.84e-4 | 812696 | 38.3s | CORRECTED |
| 1145 | quasi_prod_K2best_best | rev | trig arc | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 26779 | 3.7s | MISCOUNT |
| 1149 | quasi_prod_K2best_best | rev | trig warp | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 32146 | 7.9s | MISCOUNT |
| 1150 | quasi_prod_K2best_best | rev | trig warp | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 22371 | 6.4s | MISCOUNT |
| 1151 | quasi_prod_K2best_best | rev | trig warp | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 26707 | 11.9s | MISCOUNT |
| 1152 | quasi_prod_K2best_best | rev | trig edge | 16 | Q=1 T=3 VIOLATION | Q=1 of 5 cyclic, T=4 (5 zeros of the system) | odd | 0 | 2.10e-1 | 1.11e-4 | 2845614 | 160.7s | MISCOUNT |
| 1153 | quasi_prod_K2best_best | rev | trig edge | 16 | Q=2 T=2 VIOLATION | Q=2 of 5 cyclic, T=3 (3 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 43174 | 5.5s | MISCOUNT |
| 1155 | quasi_prod_K2best_best | rev | exit 0.3 arc | 16 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 2.71e-7 | 5.41e-7 | 778193 | 81.9s | MISCOUNT |
| 1157 | quasi_prod_comb_best | fwd | const 0.2 arc | 21 | Q=2 T=1 OK | Q=2 of 5 cyclic, T=1 (3 zeros of the system) | odd | 0 | 1.69e-2 | 2.79e-2 | 11053 | 1.5s | CONFIRMED |
| 1158 | quasi_prod_comb_best | fwd | const 0.33 arc | 21 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 11213 | 1.4s | MISCOUNT |
| 1159 | quasi_prod_comb_best | fwd | const 0.45 arc | 21 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 10493 | 0.8s | MISCOUNT |
| 1161 | quasi_prod_comb_best | fwd | const 0.4 edge | 21 | Q=3 T=2 OK | Q=3 of 5 cyclic, T=2 (2 zeros of the system) | odd | 0 | 5.12e-1 | 4.26e-2 | 23563 | 6.3s | CONFIRMED |
| 1162 | quasi_prod_comb_best | fwd | trig arc | 21 | Q=1 T=2 AMBIGUOUS | Q=1 of 5 cyclic, T=2 (3 zeros of the system) | odd | 0 | 2.47e-2 | 1.80e-2 | 49720 | 5.1s | CORRECTED |
| 1163 | quasi_prod_comb_best | fwd | trig arc | 21 | Q=4 T=0 VIOLATION | Q=4 of 5 cyclic, T=1 (4 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 23861 | 2.3s | MISCOUNT |
| 1164 | quasi_prod_comb_best | fwd | trig arc | 21 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 15407 | 5.1s | MISCOUNT |
| 1165 | quasi_prod_comb_best | fwd | trig arc | 21 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 14132 | 2.2s | MISCOUNT |
| 1168 | quasi_prod_comb_best | fwd | trig warp | 21 | Q=0 T=2 VIOLATION | Q=0 of 5 cyclic, T=3 (6 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 26727 | 6.3s | MISCOUNT |
| 1169 | quasi_prod_comb_best | fwd | trig edge | 21 | Q=4 T=0 VIOLATION | Q=4 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 22460 | 6.2s | MISCOUNT |
| 1170 | quasi_prod_comb_best | fwd | trig edge | 21 | Q=4 T=2 VIOLATION | Q=4 of 5 cyclic, T=3 (6 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 26815 | 2.0s | MISCOUNT |
| 1171 | quasi_prod_comb_best | fwd | exit 0.15 arc | 21 | Q=1 T=2 OK | Q=1 of 5 cyclic, T=2 (5 zeros of the system) | odd | 0 | 1.10e-1 | 3.52e-2 | 4769857 | 170.1s | CONFIRMED |
| 1172 | quasi_prod_comb_best | fwd | exit 0.3 arc | 21 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 3175637 | 128.6s | MISCOUNT |
| 1175 | quasi_prod_comb_best | rev | const 0.33 arc | 21 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 11689 | 1.3s | MISCOUNT |
| 1176 | quasi_prod_comb_best | rev | const 0.45 arc | 21 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 10482 | 1.2s | MISCOUNT |
| 1177 | quasi_prod_comb_best | rev | const 0.25 warp | 21 | Q=1 T=2 AMBIGUOUS | Q=1 of 5 cyclic, T=2 (5 zeros of the system) | odd | 0 | 2.26e-2 | 1.25e-2 | 19140 | 2.7s | CORRECTED |
| 1179 | quasi_prod_comb_best | rev | trig arc | 21 | Q=0 T=2 VIOLATION | Q=0 of 5 cyclic, T=3 (13 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 31267 | 3.8s | MISCOUNT |
| 1181 | quasi_prod_comb_best | rev | trig arc | 21 | Q=4 T=0 VIOLATION | Q=4 of 5 cyclic, T=1 (1 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 25372 | 1.5s | MISCOUNT |
| 1182 | quasi_prod_comb_best | rev | trig arc | 21 | Q=0 T=2 VIOLATION | Q=0 of 5 cyclic, T=3 (7 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 19193 | 2.7s | MISCOUNT |
| 1183 | quasi_prod_comb_best | rev | trig warp | 21 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (2 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 21404 | 4.5s | MISCOUNT |
| 1184 | quasi_prod_comb_best | rev | trig warp | 21 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (4 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 26157 | 4.3s | MISCOUNT |
| 1185 | quasi_prod_comb_best | rev | trig warp | 21 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (6 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 21787 | 4.1s | MISCOUNT |
| 1186 | quasi_prod_comb_best | rev | trig edge | 21 | Q=4 T=0 VIOLATION | Q=4 of 5 cyclic, T=1 (1 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 24577 | 1.7s | MISCOUNT |
| 1187 | quasi_prod_comb_best | rev | trig edge | 21 | Q=4 T=0 AMBIGUOUS | Q=4 of 5 cyclic, T=1 (1 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 40543 | 3.5s | CORRECTED |
| 1188 | quasi_prod_comb_best | rev | exit 0.15 arc | 21 | Q=1 T=2 OK | Q=1 of 5 cyclic, T=2 (6 zeros of the system) | odd | 0 | 6.19e-2 | 2.98e-2 | 4566285 | 176.6s | CONFIRMED |
| 1189 | quasi_prod_comb_best | rev | exit 0.3 arc | 21 | Q=0 T=0 VIOLATION | Q=0 of 5 cyclic, T=1 (3 zeros of the system) | odd | 0 | 1.55e-5 | 3.10e-5 | 3193632 | 120.8s | MISCOUNT |
| 1190 | quasi_prod_hub3_best | fwd | const 0.07 arc | 21 | Q=3 T=2 OK | Q=3 of 3 cyclic, T=2 (5 zeros of the system) | odd | 0 | 1.17e0 | 2.49e-3 | 19505 | 1.8s | CONFIRMED |
| 1191 | quasi_prod_hub3_best | fwd | const 0.2 arc | 21 | Q=0 T=1 OK | Q=0 of 3 cyclic, T=1 (1 zeros of the system) | odd | 0 | 2.57e-2 | 2.14e-2 | 7399 | 2.2s | CONFIRMED |
| 1192 | quasi_prod_hub3_best | fwd | const 0.33 arc | 21 | Q=0 T=0 VIOLATION | Q=0 of 3 cyclic, T=1 (2 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 7999 | 0.7s | MISCOUNT |
| 1193 | quasi_prod_hub3_best | fwd | const 0.45 arc | 21 | Q=0 T=1 GRIDS_DIFFER | Q=0 of 3 cyclic, T=1 (2 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 8019 | 0.8s | CORRECTED |
| 1194 | quasi_prod_hub3_best | fwd | const 0.25 warp | 21 | Q=0 T=0 VIOLATION | Q=0 of 3 cyclic, T=1 (1 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 6960 | 0.8s | MISCOUNT |
| 1196 | quasi_prod_hub3_best | fwd | trig arc | 21 | Q=0 T=1 GRIDS_DIFFER | Q=0 of 3 cyclic, T=1 (1 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 9304 | 2.1s | CORRECTED |
| 1198 | quasi_prod_hub3_best | fwd | trig arc | 21 | Q=0 T=1 GRIDS_DIFFER | Q=0 of 3 cyclic, T=1 (2 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 11142 | 3.4s | CORRECTED |
| 1200 | quasi_prod_hub3_best | fwd | trig warp | 21 | Q=0 T=1 GRIDS_DIFFER | Q=0 of 3 cyclic, T=1 (2 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 12427 | 3.2s | CORRECTED |
| 1201 | quasi_prod_hub3_best | fwd | trig warp | 21 | Q=0 T=1 GRIDS_DIFFER | Q=0 of 3 cyclic, T=1 (1 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 9834 | 1.7s | CORRECTED |
| 1205 | quasi_prod_hub3_best | fwd | exit 0.15 arc | 21 | Q=0 T=2 VIOLATION | Q=0 of 3 cyclic, T=3 (5 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 1801398 | 62.0s | MISCOUNT |
| 1206 | quasi_prod_hub3_best | fwd | exit 0.3 arc | 21 | Q=0 T=1 GRIDS_DIFFER | Q=0 of 3 cyclic, T=1 (2 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 877337 | 50.5s | CORRECTED |
| 1209 | quasi_prod_hub3_best | rev | const 0.33 arc | 21 | Q=0 T=0 VIOLATION | Q=0 of 3 cyclic, T=1 (2 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 7731 | 0.8s | MISCOUNT |
| 1210 | quasi_prod_hub3_best | rev | const 0.45 arc | 21 | Q=0 T=1 GRIDS_DIFFER | Q=0 of 3 cyclic, T=1 (2 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 7779 | 1.5s | CORRECTED |
| 1211 | quasi_prod_hub3_best | rev | const 0.25 warp | 21 | Q=0 T=2 VIOLATION | Q=0 of 3 cyclic, T=3 (5 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 9529 | 1.0s | MISCOUNT |
| 1214 | quasi_prod_hub3_best | rev | trig arc | 21 | Q=0 T=0 VIOLATION | Q=0 of 3 cyclic, T=1 (2 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 9608 | 1.4s | MISCOUNT |
| 1215 | quasi_prod_hub3_best | rev | trig arc | 21 | Q=0 T=3 GRIDS_DIFFER | Q=0 of 3 cyclic, T=3 (6 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 11902 | 3.7s | CORRECTED |
| 1217 | quasi_prod_hub3_best | rev | trig warp | 21 | Q=0 T=1 AMBIGUOUS | Q=0 of 3 cyclic, T=1 (1 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 12415 | 2.6s | CORRECTED |
| 1219 | quasi_prod_hub3_best | rev | trig warp | 21 | Q=0 T=0 VIOLATION | Q=0 of 3 cyclic, T=1 (1 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 10418 | 1.6s | MISCOUNT |
| 1222 | quasi_prod_hub3_best | rev | exit 0.15 arc | 21 | Q=0 T=2 VIOLATION | Q=0 of 3 cyclic, T=3 (6 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 2517665 | 88.3s | MISCOUNT |
| 1223 | quasi_prod_hub3_best | rev | exit 0.3 arc | 21 | Q=0 T=0 VIOLATION | Q=0 of 3 cyclic, T=1 (2 zeros of the system) | odd | 0 | 5.79e-4 | 1.16e-3 | 1133839 | 52.4s | MISCOUNT |
| 1260 | quasi_rho_P40_best | fwd | const 0.33 arc | 30 | Q=1 T=4 OK | Q=1 of 3 cyclic, T=4 (4 zeros of the system) | odd | 0 | 8.84e-2 | 3.16e-2 | 5902 | 0.5s | CONFIRMED |
| 1262 | quasi_rho_P40_best | fwd | const 0.25 warp | 30 | Q=1 T=2 OK | Q=1 of 3 cyclic, T=2 (4 zeros of the system) | odd | 0 | 1.65e-1 | 3.80e-2 | 6093 | 1.8s | CONFIRMED |
| 1272 | quasi_rho_P40_best | fwd | trig edge | 30 | Q=1 T=4 AMBIGUOUS | Q=1 of 3 cyclic, T=4 (7 zeros of the system) | odd | 0 | 2.27e-2 | 1.21e-2 | 7219 | 0.6s | CORRECTED |
| 2884 | random star 38 (n=5) | rev | trig warp | 5 | Q=0 T=1 OK | Q=0 of 1 cyclic, T=1 (2 zeros of the system) | odd | 0 | 3.33e-1 | 7.36e-2 | 4312 | 0.7s | CONFIRMED |
