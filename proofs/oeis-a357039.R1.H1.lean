import OMAReductions.R_oeis_a357039_R1

open OMA.S_oeis_a357039

-- A preimage of 2 * n for each n from 2 to 100, in order.
private def derivativeWitness (n : ℕ) : ℕ :=
  ([
    4, 9, 15, 21, 8, 33, 12, 65, 51, 57, 20, 69, 115, 161, 16,
    93, 155, 217, 111, 185, 24, 129, 44, 141, 235, 329, 52, 265, 36, 177,
    183, 305, 40, 201, 68, 213, 219, 365, 32, 237, 395, 249, 415, 581, 56,
    445, 92, 1501, 291, 485, 303, 309, 81, 321, 48, 545, 339, 565, 116, 1417,
    84, 1469, 124, 381, 635, 393, 655, 917, 88, 417, 695, 973, 1507, 1529, 148,
    453, 72, 1057, 471, 135, 104, 489, 164, 501, 835, 1169, 80, 865, 1211, 537,
    543, 905, 132, 1969, 64, 573, 579, 965, 591
  ] : List ℕ)[n - 2]?.getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := by
  intro n hmax hmin
  refine ⟨derivativeWitness n, ?_⟩
  interval_cases n <;> decide +kernel
