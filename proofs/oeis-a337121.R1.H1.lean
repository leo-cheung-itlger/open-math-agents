import OMAReductions.R_oeis_a337121_R1

-- Step oeis-a337121.R1.H1: hypothesis H1 of reduction oeis-a337121.R1
-- Credit: @leo-cheung-itlger
-- H1 := ∀ n : ℕ, 4 ≤ n → n ≤ 100 → 0 < a n

open OMA.S_oeis_a337121

-- The first 100 primes, indexed from zero. Each successive pair is checked below.
private def primeTable : Array ℕ := #[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
  41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
  439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541
]

-- One admissible pair for each index from 4 through 100.
private def witnesses : Array (ℕ × ℕ) := #[
  (5, 3), (7, 5), (11, 3), (11, 7), (17, 5), (13, 11), (17, 13), (23, 11),
  (23, 17), (23, 19), (29, 17), (31, 19), (31, 23), (31, 29), (41, 23), (41, 29),
  (43, 31), (47, 29), (47, 37), (43, 41), (47, 43), (53, 47), (59, 43), (59, 47),
  (67, 43), (59, 53), (61, 53), (71, 59), (73, 61), (71, 67), (83, 59), (79, 71),
  (83, 71), (89, 71), (89, 79), (97, 73), (97, 79), (103, 79), (101, 83), (113, 83),
  (107, 89), (101, 97), (107, 97), (113, 101), (137, 89), (127, 103), (127, 107), (127, 109),
  (137, 107), (131, 113), (151, 103), (131, 127), (139, 127), (139, 131), (163, 113), (149, 131),
  (151, 137), (149, 137), (157, 139), (173, 137), (163, 151), (167, 149), (163, 157), (173, 163),
  (173, 167), (191, 163), (179, 173), (181, 173), (181, 179), (191, 179), (197, 179), (239, 151),
  (193, 191), (197, 193), (211, 191), (211, 193), (233, 179), (223, 199), (233, 193), (223, 211),
  (233, 211), (269, 173), (239, 211), (227, 223), (233, 227), (233, 229), (239, 227), (241, 229),
  (241, 239), (251, 239), (263, 233), (263, 239), (269, 239), (271, 239), (271, 257), (269, 257),
  (281, 263)
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem next_in_table (i : ℕ) (hi : i < 99) :
    nextPrime primeTable[i]! = primeTable[i + 1]! := by
  interval_cases i <;> decide +kernel

private theorem prime0_eq_table (i : ℕ) (hi : i ≤ 99) :
    prime0 i = primeTable[i]! := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [prime0, ih (by omega), next_in_table i (by omega)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem witness_in_table (i : ℕ) (hi : i ≤ 96) :
    let r := primeTable[i + 3]!
    let x := witnesses[i]!
    x.1 < r ∧ x.2 < r ∧
      x.1.Prime ∧ x.2.Prime ∧ x.1 ≠ 2 ∧ x.2 ≠ 2 ∧ x.2 < x.1 ∧
      x.2 < x.1 + M (x.1 - x.2) ∧ x.1 + x.2 = r + M (x.1 - x.2) := by
  interval_cases i <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a337121_R1.H1 := by
  intro n hn hmax
  let i := n - 4
  have hi : i ≤ 96 := by dsimp [i]; omega
  have hindex : n - 1 = i + 3 := by dsimp [i]; omega
  have hprime : pr n = primeTable[i + 3]! := by
    unfold pr
    rw [hindex, prime0_eq_table _ (by omega)]
  obtain ⟨h₁, h₂, hpair⟩ := witness_in_table i hi
  rw [← hprime] at h₁ h₂ hpair
  unfold a
  refine Finset.card_pos.mpr ⟨witnesses[i]!, Finset.mem_filter.mpr ⟨?_, hpair⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h₁, Finset.mem_range.mpr h₂⟩
