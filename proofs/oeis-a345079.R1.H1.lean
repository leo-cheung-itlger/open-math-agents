import OMAReductions.R_oeis_a345079_R1

open Polynomial OMA.S_oeis_a345079
-- Witness indices follow desk note #907032 by @Shanwenzhe.

-- Coefficients in order of increasing degree.
private noncomputable def fromCoeffs : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c + X * fromCoeffs cs

private theorem coeff_fromCoeffs (cs : List ℤ) (i : ℕ) :
    (fromCoeffs cs).coeff i = cs.getD i 0 := by
  induction cs generalizing i with
  | nil => simp [fromCoeffs]
  | cons c cs ih =>
    cases i with
    | zero => simp [fromCoeffs]
    | succ i =>
      simp only [fromCoeffs, coeff_add, coeff_X_mul, coeff_C,
        if_neg (Nat.succ_ne_zero i), zero_add, ih]
      rfl

private def coeffs1 : List ℤ := [-1, 1]

private def coeffs2 : List ℤ := [1, 1]

private def coeffs3 : List ℤ := [1, 1, 1]

private def coeffs4 : List ℤ := [1, 0, 1]

private def coeffs15 : List ℤ := [1, -1, 0, 1, -1, 1, 0, -1, 1]

private def coeffs30 : List ℤ := [1, 1, 0, -1, -1, -1, 0, 1, 1]

private def coeffs105 : List ℤ := [1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1, 1,
  1, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 1,
  1, 1, 1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1,
  1]

private def coeffs330 : List ℤ := [1, -1, 1, 0, 0, 1, -1, 1, 0, 0, 0, 1, -1, 1, 0, -1,
  2, -2, 1, 0, -1, 1, -1, 0, 0, 0, -1, 1, -1, 0, 1, -2,
  2, -2, 1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2,
  2, -2, 1, 0, -1, 1, -1, 0, 0, 0, -1, 1, -1, 0, 1, -2,
  2, -1, 0, 1, -1, 1, 0, 0, 0, 1, -1, 1, 0, 0, 1, -1,
  1]

private theorem poly1 : cyclotomic 1 ℤ = fromCoeffs coeffs1 := by
  rw [cyclotomic_one]
  simp [coeffs1, fromCoeffs, sub_eq_add_neg, add_comm]

private theorem poly2 : cyclotomic 2 ℤ = fromCoeffs coeffs2 := by
  rw [cyclotomic_two]
  simp [coeffs2, fromCoeffs, add_comm]

private theorem poly3 : cyclotomic 3 ℤ = fromCoeffs coeffs3 := by
  rw [cyclotomic_three]
  simp [coeffs3, fromCoeffs]
  ring

private theorem poly4 : cyclotomic 4 ℤ = fromCoeffs coeffs4 := by
  have h := cyclotomic_expand_eq_cyclotomic (n := 2) Nat.prime_two (dvd_refl 2) ℤ
  change expand ℤ 2 (cyclotomic 2 ℤ) = cyclotomic 4 ℤ at h
  rw [← h, poly2]
  simp [coeffs2, coeffs4, fromCoeffs, expand_X]
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem poly15 : cyclotomic 15 ℤ = fromCoeffs coeffs15 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (R := ℤ) (n := 3)
    (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 3)
  change expand ℤ 5 (cyclotomic 3 ℤ) = cyclotomic 15 ℤ * cyclotomic 3 ℤ at h
  apply mul_right_cancel₀ (cyclotomic_ne_zero 3 ℤ)
  rw [← h, poly3]
  simp [coeffs3, coeffs15, fromCoeffs, expand_X]
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem poly30 : cyclotomic 30 ℤ = fromCoeffs coeffs30 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (R := ℤ) (n := 15)
    (by decide : Nat.Prime 2) (by decide : ¬ 2 ∣ 15)
  change expand ℤ 2 (cyclotomic 15 ℤ) = cyclotomic 30 ℤ * cyclotomic 15 ℤ at h
  apply mul_right_cancel₀ (cyclotomic_ne_zero 15 ℤ)
  rw [← h, poly15]
  simp [coeffs15, coeffs30, fromCoeffs, expand_X]
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem poly105 : cyclotomic 105 ℤ = fromCoeffs coeffs105 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (R := ℤ) (n := 15)
    (by decide : Nat.Prime 7) (by decide : ¬ 7 ∣ 15)
  change expand ℤ 7 (cyclotomic 15 ℤ) = cyclotomic 105 ℤ * cyclotomic 15 ℤ at h
  apply mul_right_cancel₀ (cyclotomic_ne_zero 15 ℤ)
  rw [← h, poly15]
  simp [coeffs15, coeffs105, fromCoeffs, expand_X]
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem poly330 : cyclotomic 330 ℤ = fromCoeffs coeffs330 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (R := ℤ) (n := 30)
    (by decide : Nat.Prime 11) (by decide : ¬ 11 ∣ 30)
  change expand ℤ 11 (cyclotomic 30 ℤ) = cyclotomic 330 ℤ * cyclotomic 30 ℤ at h
  apply mul_right_cancel₀ (cyclotomic_ne_zero 30 ℤ)
  rw [← h, poly30]
  simp [coeffs30, coeffs330, fromCoeffs, expand_X]
  ring

private theorem spread_eq {n d : ℕ} {cs : List ℤ} {lo hi : ℤ}
    (poly : cyclotomic n ℤ = fromCoeffs cs) (degree : Nat.totient n = d)
    (bounds : ∀ i : Fin (d + 1), lo ≤ cs.getD i.val 0 ∧ cs.getD i.val 0 ≤ hi)
    (imin imax : Fin (d + 1)) (hmin : cs.getD imin.val 0 = lo)
    (hmax : cs.getD imax.val 0 = hi) : a n = hi - lo := by
  have hd : (cyclotomic n ℤ).natDegree = d := (natDegree_cyclotomic n ℤ).trans degree
  have hc (i : ℕ) : (cyclotomic n ℤ).coeff i = cs.getD i 0 :=
    poly ▸ coeff_fromCoeffs cs i
  have hs (i : Fin (d + 1)) : i.val ∈ Finset.range ((cyclotomic n ℤ).natDegree + 1) := by
    rw [Finset.mem_range, hd]
    exact i.isLt
  unfold a
  congr 1
  · apply le_antisymm
    · apply Finset.sup'_le
      intro i hi'
      rw [hc]
      exact (bounds ⟨i, by simpa [hd] using hi'⟩).2
    · rw [← hmax, ← hc]
      exact Finset.le_sup' _ (hs imax)
  · apply le_antisymm
    · rw [← hmin, ← hc]
      exact Finset.inf'_le _ (hs imin)
    · apply Finset.le_inf'
      intro i hi'
      rw [hc]
      exact (bounds ⟨i, by simpa [hd] using hi'⟩).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a345079_R1.H1 := by
  intro k hk
  interval_cases k
  · refine ⟨2, by decide, ?_⟩
    rw [spread_eq (d := 1) (lo := (1)) (hi := 1) poly2
      (by decide) (by decide +kernel) 0 0 (by decide) (by decide)]
    decide
  · refine ⟨4, by decide, ?_⟩
    rw [spread_eq (d := 2) (lo := (0)) (hi := 1) poly4
      (by decide) (by decide +kernel) 1 0 (by decide) (by decide)]
    decide
  · refine ⟨1, by decide, ?_⟩
    rw [spread_eq (d := 1) (lo := (-1)) (hi := 1) poly1
      (by decide) (by decide +kernel) 0 1 (by decide) (by decide)]
    decide
  · refine ⟨105, by decide, ?_⟩
    rw [spread_eq (d := 48) (lo := (-2)) (hi := 1) poly105
      (by decide) (by decide +kernel) 7 0 (by decide) (by decide)]
    decide
  · refine ⟨330, by decide, ?_⟩
    rw [spread_eq (d := 80) (lo := (-2)) (hi := 2) poly330
      (by decide) (by decide +kernel) 17 16 (by decide) (by decide)]
    decide
