import OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1

/-! Sort and positively rescale the weights without losing any nonnegative subsets. -/

-- Credit: @leo-cheung-itlger

open Finset ManickamMiklosSinghiConjecture

theorem OMA.solution :
    OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1.H1 := by
  classical
  intro bound n k hk hn hnk hnd x hx
  by_cases hzero : x = 0
  · subst x
    have hall : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
        0 ≤ ∑ i ∈ S, (0 : Fin n → ℝ) i := by simp
    rw [nonnegSubsetCount, filter_true_of_mem hall, card_powersetCard, card_univ, Fintype.card_fin]
    have hpass := Nat.choose_succ_succ (n - 1) (k - 1)
    have hn' : (n - 1).succ = n := by omega
    have hk' : (k - 1).succ = k := by omega
    rw [hn', hk'] at hpass
    omega
  let σ := Tuple.sort x
  let A := ∑ i, |x i|
  have hA : 0 < A := by
    have hi : ∃ i, x i ≠ 0 := by
      by_contra! hb
      exact hzero (funext hb)
    obtain ⟨i, hi⟩ := hi
    exact Finset.sum_pos' (fun j _ => abs_nonneg (x j)) ⟨i, mem_univ _, abs_pos.mpr hi⟩
  let y : Fin n → ℝ := fun i => A⁻¹ * x (σ i)
  have hy : Monotone y := fun i j hij =>
    mul_le_mul_of_nonneg_left (Tuple.monotone_sort x hij) (inv_pos.mpr hA).le
  have hsum : ∑ i, x (σ i) = 0 := (Equiv.sum_comp σ x).trans hx
  have hnorm : ∑ i, |x (σ i)| = A := Equiv.sum_comp σ (fun i => |x i|)
  have hySum : ∑ i, y i = 0 := by
    simp only [y, ← mul_sum, hsum, mul_zero]
  have hyNorm : ∑ i, |y i| = 1 := by
    simp only [y, abs_mul, abs_of_pos (inv_pos.mpr hA), ← mul_sum, hnorm, inv_mul_cancel₀ hA.ne']
  refine (bound n k hk hn hnk hnd y hy hySum hyNorm).trans ?_
  unfold nonnegSubsetCount
  refine Finset.card_le_card_of_injOn (fun S => S.map σ.toEmbedding) ?_ ?_
  · intro S hS
    have hm := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simpa using (Finset.mem_powersetCard.mp hm.1).2⟩, ?_⟩
    rw [Finset.sum_map]
    have hsum' : 0 ≤ A⁻¹ * ∑ i ∈ S, x (σ i) := by
      simpa only [y, ← mul_sum] using hm.2
    exact nonneg_of_mul_nonneg_right hsum' (inv_pos.mpr hA)
  · intro S _ T _ h
    exact Finset.map_injective _ h
