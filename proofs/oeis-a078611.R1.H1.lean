import OMAReductions.R_oeis_a078611_R1

-- Step oeis-a078611.R1.H1: hypothesis H1 of reduction oeis-a078611.R1
-- Credit: @leo-cheung-itlger
-- H1 := ∀ p : ℕ, p.Prime → 3 < p → p ≤ 500 → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

private def radius (p : ℕ) : ℕ :=
  ((List.range p).find? fun k => decide (0 < k ∧ (p - k).Prime ∧ (p + k).Prime)).getD 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem radius_spec (p : ℕ) (lo : 3 < p) (hi : p ≤ 500) :
    p.Prime → 0 < radius p ∧ radius p < p ∧
      (p - radius p).Prime ∧ (p + radius p).Prime := by
  interval_cases p <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a078611_R1.H1 := by
  intro p hp lo hi
  exact ⟨radius p, radius_spec p lo hi hp⟩
