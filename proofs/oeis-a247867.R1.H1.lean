import OMAReductions.R_oeis_a247867_R1

private theorem noSmallDivisor {n d : ℕ} (hp : n.Prime) (hd : d ≠ 1) (hlt : d < n) :
    ¬ d ∣ n := by
  intro h
  rcases (Nat.dvd_prime hp).mp h with he | he
  · exact hd he
  · omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a247867_R1.H1 := by
  intro k hk hp ht hlo
  have h₂ := noSmallDivisor hp (show 2 ≠ 1 by decide) (by omega)
  have h₃ := noSmallDivisor hp (show 3 ≠ 1 by decide) (by omega)
  have ht₃ := noSmallDivisor ht (show 3 ≠ 1 by decide) (by omega)
  simp only [Nat.dvd_iff_mod_eq_zero] at h₂ h₃ ht₃
  have hmod : k % 6 = 5 := by
    have hr : k % 6 < 6 := Nat.mod_lt _ (by decide)
    have hdiv : k = 6 * (k / 6) + k % 6 := by omega
    generalize k % 6 = r at hr hdiv ⊢
    rw [hdiv] at h₂ h₃ ht₃
    interval_cases r <;> omega
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 6 * j + 5 := ⟨k / 6, by omega⟩
  have hj : j ≤ 165 := by omega
  interval_cases j <;> norm_num at hp <;> norm_num at ht
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5501, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6469, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8581, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11897, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15329, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16921, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26153, by norm_num, by norm_num, by norm_num⟩
