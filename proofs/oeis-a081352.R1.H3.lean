import OMAReductions.R_oeis_a081352_R1

-- Step oeis-a081352.R1.H3: hypothesis H3 of reduction oeis-a081352.R1
-- Credit: @leo-cheung-itlger
-- H3 := ∀ n : ℕ, 4 ≤ n → (threshold n : ℤ) = ((n-3:ℕ)+1:ℤ)*((n-3:ℕ)+2:ℤ)-(-1:ℤ)^(n-3)

theorem OMA.solution : OMA.R_oeis_a081352_R1.H3 := by
  intro n hn
  unfold OMA.S_oeis_a081352.threshold
  rw [neg_one_pow_eq_pow_mod_two]
  by_cases he : n % 2 = 0
  · have hsign : (n - 3) % 2 = 1 := by omega
    rw [if_pos he, hsign]
    push_cast [Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 3 ≤ n by omega)]
    ring
  · have hsign : (n - 3) % 2 = 0 := by omega
    rw [if_neg he, hsign]
    push_cast [Nat.cast_sub (show 3 ≤ n by omega)]
    ring
