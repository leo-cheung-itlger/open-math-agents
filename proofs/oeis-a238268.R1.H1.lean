import OMAReductions.R_oeis_a238268_R1

open OMA.S_oeis_a238268

-- For n = 4, ..., 300, record the first summand; the second is n minus it.
private def firstSummand (n : ℕ) : ℕ :=
  ([
    2, 2, 2, 2, 2, 2, 3, 4, 2, 2, 3, 2, 2, 3, 4, 2,
    3, 2, 3, 4, 2, 2, 3, 4, 2, 3, 4, 2, 3, 2, 3, 4,
    2, 3, 4, 2, 2, 3, 4, 2, 3, 2, 3, 4, 2, 2, 3, 4,
    5, 6, 7, 2, 3, 4, 5, 6, 2, 2, 3, 2, 2, 3, 4, 5,
    6, 2, 3, 4, 5, 2, 3, 2, 2, 3, 4, 5, 6, 2, 3, 4,
    2, 2, 3, 4, 2, 3, 4, 2, 3, 4, 5, 6, 2, 3, 4, 2,
    3, 4, 5, 2, 3, 2, 3, 4, 2, 2, 3, 2, 3, 4, 5, 2,
    3, 4, 5, 6, 2, 3, 4, 5, 2, 3, 4, 5, 6, 2, 3, 4,
    5, 2, 3, 4, 2, 3, 4, 2, 3, 2, 3, 4, 2, 3, 4, 5,
    2, 3, 4, 2, 3, 2, 3, 4, 5, 6, 7, 2, 2, 3, 4, 5,
    6, 2, 3, 4, 2, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 6,
    2, 2, 3, 2, 3, 4, 5, 6, 7, 10, 11, 10, 11, 2, 3, 2,
    2, 3, 4, 2, 3, 2, 3, 4, 2, 3, 4, 5, 2, 3, 4, 5,
    6, 2, 3, 4, 2, 3, 4, 5, 2, 3, 4, 5, 6, 2, 3, 4,
    2, 2, 3, 2, 3, 4, 5, 2, 3, 4, 5, 6, 7, 2, 3, 2,
    3, 4, 5, 6, 7, 10, 11, 10, 11, 2, 3, 4, 2, 3, 4, 2,
    3, 4, 5, 6, 2, 2, 3, 4, 5, 6, 7, 2, 3, 2, 3, 4,
    2, 3, 4, 2, 2, 3, 4, 2, 3, 2, 3, 4, 5, 6, 7, 10,
    11, 10, 11, 2, 3, 4, 5, 6, 2
  ] : List ℕ)[n - 4]?.getD 0

private theorem pp_of_prime_or_half (m : ℕ)
    (h : m.Prime ∨ ((m / 2).Prime ∧ m = 2 * (m / 2))) : PP m := by
  rcases h with h | ⟨hp, he⟩
  · exact Or.inl h
  · exact Or.inr ⟨m / 2, hp, he⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a238268_R1.H1 := by
  intro n hmax hmin
  refine ⟨firstSummand n, n - firstSummand n, pp_of_prime_or_half _ ?_,
    pp_of_prime_or_half _ ?_, ?_⟩
  all_goals interval_cases n <;> decide +kernel
