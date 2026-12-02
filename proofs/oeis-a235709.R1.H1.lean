import OMAReductions.R_oeis_a235709_R1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a235709_R1.H1 := by
  intro p hp hPrime hSeven
  have hOdd : p % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hPrime).mp hd with he | he <;> omega
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = 2 * j + 1 := ⟨p / 2, by omega⟩
  have hlo : 4 ≤ j := by omega
  have hhi : j ≤ 349 := by omega
  interval_cases j <;> norm_num at hPrime
  · exact ⟨2, by norm_num, by decide, by decide, 5, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 4, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 5, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 8, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 7, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 6, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 10, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 15, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 20, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 17, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 12, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 22, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 11, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 8, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 23, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 28, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 21, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 30, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 13, by decide⟩
  · exact ⟨23, by norm_num, by decide, by decide, 1, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 10, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 43, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 25, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 18, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 49, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 32, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 44, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 38, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 12, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 29, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 56, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 22, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 72, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide, 55, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 62, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 66, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 19, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 33, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 24, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 14, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 91, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 87, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide, 88, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 26, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 50, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 71, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 70, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 106, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 56, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 76, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 51, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 23, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 76, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 121, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 130, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 102, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 63, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 18, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 43, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 25, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 83, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 18, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 32, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 45, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 95, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 165, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 132, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 163, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 47, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 131, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 49, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 159, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 120, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 20, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 85, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 168, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 29, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 74, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 36, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 51, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 165, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 171, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 160, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 145, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide, 184, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 53, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 166, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 31, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 121, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 113, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 55, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 232, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 104, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 97, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 141, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 57, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 180, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 243, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 121, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 24, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 131, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 138, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 42, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 140, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 188, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 115, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 282, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 294, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 161, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 61, by decide⟩
  · exact ⟨5, by norm_num, by decide, by decide, 250, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 76, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 44, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 122, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 230, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 176, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 63, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 26, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 169, by decide⟩
  · exact ⟨2, by norm_num, by decide, by decide, 37, by decide⟩
  · exact ⟨3, by norm_num, by decide, by decide, 207, by decide⟩
