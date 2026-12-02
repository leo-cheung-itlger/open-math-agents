import OMAReductions.R_oeis_a185145_R1

-- Block b covers n = 25 * b + 1 through 25 * b + 25 in order.
private def centers : ℕ → List ℕ
  | 0 => [4, 6, 4, 18, 6, 12, 6, 30, 12, 6, 18, 6, 150, 30, 4, 12, 6, 4, 12, 12, 42, 30, 6, 18, 6]
  | 1 => [12, 4, 270, 12, 6, 42, 6, 6, 30, 12, 12, 180, 6, 60, 6, 30, 150, 30, 30, 4, 18, 6, 4, 18, 12]
  | 2 => [42, 6, 150, 30, 12, 60, 4, 6, 18, 4, 462, 180, 1230, 18, 30, 108, 60, 180, 12, 6, 18, 6, 570, 102, 462]
  | 3 => [180, 6, 4, 198, 42, 522, 600, 1050, 42, 12, 12, 4, 60, 432, 18, 12, 60, 30, 60, 6, 12, 150, 60, 30, 6]
  | 4 => [42, 270, 6, 18, 4, 60, 6, 4, 102, 6, 18, 30, 30, 42, 822, 18, 180, 30, 12, 102, 12, 270, 1950, 12, 72]
  | 5 => [18, 180, 180, 42, 18, 30, 420, 1620, 12, 6, 192, 6, 6, 12, 42, 30, 30, 6, 18, 42, 42, 6, 600, 12, 4]
  | 6 => [420, 420, 180, 60, 18, 12, 60, 420, 180, 30, 12, 60, 2310, 270, 4, 180, 30, 600, 12, 6, 192, 6, 240, 12, 6]
  | 7 => [12, 6, 150, 192, 42, 18, 6, 180, 30, 18, 60, 420, 30, 12, 72, 600, 6, 5100, 2088, 12, 18, 570, 600, 18, 108]
  | _ => []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem centers_spec (b : ℕ) (hb : b < 8) (i : Fin 25) :
    let n := 25 * b + i.val + 1
    let s := (centers b).getD i.val 0
    (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases b <;> fin_cases i <;> norm_num [centers, List.getD]

theorem OMA.solution : OMA.R_oeis_a185145_R1.H1 := by
  intro n hhi hlo
  let b := (n - 1) / 25
  let i : Fin 25 := ⟨(n - 1) % 25, by omega⟩
  have hb : b < 8 := by dsimp [b]; omega
  have hn : 25 * b + i.val + 1 = n := by dsimp [b, i]; omega
  exact ⟨(centers b).getD i.val 0, by simpa only [hn] using centers_spec b hb i⟩
