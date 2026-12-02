import OMAReductions.R_oeis_a303934_R1
import Mathlib.Data.Nat.Squarefree

-- The pairs are exponents for the squarefree part 2 ^ k + 5 ^ m.
private def exponents : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (1, 1), (2, 0), (3, 1), (4, 0),
   (4, 1), (2, 2), (3, 2), (5, 1), (5, 2), (1, 3)]

private theorem exponents_squarefree (j : Fin 12) :
    let km := exponents.getD j.val (0, 0)
    Squarefree (2 ^ km.1 + 5 ^ km.2 : ℕ) := by
  fin_cases j <;> decide +kernel

-- Block b records the exponent-pair index for n = 23 * b + 2 through 23 * b + 24.
private def choices : ℕ → List ℕ
  | 0 => [0, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 3, 2, 1, 1, 2, 2, 1, 3, 1, 1, 2]
  | 1 => [1, 3, 2, 1, 3, 2, 1, 1, 2, 2, 1, 3, 1, 1, 2, 2, 1, 3, 1, 3, 2, 1, 3]
  | 2 => [2, 9, 1, 3, 1, 1, 2, 1, 1, 2, 1, 3, 2, 4, 5, 4, 6, 1, 3, 1, 3, 2, 1]
  | 3 => [1, 2, 2, 5, 4, 1, 1, 2, 2, 1, 3, 2, 1, 3, 1, 3, 2, 1, 3, 2, 1, 1, 2]
  | 4 => [2, 5, 4, 1, 1, 2, 1, 1, 2, 2, 5, 4, 4, 1, 3, 2, 6, 7, 4, 1, 3, 1, 1]
  | 5 => [2, 1, 3, 2, 1, 1, 2, 2, 5, 4, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 1, 2, 2]
  | 6 => [1, 3, 1, 1, 2, 2, 6, 4, 1, 3, 2, 6, 6, 4, 9, 1, 3, 1, 1, 2, 1, 3, 2]
  | 7 => [4, 5, 4, 6, 1, 3, 2, 1, 3, 2, 7, 5, 1, 1, 2, 1, 3, 2, 1, 3, 2, 6, 1]
  | 8 => [3, 2, 1, 3, 2, 1, 3, 1, 3, 2, 1, 3, 2, 11, 1, 3, 1, 3, 2, 4, 1, 3, 2]
  | 9 => [5, 9, 1, 1, 2, 2, 6, 4, 1, 1, 2, 2, 1, 3, 1, 3, 2, 1, 3, 2, 9, 1, 3]
  | 10 => [1, 1, 2, 1, 3, 2, 4, 5, 4, 1, 3, 2, 6, 1, 3, 1, 3, 2, 4, 1, 3, 1, 3]
  | 11 => [2, 1, 3, 2, 10, 5, 4, 1, 1, 2, 2, 7, 4, 4, 5, 5, 6, 1, 3, 2, 1, 3, 2]
  | 12 => [8, 5, 1, 3, 2, 1, 3, 2, 1, 1, 2, 2, 1, 3, 2, 5, 5, 1, 3, 2, 1, 3, 2]
  | _ => []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem choices_spec (b : ℕ) (hb : b < 13) (i : Fin 23) :
    let n := 23 * b + i.val + 2
    let j := (choices b).getD i.val 0
    let km := exponents.getD j (0, 0)
    let s : ℕ := 2 ^ km.1 + 5 ^ km.2
    j < 12 ∧ (2 * n - s).Prime ∧ 2 * n = (2 * n - s) + s := by
  interval_cases b <;> fin_cases i <;> norm_num [choices, exponents, List.getD]

theorem OMA.solution : OMA.R_oeis_a303934_R1.H1 := by
  intro n hhi hlo
  let b := (n - 2) / 23
  let i : Fin 23 := ⟨(n - 2) % 23, by omega⟩
  let j := (choices b).getD i.val 0
  let km := exponents.getD j (0, 0)
  have hb : b < 13 := by dsimp [b]; omega
  have hn : 23 * b + i.val + 2 = n := by dsimp [b, i]; omega
  have hw : j < 12 ∧ (2 * n - (2 ^ km.1 + 5 ^ km.2)).Prime ∧
      2 * n = (2 * n - (2 ^ km.1 + 5 ^ km.2)) + (2 ^ km.1 + 5 ^ km.2) := by
    simpa only [hn] using choices_spec b hb i
  obtain ⟨hj, hp, he⟩ := hw
  exact ⟨2 * n - (2 ^ km.1 + 5 ^ km.2), km.1, km.2, hp,
    exponents_squarefree ⟨j, hj⟩, by simpa only [Nat.add_assoc] using he⟩
