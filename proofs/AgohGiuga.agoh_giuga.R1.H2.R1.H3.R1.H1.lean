import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1

/-! Combine the Korselt and Giuga divisibility conditions for each prime factor. -/

-- Credit: @leo-cheung-itlger

open Finset

private theorem pred_dvd_quotient_pred {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpn : p ∣ n) (h : p - 1 ∣ n - 1) :
    p - 1 ∣ n / p - 1 := by
  have hq : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have hsplit : n - 1 = (p - 1) * (n / p) + (n / p - 1) := by
    have he := congrArg (fun t : ℕ => t * (n / p)) (Nat.sub_add_cancel hp.one_le)
    simp only [Nat.add_mul, one_mul, Nat.mul_div_cancel' hpn] at he
    omega
  rw [hsplit] at h
  exact (Nat.dvd_add_right (dvd_mul_right (p - 1) (n / p))).mp h

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1.H1 := by
  intro exclude n hc hs hk hg
  obtain ⟨hn, hnp⟩ : 1 < n ∧ ¬ n.Prime := hc
  have hpos : 0 < n := by omega
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hcard : 3 ≤ n.primeFactors.card := by
    by_contra! hlt
    have cases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
        n.primeFactors.card = 2 := by omega
    rcases cases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hf⟩ := Finset.card_eq_one.mp h1
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hf]; simp)
      rw [hf, Finset.prod_singleton] at hprod
      exact hnp (hprod ▸ hp)
    · obtain ⟨p, q, hpq, hf⟩ := Finset.card_eq_two.mp h2
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hf]; simp)
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hf]; simp)
      have hnEq : n = p * q := by simpa [hf, hpq] using hprod.symm
      have left : p - 1 ∣ q - 1 := by
        have hd := pred_dvd_quotient_pred hpos hp
          (show p ∣ n from hnEq ▸ dvd_mul_right p q) (hk p (by rw [hf]; simp))
        simpa [hnEq, Nat.mul_comm p q, hp.pos] using hd
      have right : q - 1 ∣ p - 1 := by
        have hd := pred_dvd_quotient_pred hpos hq
          (show q ∣ n from hnEq ▸ dvd_mul_left q p) (hk q (by rw [hf]; simp))
        simpa [hnEq, hq.pos] using hd
      have hEq := Nat.dvd_antisymm left right
      have := hp.two_le
      have := hq.two_le
      exact hpq (by omega)
  have hodd : Odd n := by
    obtain ⟨p, hpF, hp2⟩ : ∃ p ∈ n.primeFactors, p ≠ 2 := by
      by_contra! hnots
      have hsub : n.primeFactors ⊆ {2} := fun p hp => by simp [hnots p hp]
      have hle := Finset.card_le_card hsub
      simp at hle
      omega
    have hp := Nat.prime_of_mem_primeFactors hpF
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
    have htwo : 2 ∣ p - 1 := ⟨j, by omega⟩
    obtain ⟨i, hi⟩ := htwo.trans (hk p hpF)
    exact ⟨i, by omega⟩
  apply exclude n hodd hs hcard
  intro p hpF
  obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hpF
  have hcopp : p.Coprime (p - 1) := by
    have h : (p - 1).Coprime (p - (p - 1)) := by
      rw [show p - (p - 1) = 1 by have := hp.one_le; omega]
      simp
    exact ((Nat.coprime_sub_self_right (Nat.sub_le p 1)).mp h).symm
  exact hcopp.mul_dvd_of_dvd_of_dvd (hg p hpF) (pred_dvd_quotient_pred hpos hp hpn (hk p hpF))
