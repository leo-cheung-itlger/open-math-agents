import OMAReductions.R_oeis_a254680_R1

/-!
The triangular summand is uniquely recovered from the other two summands.
This reduces each representation count to a filter over two square-root bounds.
The witness table is then checked by kernel reduction.
-/

open OMA.S_oeis_a254680
open Finset

private def tri (a : ℕ) : ℕ := a * (a + 1) / 2

private def base (y z : ℕ) : ℕ := (2 * y) ^ 2 + z * (3 * z + 1) / 2

private def triIndex (s : ℕ) : ℕ := ((8 * s + 1).sqrt - 1) / 2

private theorem triIndex_tri (a : ℕ) : triIndex (tri a) = a := by
  have h := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one a)
  change tri a * 2 = a * (a + 1) at h
  have hsq : 8 * tri a + 1 = (2 * a + 1)^2 := by nlinarith
  unfold triIndex
  rw [hsq, Nat.sqrt_eq']
  omega

private theorem le_tri (a : ℕ) : a ≤ tri a := by
  unfold tri
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  cases a <;> nlinarith

private theorem sq_le_pent (z : ℕ) : z ^ 2 ≤ z * (3 * z + 1) / 2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  nlinarith [Nat.zero_le z, sq_nonneg (z : ℤ)]

private def smallPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range (m.sqrt / 2 + 1)) ×ˢ (range (m.sqrt + 1))).filter
    (fun yz => tri (triIndex (m - base yz.1 yz.2)) + base yz.1 yz.2 = m)

private theorem r_eq (m : ℕ) : r m = (smallPairs m).card := by
  unfold r
  refine card_bij' (fun (p : ℕ × ℕ × ℕ) _ => p.2)
    (fun yz _ => (triIndex (m - base yz.1 yz.2), yz)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ h
    have hs : tri x + base y z = m := by
      simpa only [tri, base, Nat.add_assoc] using (mem_filter.mp h).2
    have hx : triIndex (m - base y z) = x := by
      rw [← hs, Nat.add_sub_cancel, triIndex_tri]
    have hy : 2 * y ≤ m.sqrt := Nat.le_sqrt'.2 (by unfold base at hs; omega)
    have hz : z ≤ m.sqrt := Nat.le_sqrt'.2 ((sq_le_pent z).trans (by unfold base at hs; omega))
    have hylt : y < m.sqrt / 2 + 1 := by omega
    have hzlt : z < m.sqrt + 1 := by omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hylt, mem_range.mpr hzlt⟩,
      by simpa only [hx] using hs⟩
  · rintro ⟨y, z⟩ h
    obtain ⟨bounds, hm⟩ := mem_filter.mp h
    obtain ⟨hyRange, hzRange⟩ := mem_product.mp bounds
    have hyBound := mem_range.mp hyRange
    have hzBound := mem_range.mp hzRange
    let x := triIndex (m - base y z)
    change tri x + base y z = m at hm
    have hx := le_tri x
    have hy := Nat.le_sqrt'.1 (show 2 * y ≤ m.sqrt by omega)
    have hys : y ≤ (2 * y)^2 := by cases y <;> nlinarith
    have hzs : z ≤ z^2 := by cases z <;> nlinarith
    have hz := Nat.le_sqrt'.1 (show z ≤ m.sqrt by omega)
    change (x, y, z) ∈ _
    have hxlt : x < m + 1 := by omega
    have hylt : y < m + 1 := by omega
    have hzlt : z < m + 1 := by omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hxlt, mem_product.mpr
      ⟨mem_range.mpr hylt, mem_range.mpr hzlt⟩⟩,
      by simpa only [tri, base, Nat.add_assoc] using hm⟩
  · rintro ⟨x, y, z⟩ h
    have hs : tri x + base y z = m := by
      simpa only [tri, base, Nat.add_assoc] using (mem_filter.mp h).2
    change (triIndex (m - base y z), y, z) = (x, y, z)
    rw [← hs, Nat.add_sub_cancel, triIndex_tri]
  · intro yz _
    rfl

private def witnesses : List ℕ :=
  [1, 3, 7, 17, 21, 51, 66, 72, 157, 147,
   121, 136, 246, 297, 332, 367, 402, 506, 547, 577,
   677, 796, 892, 731, 926, 1216, 1116, 976, 1181, 1402,
   1556, 1416, 1507, 1496, 2287, 1622, 1977, 2112, 1942, 2131,
   2017, 2882, 2767, 2501, 3162, 3671, 3097, 3187, 3047, 3762,
   3867, 2952, 4356, 4111, 4826, 5112, 5211, 4811, 4686, 5461,
   4917, 5596, 5406, 5372, 6256, 5346, 6267, 5882, 5176, 7166,
   7572, 8657, 7607, 8146, 8137, 9207, 6802, 8976, 8881, 9431,
   8916, 8661, 9046, 9257, 9376, 10307, 10652, 10432, 10806, 11686,
   10377, 10986, 13116, 12427, 13492, 14212, 12941, 13162, 15122, 15676]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a254680_R1.H1 := by
  intro n hn hp
  refine ⟨witnesses.getD (n - 1) 0, ?_, ?_⟩
  · interval_cases n <;> decide
  · rw [r_eq]
    interval_cases n <;> decide +kernel
