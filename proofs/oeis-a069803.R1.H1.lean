import OMAReductions.R_oeis_a069803_R1

open OMA.S_oeis_a069803 OMA.R_oeis_a069803_R1

private def pal5 (a b c : ℕ) : ℕ := 10001 * a + 1010 * b + 100 * c

private lemma digits_of_length_five (l : List ℕ) (h : l.length = 5) :
    ∃ a b c d e, l = [a, b, c, d, e] := by
  rcases l with _ | ⟨a, l⟩
  · simp at h
  rcases l with _ | ⟨b, l⟩
  · simp at h
  rcases l with _ | ⟨c, l⟩
  · simp at h
  rcases l with _ | ⟨d, l⟩
  · simp at h
  rcases l with _ | ⟨e, l⟩
  · simp at h
  cases l with
  | nil => exact ⟨a, b, c, d, e, rfl⟩
  | cons x xs => simp at h

private lemma pal5_form {p : ℕ} (hlo : 10 ^ 4 ≤ p) (hhi : p < 10 ^ 5)
    (hpal : IsPalindrome p) :
    ∃ a b c : Fin 10, p = pal5 a.val b.val c.val := by
  have hlog : Nat.log 10 p = 4 :=
    (Nat.log_eq_iff (by norm_num : (4 : ℕ) ≠ 0 ∨ 1 < 10 ∧ p ≠ 0)).2 ⟨hlo, hhi⟩
  have hlen : (Nat.digits 10 p).length = 5 := by
    rw [Nat.length_digits 10 p (by decide) (by omega), hlog]
  obtain ⟨a, b, c, d, e, hl⟩ := digits_of_length_five _ hlen
  have hrev : [e, d, c, b, a] = [a, b, c, d, e] := by
    simpa [IsPalindrome, hl] using hpal
  have hea : e = a := (List.cons.inj hrev).1
  have hdb : d = b := (List.cons.inj (List.cons.inj hrev).2).1
  have hdigit (t : ℕ) (ht : t ∈ [a, b, c, d, e]) : t < 10 :=
    Nat.digits_lt_base (by decide : 1 < 10) (hl ▸ ht)
  refine ⟨⟨a, hdigit a (by simp)⟩, ⟨b, hdigit b (by simp)⟩, ⟨c, hdigit c (by simp)⟩, ?_⟩
  change p = pal5 a b c
  calc
    p = Nat.ofDigits 10 [a, b, c, b, a] := by
      simpa only [hl, hea, hdb] using (Nat.ofDigits_digits 10 p).symm
    _ = pal5 a b c := by
      simp [Nat.ofDigits, pal5]
      ring

private def palCode (i : ℕ) : ℕ := 100 * i + 10 * (i / 10 % 10) + i / 100

private lemma palCode_of_digits (a b c : Fin 10) :
    palCode (100 * a.val + 10 * b.val + c.val) = pal5 a.val b.val c.val := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  unfold pal5 palCode
  omega

private lemma palCode_mono {i j : ℕ} (_hi : i < 1000) (hij : i ≤ j) :
    palCode i ≤ palCode j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rfl
  · have hs : i / 10 % 10 < 10 := Nat.mod_lt _ (by decide)
    unfold palCode
    omega

private abbrev Valid (i w : ℕ) : Prop :=
  if w < palCode i then 2 ≤ w ∧ palCode i % w = 0
  else palCode i < w ∧ w.Prime ∧ w < palCode (i + 1) ∧ w < 100000

private lemma smallFactor (i d : ℕ) (hd : 2 ≤ d) (hlt : d < palCode i)
    (hm : palCode i % d = 0) : ∃ w, Valid i w := by
  exact ⟨d, by simp [Valid, hlt, hd, hm]⟩

private lemma tailFactor (a b c : Fin 10) (d : ℕ) (hd : 2 ≤ d) (hd5 : d ≤ 5)
    (ha : 0 < a.val) (hda : d ∣ a.val) (hdb : d ∣ 1010) (hdc : d ∣ 100) :
    ∃ w, Valid (100 * a.val + 10 * b.val + c.val) w := by
  refine smallFactor _ d hd ?_ ?_ <;> rw [palCode_of_digits] <;> unfold pal5
  · omega
  · exact Nat.mod_eq_zero_of_dvd
      ((dvd_mul_of_dvd_right hda 10001).add (dvd_mul_of_dvd_left hdb b.val) |>.add
        (dvd_mul_of_dvd_left hdc c.val))

/- For each candidate, the witness is a proper divisor or a prime strictly
   before the next palindrome. Every witness is checked inside Lean. -/
private lemma row10 (c : Fin 10) : ∃ w, Valid (100 + c.val) w := by
  fin_cases c
  · exact ⟨73, by change Valid 100 73; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 101 3; norm_num [Valid, palCode]⟩
  · exact ⟨101, by change Valid 102 101; norm_num [Valid, palCode]⟩
  · exact ⟨10303, by change Valid 103 10303; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 104 3; norm_num [Valid, palCode]⟩
  · exact ⟨10513, by change Valid 105 10513; norm_num [Valid, palCode]⟩
  · exact ⟨10607, by change Valid 106 10607; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 107 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 108 7; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 109 11; norm_num [Valid, palCode]⟩

private lemma row11 (c : Fin 10) : ∃ w, Valid (110 + c.val) w := by
  fin_cases c
  · exact ⟨7, by change Valid 110 7; norm_num [Valid, palCode]⟩
  · exact ⟨41, by change Valid 111 41; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 112 3; norm_num [Valid, palCode]⟩
  · exact ⟨11317, by change Valid 113 11317; norm_num [Valid, palCode]⟩
  · exact ⟨11423, by change Valid 114 11423; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 115 3; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 116 17; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 117 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 118 3; norm_num [Valid, palCode]⟩
  · exact ⟨43, by change Valid 119 43; norm_num [Valid, palCode]⟩

private lemma row12 (c : Fin 10) : ∃ w, Valid (120 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 120 3; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 121 17; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 122 11; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 123 3; norm_num [Valid, palCode]⟩
  · exact ⟨12433, by change Valid 124 12433; norm_num [Valid, palCode]⟩
  · exact ⟨19, by change Valid 125 19; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 126 3; norm_num [Valid, palCode]⟩
  · exact ⟨12739, by change Valid 127 12739; norm_num [Valid, palCode]⟩
  · exact ⟨12823, by change Valid 128 12823; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 129 3; norm_num [Valid, palCode]⟩

private lemma row13 (c : Fin 10) : ∃ w, Valid (130 + c.val) w := by
  fin_cases c
  · exact ⟨83, by change Valid 130 83; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 131 3; norm_num [Valid, palCode]⟩
  · exact ⟨101, by change Valid 132 101; norm_num [Valid, palCode]⟩
  · exact ⟨13337, by change Valid 133 13337; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 134 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 135 7; norm_num [Valid, palCode]⟩
  · exact ⟨43, by change Valid 136 43; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 137 3; norm_num [Valid, palCode]⟩
  · exact ⟨13841, by change Valid 138 13841; norm_num [Valid, palCode]⟩
  · exact ⟨13933, by change Valid 139 13933; norm_num [Valid, palCode]⟩

private lemma row14 (c : Fin 10) : ∃ w, Valid (140 + c.val) w := by
  fin_cases c
  · exact ⟨19, by change Valid 140 19; norm_num [Valid, palCode]⟩
  · exact ⟨79, by change Valid 141 79; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 142 3; norm_num [Valid, palCode]⟩
  · exact ⟨14347, by change Valid 143 14347; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 144 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 145 3; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 146 11; norm_num [Valid, palCode]⟩
  · exact ⟨14747, by change Valid 147 14747; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 148 3; norm_num [Valid, palCode]⟩
  · exact ⟨67, by change Valid 149 67; norm_num [Valid, palCode]⟩

private lemma row15 (c : Fin 10) : ∃ w, Valid (150 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 150 3; norm_num [Valid, palCode]⟩
  · exact ⟨109, by change Valid 151 109; norm_num [Valid, palCode]⟩
  · exact ⟨101, by change Valid 152 101; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 153 3; norm_num [Valid, palCode]⟩
  · exact ⟨15461, by change Valid 154 15461; norm_num [Valid, palCode]⟩
  · exact ⟨15559, by change Valid 155 15559; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 156 3; norm_num [Valid, palCode]⟩
  · exact ⟨19, by change Valid 157 19; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 158 11; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 159 3; norm_num [Valid, palCode]⟩

private lemma row16 (c : Fin 10) : ∃ w, Valid (160 + c.val) w := by
  fin_cases c
  · exact ⟨16063, by change Valid 160 16063; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 161 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 162 7; norm_num [Valid, palCode]⟩
  · exact ⟨16363, by change Valid 163 16363; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 164 3; norm_num [Valid, palCode]⟩
  · exact ⟨16567, by change Valid 165 16567; norm_num [Valid, palCode]⟩
  · exact ⟨16673, by change Valid 166 16673; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 167 3; norm_num [Valid, palCode]⟩
  · exact ⟨13, by change Valid 168 13; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 169 7; norm_num [Valid, palCode]⟩

private lemma row17 (c : Fin 10) : ∃ w, Valid (170 + c.val) w := by
  fin_cases c
  · exact ⟨43, by change Valid 170 43; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 171 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 172 3; norm_num [Valid, palCode]⟩
  · exact ⟨29, by change Valid 173 29; norm_num [Valid, palCode]⟩
  · exact ⟨17477, by change Valid 174 17477; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 175 3; norm_num [Valid, palCode]⟩
  · exact ⟨41, by change Valid 176 41; norm_num [Valid, palCode]⟩
  · exact ⟨13, by change Valid 177 13; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 178 3; norm_num [Valid, palCode]⟩
  · exact ⟨17977, by change Valid 179 17977; norm_num [Valid, palCode]⟩

private lemma row18 (c : Fin 10) : ∃ w, Valid (180 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 180 3; norm_num [Valid, palCode]⟩
  · exact ⟨18191, by change Valid 181 18191; norm_num [Valid, palCode]⟩
  · exact ⟨101, by change Valid 182 101; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 183 3; norm_num [Valid, palCode]⟩
  · exact ⟨18493, by change Valid 184 18493; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 185 17; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 186 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 187 7; norm_num [Valid, palCode]⟩
  · exact ⟨79, by change Valid 188 79; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 189 3; norm_num [Valid, palCode]⟩

private lemma row19 (c : Fin 10) : ∃ w, Valid (190 + c.val) w := by
  fin_cases c
  · exact ⟨17, by change Valid 190 17; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 191 3; norm_num [Valid, palCode]⟩
  · exact ⟨101, by change Valid 192 101; norm_num [Valid, palCode]⟩
  · exact ⟨19403, by change Valid 193 19403; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 194 3; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 195 11; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 196 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 197 3; norm_num [Valid, palCode]⟩
  · exact ⟨19913, by change Valid 198 19913; norm_num [Valid, palCode]⟩
  · exact ⟨19993, by change Valid 199 19993; norm_num [Valid, palCode]⟩

private lemma row30 (c : Fin 10) : ∃ w, Valid (300 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 300 3; norm_num [Valid, palCode]⟩
  · exact ⟨30109, by change Valid 301 30109; norm_num [Valid, palCode]⟩
  · exact ⟨30211, by change Valid 302 30211; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 303 3; norm_num [Valid, palCode]⟩
  · exact ⟨30427, by change Valid 304 30427; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 305 11; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 306 3; norm_num [Valid, palCode]⟩
  · exact ⟨30707, by change Valid 307 30707; norm_num [Valid, palCode]⟩
  · exact ⟨30809, by change Valid 308 30809; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 309 3; norm_num [Valid, palCode]⟩

private lemma row31 (c : Fin 10) : ∃ w, Valid (310 + c.val) w := by
  fin_cases c
  · exact ⟨31019, by change Valid 310 31019; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 311 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 312 7; norm_num [Valid, palCode]⟩
  · exact ⟨173, by change Valid 313 173; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 314 3; norm_num [Valid, palCode]⟩
  · exact ⟨31517, by change Valid 315 31517; norm_num [Valid, palCode]⟩
  · exact ⟨101, by change Valid 316 101; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 317 3; norm_num [Valid, palCode]⟩
  · exact ⟨29, by change Valid 318 29; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 319 7; norm_num [Valid, palCode]⟩

private lemma row32 (c : Fin 10) : ∃ w, Valid (320 + c.val) w := by
  fin_cases c
  · exact ⟨31, by change Valid 320 31; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 321 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 322 3; norm_num [Valid, palCode]⟩
  · exact ⟨32327, by change Valid 323 32327; norm_num [Valid, palCode]⟩
  · exact ⟨32429, by change Valid 324 32429; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 325 3; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 326 17; norm_num [Valid, palCode]⟩
  · exact ⟨43, by change Valid 327 43; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 328 3; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 329 11; norm_num [Valid, palCode]⟩

private lemma row33 (c : Fin 10) : ∃ w, Valid (330 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 330 3; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 331 17; norm_num [Valid, palCode]⟩
  · exact ⟨167, by change Valid 332 167; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 333 3; norm_num [Valid, palCode]⟩
  · exact ⟨67, by change Valid 334 67; norm_num [Valid, palCode]⟩
  · exact ⟨33547, by change Valid 335 33547; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 336 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 337 7; norm_num [Valid, palCode]⟩
  · exact ⟨23, by change Valid 338 23; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 339 3; norm_num [Valid, palCode]⟩

private lemma row34 (c : Fin 10) : ∃ w, Valid (340 + c.val) w := by
  fin_cases c
  · exact ⟨59, by change Valid 340 59; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 341 3; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 342 11; norm_num [Valid, palCode]⟩
  · exact ⟨61, by change Valid 343 61; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 344 3; norm_num [Valid, palCode]⟩
  · exact ⟨34549, by change Valid 345 34549; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 346 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 347 3; norm_num [Valid, palCode]⟩
  · exact ⟨34847, by change Valid 348 34847; norm_num [Valid, palCode]⟩
  · exact ⟨83, by change Valid 349 83; norm_num [Valid, palCode]⟩

private lemma row35 (c : Fin 10) : ∃ w, Valid (350 + c.val) w := by
  fin_cases c
  · exact ⟨35059, by change Valid 350 35059; norm_num [Valid, palCode]⟩
  · exact ⟨35159, by change Valid 351 35159; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 352 3; norm_num [Valid, palCode]⟩
  · exact ⟨35363, by change Valid 353 35363; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 354 11; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 355 3; norm_num [Valid, palCode]⟩
  · exact ⟨101, by change Valid 356 101; norm_num [Valid, palCode]⟩
  · exact ⟨35759, by change Valid 357 35759; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 358 3; norm_num [Valid, palCode]⟩
  · exact ⟨157, by change Valid 359 157; norm_num [Valid, palCode]⟩

private lemma row36 (c : Fin 10) : ∃ w, Valid (360 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 360 3; norm_num [Valid, palCode]⟩
  · exact ⟨29, by change Valid 361 29; norm_num [Valid, palCode]⟩
  · exact ⟨36269, by change Valid 362 36269; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 363 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 364 7; norm_num [Valid, palCode]⟩
  · exact ⟨36571, by change Valid 365 36571; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 366 3; norm_num [Valid, palCode]⟩
  · exact ⟨97, by change Valid 367 97; norm_num [Valid, palCode]⟩
  · exact ⟨191, by change Valid 368 191; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 369 3; norm_num [Valid, palCode]⟩

private lemma row37 (c : Fin 10) : ∃ w, Valid (370 + c.val) w := by
  fin_cases c
  · exact ⟨131, by change Valid 370 131; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 371 3; norm_num [Valid, palCode]⟩
  · exact ⟨37277, by change Valid 372 37277; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 373 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 374 3; norm_num [Valid, palCode]⟩
  · exact ⟨37579, by change Valid 375 37579; norm_num [Valid, palCode]⟩
  · exact ⟨101, by change Valid 376 101; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 377 3; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 378 11; norm_num [Valid, palCode]⟩
  · exact ⟨13, by change Valid 379 13; norm_num [Valid, palCode]⟩

private lemma row38 (c : Fin 10) : ∃ w, Valid (380 + c.val) w := by
  fin_cases c
  · exact ⟨38113, by change Valid 380 38113; norm_num [Valid, palCode]⟩
  · exact ⟨38189, by change Valid 381 38189; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 382 3; norm_num [Valid, palCode]⟩
  · exact ⟨131, by change Valid 383 131; norm_num [Valid, palCode]⟩
  · exact ⟨29, by change Valid 384 29; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 385 3; norm_num [Valid, palCode]⟩
  · exact ⟨101, by change Valid 386 101; norm_num [Valid, palCode]⟩
  · exact ⟨38791, by change Valid 387 38791; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 388 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 389 7; norm_num [Valid, palCode]⟩

private lemma row39 (c : Fin 10) : ∃ w, Valid (390 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 390 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 391 7; norm_num [Valid, palCode]⟩
  · exact ⟨39301, by change Valid 392 39301; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 393 3; norm_num [Valid, palCode]⟩
  · exact ⟨73, by change Valid 394 73; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 395 17; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 396 3; norm_num [Valid, palCode]⟩
  · exact ⟨13, by change Valid 397 13; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 398 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 399 3; norm_num [Valid, palCode]⟩

private lemma row70 (c : Fin 10) : ∃ w, Valid (700 + c.val) w := by
  fin_cases c
  · exact ⟨7, by change Valid 700 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 701 3; norm_num [Valid, palCode]⟩
  · exact ⟨70223, by change Valid 702 70223; norm_num [Valid, palCode]⟩
  · exact ⟨167, by change Valid 703 167; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 704 3; norm_num [Valid, palCode]⟩
  · exact ⟨70529, by change Valid 705 70529; norm_num [Valid, palCode]⟩
  · exact ⟨70619, by change Valid 706 70619; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 707 3; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 708 11; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 709 17; norm_num [Valid, palCode]⟩

private lemma row71 (c : Fin 10) : ∃ w, Valid (710 + c.val) w := by
  fin_cases c
  · exact ⟨47, by change Valid 710 47; norm_num [Valid, palCode]⟩
  · exact ⟨19, by change Valid 711 19; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 712 3; norm_num [Valid, palCode]⟩
  · exact ⟨71327, by change Valid 713 71327; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 714 17; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 715 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 716 7; norm_num [Valid, palCode]⟩
  · exact ⟨29, by change Valid 717 29; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 718 3; norm_num [Valid, palCode]⟩
  · exact ⟨71933, by change Valid 719 71933; norm_num [Valid, palCode]⟩

private lemma row72 (c : Fin 10) : ∃ w, Valid (720 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 720 3; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 721 11; norm_num [Valid, palCode]⟩
  · exact ⟨72229, by change Valid 722 72229; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 723 3; norm_num [Valid, palCode]⟩
  · exact ⟨23, by change Valid 724 23; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 725 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 726 3; norm_num [Valid, palCode]⟩
  · exact ⟨72733, by change Valid 727 72733; norm_num [Valid, palCode]⟩
  · exact ⟨19, by change Valid 728 19; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 729 3; norm_num [Valid, palCode]⟩

private lemma row73 (c : Fin 10) : ∃ w, Valid (730 + c.val) w := by
  fin_cases c
  · exact ⟨73039, by change Valid 730 73039; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 731 3; norm_num [Valid, palCode]⟩
  · exact ⟨73243, by change Valid 732 73243; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 733 11; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 734 3; norm_num [Valid, palCode]⟩
  · exact ⟨151, by change Valid 735 151; norm_num [Valid, palCode]⟩
  · exact ⟨73643, by change Valid 736 73643; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 737 3; norm_num [Valid, palCode]⟩
  · exact ⟨47, by change Valid 738 47; norm_num [Valid, palCode]⟩
  · exact ⟨107, by change Valid 739 107; norm_num [Valid, palCode]⟩

private lemma row74 (c : Fin 10) : ∃ w, Valid (740 + c.val) w := by
  fin_cases c
  · exact ⟨74051, by change Valid 740 74051; norm_num [Valid, palCode]⟩
  · exact ⟨53, by change Valid 741 53; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 742 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 743 7; norm_num [Valid, palCode]⟩
  · exact ⟨109, by change Valid 744 109; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 745 3; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 746 17; norm_num [Valid, palCode]⟩
  · exact ⟨74759, by change Valid 747 74759; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 748 3; norm_num [Valid, palCode]⟩
  · exact ⟨149, by change Valid 749 149; norm_num [Valid, palCode]⟩

private lemma row75 (c : Fin 10) : ∃ w, Valid (750 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 750 3; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 751 17; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 752 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 753 3; norm_num [Valid, palCode]⟩
  · exact ⟨61, by change Valid 754 61; norm_num [Valid, palCode]⟩
  · exact ⟨75571, by change Valid 755 75571; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 756 3; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 757 11; norm_num [Valid, palCode]⟩
  · exact ⟨31, by change Valid 758 31; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 759 3; norm_num [Valid, palCode]⟩

private lemma row76 (c : Fin 10) : ∃ w, Valid (760 + c.val) w := by
  fin_cases c
  · exact ⟨29, by change Valid 760 29; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 761 3; norm_num [Valid, palCode]⟩
  · exact ⟨53, by change Valid 762 53; norm_num [Valid, palCode]⟩
  · exact ⟨76369, by change Valid 763 76369; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 764 3; norm_num [Valid, palCode]⟩
  · exact ⟨23, by change Valid 765 23; norm_num [Valid, palCode]⟩
  · exact ⟨76673, by change Valid 766 76673; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 767 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 768 7; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 769 11; norm_num [Valid, palCode]⟩

private lemma row77 (c : Fin 10) : ∃ w, Valid (770 + c.val) w := by
  fin_cases c
  · exact ⟨7, by change Valid 770 7; norm_num [Valid, palCode]⟩
  · exact ⟨71, by change Valid 771 71; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 772 3; norm_num [Valid, palCode]⟩
  · exact ⟨77383, by change Valid 773 77383; norm_num [Valid, palCode]⟩
  · exact ⟨77479, by change Valid 774 77479; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 775 3; norm_num [Valid, palCode]⟩
  · exact ⟨173, by change Valid 776 173; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 777 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 778 3; norm_num [Valid, palCode]⟩
  · exact ⟨77983, by change Valid 779 77983; norm_num [Valid, palCode]⟩

private lemma row78 (c : Fin 10) : ∃ w, Valid (780 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 780 3; norm_num [Valid, palCode]⟩
  · exact ⟨41, by change Valid 781 41; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 782 11; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 783 3; norm_num [Valid, palCode]⟩
  · exact ⟨78497, by change Valid 784 78497; norm_num [Valid, palCode]⟩
  · exact ⟨89, by change Valid 785 89; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 786 3; norm_num [Valid, palCode]⟩
  · exact ⟨78791, by change Valid 787 78791; norm_num [Valid, palCode]⟩
  · exact ⟨78889, by change Valid 788 78889; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 789 3; norm_num [Valid, palCode]⟩

private lemma row79 (c : Fin 10) : ∃ w, Valid (790 + c.val) w := by
  fin_cases c
  · exact ⟨19, by change Valid 790 19; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 791 3; norm_num [Valid, palCode]⟩
  · exact ⟨179, by change Valid 792 179; norm_num [Valid, palCode]⟩
  · exact ⟨79399, by change Valid 793 79399; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 794 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 795 7; norm_num [Valid, palCode]⟩
  · exact ⟨79699, by change Valid 796 79699; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 797 3; norm_num [Valid, palCode]⟩
  · exact ⟨109, by change Valid 798 109; norm_num [Valid, palCode]⟩
  · exact ⟨79999, by change Valid 799 79999; norm_num [Valid, palCode]⟩

private lemma row90 (c : Fin 10) : ∃ w, Valid (900 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 900 3; norm_num [Valid, palCode]⟩
  · exact ⟨251, by change Valid 901 251; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 902 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 903 3; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 904 11; norm_num [Valid, palCode]⟩
  · exact ⟨29, by change Valid 905 29; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 906 3; norm_num [Valid, palCode]⟩
  · exact ⟨90731, by change Valid 907 90731; norm_num [Valid, palCode]⟩
  · exact ⟨71, by change Valid 908 71; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 909 3; norm_num [Valid, palCode]⟩

private lemma row91 (c : Fin 10) : ∃ w, Valid (910 + c.val) w := by
  fin_cases c
  · exact ⟨91033, by change Valid 910 91033; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 911 3; norm_num [Valid, palCode]⟩
  · exact ⟨19, by change Valid 912 19; norm_num [Valid, palCode]⟩
  · exact ⟨53, by change Valid 913 53; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 914 3; norm_num [Valid, palCode]⟩
  · exact ⟨71, by change Valid 915 71; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 916 11; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 917 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 918 7; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 919 17; norm_num [Valid, palCode]⟩

private lemma row92 (c : Fin 10) : ∃ w, Valid (920 + c.val) w := by
  fin_cases c
  · exact ⟨7, by change Valid 920 7; norm_num [Valid, palCode]⟩
  · exact ⟨181, by change Valid 921 181; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 922 3; norm_num [Valid, palCode]⟩
  · exact ⟨127, by change Valid 923 127; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 924 17; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 925 3; norm_num [Valid, palCode]⟩
  · exact ⟨211, by change Valid 926 211; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 927 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 928 3; norm_num [Valid, palCode]⟩
  · exact ⟨19, by change Valid 929 19; norm_num [Valid, palCode]⟩

private lemma row93 (c : Fin 10) : ∃ w, Valid (930 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 930 3; norm_num [Valid, palCode]⟩
  · exact ⟨93151, by change Valid 931 93151; norm_num [Valid, palCode]⟩
  · exact ⟨93241, by change Valid 932 93241; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 933 3; norm_num [Valid, palCode]⟩
  · exact ⟨41, by change Valid 934 41; norm_num [Valid, palCode]⟩
  · exact ⟨89, by change Valid 935 89; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 936 3; norm_num [Valid, palCode]⟩
  · exact ⟨93761, by change Valid 937 93761; norm_num [Valid, palCode]⟩
  · exact ⟨107, by change Valid 938 107; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 939 3; norm_num [Valid, palCode]⟩

private lemma row94 (c : Fin 10) : ∃ w, Valid (940 + c.val) w := by
  fin_cases c
  · exact ⟨94057, by change Valid 940 94057; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 941 3; norm_num [Valid, palCode]⟩
  · exact ⟨307, by change Valid 942 307; norm_num [Valid, palCode]⟩
  · exact ⟨94351, by change Valid 943 94351; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 944 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 945 7; norm_num [Valid, palCode]⟩
  · exact ⟨94651, by change Valid 946 94651; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 947 3; norm_num [Valid, palCode]⟩
  · exact ⟨94873, by change Valid 948 94873; norm_num [Valid, palCode]⟩
  · exact ⟨94951, by change Valid 949 94951; norm_num [Valid, palCode]⟩

private lemma row95 (c : Fin 10) : ∃ w, Valid (950 + c.val) w := by
  fin_cases c
  · exact ⟨23, by change Valid 950 23; norm_num [Valid, palCode]⟩
  · exact ⟨43, by change Valid 951 43; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 952 3; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 953 11; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 954 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 955 3; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 956 17; norm_num [Valid, palCode]⟩
  · exact ⟨31, by change Valid 957 31; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 958 3; norm_num [Valid, palCode]⟩
  · exact ⟨95971, by change Valid 959 95971; norm_num [Valid, palCode]⟩

private lemma row96 (c : Fin 10) : ∃ w, Valid (960 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 960 3; norm_num [Valid, palCode]⟩
  · exact ⟨17, by change Valid 961 17; norm_num [Valid, palCode]⟩
  · exact ⟨96281, by change Valid 962 96281; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 963 3; norm_num [Valid, palCode]⟩
  · exact ⟨96479, by change Valid 964 96479; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 965 11; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 966 3; norm_num [Valid, palCode]⟩
  · exact ⟨96779, by change Valid 967 96779; norm_num [Valid, palCode]⟩
  · exact ⟨157, by change Valid 968 157; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 969 3; norm_num [Valid, palCode]⟩

private lemma row97 (c : Fin 10) : ∃ w, Valid (970 + c.val) w := by
  fin_cases c
  · exact ⟨193, by change Valid 970 193; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 971 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 972 7; norm_num [Valid, palCode]⟩
  · exact ⟨97381, by change Valid 973 97381; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 974 3; norm_num [Valid, palCode]⟩
  · exact ⟨97583, by change Valid 975 97583; norm_num [Valid, palCode]⟩
  · exact ⟨19, by change Valid 976 19; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 977 3; norm_num [Valid, palCode]⟩
  · exact ⟨97883, by change Valid 978 97883; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 979 7; norm_num [Valid, palCode]⟩

private lemma row98 (c : Fin 10) : ∃ w, Valid (980 + c.val) w := by
  fin_cases c
  · exact ⟨47, by change Valid 980 47; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 981 7; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 982 3; norm_num [Valid, palCode]⟩
  · exact ⟨98407, by change Valid 983 98407; norm_num [Valid, palCode]⟩
  · exact ⟨149, by change Valid 984 149; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 985 3; norm_num [Valid, palCode]⟩
  · exact ⟨98711, by change Valid 986 98711; norm_num [Valid, palCode]⟩
  · exact ⟨223, by change Valid 987 223; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 988 3; norm_num [Valid, palCode]⟩
  · exact ⟨11, by change Valid 989 11; norm_num [Valid, palCode]⟩

private lemma row99 (c : Fin 10) : ∃ w, Valid (990 + c.val) w := by
  fin_cases c
  · exact ⟨3, by change Valid 990 3; norm_num [Valid, palCode]⟩
  · exact ⟨19, by change Valid 991 19; norm_num [Valid, palCode]⟩
  · exact ⟨109, by change Valid 992 109; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 993 3; norm_num [Valid, palCode]⟩
  · exact ⟨29, by change Valid 994 29; norm_num [Valid, palCode]⟩
  · exact ⟨137, by change Valid 995 137; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 996 3; norm_num [Valid, palCode]⟩
  · exact ⟨7, by change Valid 997 7; norm_num [Valid, palCode]⟩
  · exact ⟨283, by change Valid 998 283; norm_num [Valid, palCode]⟩
  · exact ⟨3, by change Valid 999 3; norm_num [Valid, palCode]⟩

private lemma checked (a b c : Fin 10) (ha : 0 < a.val) :
    ∃ w, Valid (100 * a.val + 10 * b.val + c.val) w := by
  fin_cases a
  · simp at ha
  · fin_cases b
    · exact row10 c
    · exact row11 c
    · exact row12 c
    · exact row13 c
    · exact row14 c
    · exact row15 c
    · exact row16 c
    · exact row17 c
    · exact row18 c
    · exact row19 c
  · exact tailFactor _ b c 2 (by decide) (by decide) ha (by decide) (by decide) (by decide)
  · fin_cases b
    · exact row30 c
    · exact row31 c
    · exact row32 c
    · exact row33 c
    · exact row34 c
    · exact row35 c
    · exact row36 c
    · exact row37 c
    · exact row38 c
    · exact row39 c
  · exact tailFactor _ b c 2 (by decide) (by decide) ha (by decide) (by decide) (by decide)
  · exact tailFactor _ b c 5 (by decide) (by decide) ha (by decide) (by decide) (by decide)
  · exact tailFactor _ b c 2 (by decide) (by decide) ha (by decide) (by decide) (by decide)
  · fin_cases b
    · exact row70 c
    · exact row71 c
    · exact row72 c
    · exact row73 c
    · exact row74 c
    · exact row75 c
    · exact row76 c
    · exact row77 c
    · exact row78 c
    · exact row79 c
  · exact tailFactor _ b c 2 (by decide) (by decide) ha (by decide) (by decide) (by decide)
  · fin_cases b
    · exact row90 c
    · exact row91 c
    · exact row92 c
    · exact row93 c
    · exact row94 c
    · exact row95 c
    · exact row96 c
    · exact row97 c
    · exact row98 c
    · exact row99 c

theorem OMA.solution : OMA.R_oeis_a069803_R1.H1 := by
  intro p q hlo hhi hp hpal hnext hqpal
  obtain ⟨a, b, c, hpalp⟩ := pal5_form hlo hhi hpal
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have ha0 : 0 < a.val := by unfold pal5 at hpalp; omega
  let i := 100 * a.val + 10 * b.val + c.val
  have hi : i < 1000 := by dsimp [i]; omega
  have hpcode : p = palCode i := hpalp.trans (palCode_of_digits a b c).symm
  obtain ⟨w, hv⟩ : ∃ w, Valid i w := checked a b c ha0
  have hpq := hnext.2.1
  by_cases hw : w < palCode i
  · simp only [Valid, if_pos hw] at hv
    obtain ⟨hd, hpmod⟩ : 2 ≤ w ∧ p % w = 0 := by simpa only [hpcode] using hv
    have hdvd : w ∣ p := Nat.dvd_of_mod_eq_zero hpmod
    rcases hp.eq_one_or_self_of_dvd w hdvd with h | h <;> omega
  · obtain ⟨hwlo, hwprime, hwnext, hwhi⟩ :
        palCode i < w ∧ w.Prime ∧ w < palCode (i + 1) ∧ w < 100000 := by
      simpa [Valid, hw] using hv
    have hqw : q ≤ w := by
      by_contra! hn
      exact hnext.2.2 w (hpcode ▸ hwlo) hn hwprime
    obtain ⟨e, f, g, hpalq⟩ := pal5_form (by omega : 10 ^ 4 ≤ q) (by omega : q < 10 ^ 5) hqpal
    have he := e.isLt
    have hf := f.isLt
    have hg := g.isLt
    let j := 100 * e.val + 10 * f.val + g.val
    have hj : j < 1000 := by dsimp [j]; omega
    have hqcode : q = palCode j := hpalq.trans (palCode_of_digits e f g).symm
    have hij : i < j := by
      by_contra! hn
      have := palCode_mono hj hn
      omega
    have := palCode_mono (show i + 1 < 1000 by omega) (show i + 1 ≤ j by omega)
    omega
