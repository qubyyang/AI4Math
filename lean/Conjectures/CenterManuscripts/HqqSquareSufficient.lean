import Mathlib

private theorem hqq_odd_square_mod_eight (u : ℕ) (hu : ¬ 2 ∣ u) :
    u ^ 2 % 8 = 1 := by
  have h2 : u % 2 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hu
    omega
  have hrem : (u % 8) % 2 = 1 := by omega
  have hlt : u % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [Nat.pow_mod]
  generalize u % 8 = i at hrem hlt ⊢
  interval_cases i <;> (first | rfl | norm_num at hrem)

private theorem hqq_residue {A B j k v w : ℕ}
    (h : A + B = w ^ 2) (hB : B = k * v ^ 2)
    (hcop : Nat.Coprime A (w ^ 2)) (hj : j ∣ A)
    (p : ℕ) (hp : p.Prime) (hpj : p ∣ j) : IsSquare (k : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hpA := hpj.trans hj
  have hA0 : (A : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff A p).2 hpA
  have heN : A + k * v ^ 2 = w ^ 2 := by rw [← hB]; exact h
  have he := congrArg (fun n : ℕ => (n : ZMod p)) heN
  have he' : (k : ZMod p) * (v : ZMod p)^2 = (w : ZMod p)^2 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hA0, zero_add] using he
  have hw0 : (w : ZMod p) ≠ 0 := by
    intro hw
    have hpw := (ZMod.natCast_eq_zero_iff w p).1 hw
    have hpw2 : p ∣ w ^ 2 := by
      rw [pow_two]
      exact hpw.trans (dvd_mul_right w w)
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpA hpw2) hcop
  have hv0 : (v : ZMod p) ≠ 0 := by
    intro hv
    apply hw0
    have hz : (w : ZMod p)^2 = 0 := by simpa [hv] using he'.symm
    exact sq_eq_zero_iff.mp hz
  refine ⟨(w : ZMod p) / (v : ZMod p), ?_⟩
  calc
    (k : ZMod p) = (w : ZMod p)^2 / (v : ZMod p)^2 :=
      (eq_div_iff (pow_ne_zero _ hv0)).2 he'
    _ = _ := by rw [← div_pow, pow_two]

private theorem hqq_from_point (j m : ℕ) (a c : ℚ) (hc : c = (j : ℚ) * a ^ 2)
    (hp : ∃ r y : ℚ, y ≠ 0 ∧
      (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - ((j * m : ℕ) : ℚ) ^ 2 * x)) :
    ∃ s u : ℚ, s ^ 4 - c ^ 2 = (m : ℚ) * u ^ 2 := by
  obtain ⟨r, y, hy0, hy⟩ := hp
  let x : ℚ := (j : ℚ) * r ^ 2
  let d : ℚ := (j : ℚ) * (m : ℚ)
  have hy' : y ^ 2 = x ^ 3 - d ^ 2 * x := by
    simpa only [x, d, Nat.cast_mul] using hy
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero _ hy0
  have hr : r ≠ 0 := by
    intro hr
    exact hy2 (by simpa [x, hr] using hy')
  have hxd : x - d ≠ 0 := by
    intro hz
    have he : x = d := sub_eq_zero.mp hz
    apply hy2
    rw [hy', he]
    ring
  let S : ℚ := y / ((x - d) * r)
  have hyfact : y ^ 2 = (j : ℚ) * r ^ 2 * (x + d) * (x - d) := by
    calc
      y ^ 2 = x ^ 3 - d ^ 2 * x := hy'
      _ = x * (x + d) * (x - d) := by ring
      _ = _ := rfl
  have hS : S ^ 2 = (j : ℚ) * (x + d) / (x - d) := by
    dsimp only [S]
    rw [div_pow]
    apply (div_eq_div_iff (pow_ne_zero _ (mul_ne_zero hxd hr)) hxd).2
    rw [hyfact]
    ring
  refine ⟨S * a, a ^ 2 * (2 * (j : ℚ)^2 * r / (x - d)), ?_⟩
  calc
    (S * a)^4 - c^2 = a^4 * ((S^2)^2 - (j : ℚ)^2) := by rw [hc]; ring
    _ = _ := by
      rw [hS]
      field_simp [hxd]
      dsimp [x, d]
      ring

theorem Conjectures.CenterManuscripts.HqqSquareSufficient : (by
  classical
  exact let pt := fun (d j : ℕ) => ∃ r y : ℚ, y ≠ 0 ∧ (let x := (j:ℚ)*r^2; y^2=x^3-(d:ℚ)^2*x); let ok := fun (j k : ℕ) => 0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8=7 ∧ k % 8=1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)); let test := fun c : ℚ => ∃ s t z : ℚ, (1-c)*(s^4-c^2)*(t^4-c^2)=z^2; (∀ j k : ℕ, ok j k → ∃ n : ℕ, 0 < n ∧ Squarefree n ∧ n % 8=5 ∧ j ∣ n ∧ Nat.Coprime n k ∧ pt n j ∧ pt (n*k) j) → (∀ c : ℚ, 0 < c → c < 1 → IsSquare c.den → 3 ≤ padicValRat 2 c → (∃ j : ℕ, Squarefree j ∧ j % 8=7 ∧ ∃ r : ℚ, c=(j:ℚ)*r^2) → test c)) := by
  classical
  dsimp only
  intro H c hc0 hc1 hsq hval hclass
  obtain ⟨j, hjs, hj8, r, hr⟩ := hclass
  obtain ⟨w, hw⟩ := hsq
  let A := c.num.natAbs
  let D := c.den
  have hD : D = w ^ 2 := by simpa only [pow_two] using hw
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_ne_zero
  have hnum : (A : ℤ) = c.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hc0).le
  have hfrac : (A : ℚ) / (D : ℚ) = c := by
    simpa only [← hnum, Int.cast_natCast] using c.num_div_den
  have hcross : (A : ℚ) = c * (D : ℚ) := (div_eq_iff hD0).mp hfrac
  have hA0 : A ≠ 0 := by
    intro hz
    have : c = 0 := by simpa [hz] using hfrac.symm
    exact hc0.ne' this
  have hAD : A < D := by
    have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr c.den_pos
    exact_mod_cast (show (A : ℚ) < (D : ℚ) by
      rw [hcross]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hc1 hDpos)
  have hcop : Nat.Coprime A D := c.reduced
  have hA8d : 8 ∣ A := by
    have hv : (3 : ℤ) ≤ (multiplicity 2 A : ℤ) := by
      change (3 : ℤ) ≤ (multiplicity 2 A : ℤ) - (multiplicity 2 D : ℤ) at hval
      omega
    have hv' : 3 ≤ multiplicity 2 A := by exact_mod_cast hv
    change 2 ^ 3 ∣ A
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hA0).2 hv'
  have hA8 := (Nat.dvd_iff_mod_eq_zero).mp hA8d
  have hA2 : 2 ∣ A := (by decide : 2 ∣ 8).trans hA8d
  have hD2 : ¬ 2 ∣ D :=
    fun hd => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hA2 hd) hcop
  have hwOdd : ¬ 2 ∣ w := by
    intro ht
    apply hD2
    rw [hD, pow_two]
    exact ht.trans (dvd_mul_right w w)
  have hD8 : D % 8 = 1 := by rw [hD]; exact hqq_odd_square_mod_eight w hwOdd
  let B := D - A
  have hsum : A + B = D := by dsimp [B]; omega
  have hB8 : B % 8 = 1 := by omega
  have hAB : Nat.Coprime A B := by
    apply Nat.coprime_self_add_right.mp
    rwa [hsum]
  have hBD : Nat.Coprime B D := by
    rw [← hsum]
    exact Nat.coprime_add_self_right.mpr hAB.symm
  obtain ⟨v, k, hkB', hks⟩ := exists_sq_mul_squarefree B
  have hkB : B = k * v ^ 2 := hkB'.symm.trans (mul_comm _ _)
  have hk0 : 0 < k := Nat.pos_of_ne_zero hks.ne_zero
  have hkDvd : k ∣ B := by rw [hkB]; exact dvd_mul_right k (v ^ 2)
  have hvOdd : ¬ 2 ∣ v := by
    intro h
    have h2 : 2 ∣ B := by
      rw [hkB, pow_two]
      exact h.trans ((dvd_mul_right v v).trans (dvd_mul_left (v * v) k))
    rw [Nat.dvd_iff_mod_eq_zero] at h2
    omega
  have hk8 : k % 8 = 1 := by
    have he : B % 8 = (k % 8 * (v ^ 2 % 8)) % 8 := by
      rw [hkB, Nat.mul_mod]
    simpa [hqq_odd_square_mod_eight v hvOdd] using he.symm.trans hB8
  have h1c : 1 - c = (k : ℚ) * ((v : ℚ) / (w : ℚ)) ^ 2 := by
    have he : (A : ℚ) + (B : ℚ) = (D : ℚ) := by exact_mod_cast hsum
    have hb : (B : ℚ) = (k : ℚ) * (v : ℚ) ^ 2 := by exact_mod_cast hkB
    have hd : (D : ℚ) = (w : ℚ)^2 := by exact_mod_cast hD
    calc
      1 - c = (B : ℚ) / (D : ℚ) := by
        rw [← hfrac]
        apply (eq_div_iff hD0).2
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hD0]
        linear_combination -he
      _ = _ := by rw [hb, div_pow, ← hd, mul_div_assoc]
  by_cases hk1 : k = 1
  · refine ⟨0, 0, ((v : ℚ) / (w : ℚ)) * ((0 : ℚ)^4 - c^2), ?_⟩
    rw [h1c, hk1, Nat.cast_one, one_mul]
    ring
  have hAclass : (A : ℚ) = (j : ℚ) * (r * (w : ℚ)) ^ 2 := by
    rw [hcross, hr, hD, Nat.cast_pow]
    ring
  have hjA : j ∣ A := by
    apply hjs.dvd_of_isSquare_mul
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨(j : ℚ) * (r * (w : ℚ)), ?_⟩
    rw [Nat.cast_mul, hAclass]
    ring
  obtain ⟨b, hb⟩ := hjA
  have hj0 : 0 < j := Nat.pos_of_ne_zero hjs.ne_zero
  have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hjs.ne_zero
  have hbQ : (A : ℚ) = (j : ℚ) * (b : ℚ) := by exact_mod_cast hb
  have hbSq : IsSquare b := by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨r * (w : ℚ), ?_⟩
    apply mul_left_cancel₀ hjQ
    simpa only [pow_two] using hbQ.symm.trans hAclass
  obtain ⟨u, hu⟩ := hbSq
  have hjA' : j ∣ A := ⟨b, hb⟩
  have huA : A = j * u ^ 2 := by rw [hb, hu, pow_two]
  have hresj : ∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p) :=
    hqq_residue (hsum.trans hD) hkB (by simpa only [hD] using hcop) hjA'
  have hresk : ∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p) :=
    hqq_residue ((add_comm B A).trans (hsum.trans hD)) huA
      (by simpa only [hD] using hBD) hkDvd
  have hjk : Nat.Coprime j k := (hAB.of_dvd_left hjA').of_dvd_right hkDvd
  obtain ⟨n, _, _, _, hjn, _, hn, hnk⟩ :=
    H j k ⟨hj0, hk0, hjs, hks, hjk, hj8, hk8, hresj, hresk⟩
  obtain ⟨m, hm⟩ := hjn
  rw [hm] at hn hnk
  obtain ⟨s, f, hs⟩ := hqq_from_point j m r c hr hn
  obtain ⟨t, g, ht⟩ := hqq_from_point j (m * k) r c hr
    (by simpa only [Nat.mul_assoc] using hnk)
  refine ⟨s, t, (k : ℚ) * (m : ℚ) * ((v : ℚ) / (w : ℚ)) * f * g, ?_⟩
  rw [h1c, hs, ht, Nat.cast_mul]
  ring
