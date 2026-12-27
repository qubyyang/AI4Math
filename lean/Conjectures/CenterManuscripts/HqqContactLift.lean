import Mathlib

theorem Conjectures.CenterManuscripts.HqqContactLift : (by
  classical
  exact let G := fun x : ℚ => (x^2-1)*(x^2-9)*(x^2-25); let test := fun c : ℚ => ∃ s t z : ℚ, (1-c)*(s^4-c^2)*(t^4-c^2)=z^2; (∀ c : ℚ, 0 < c → c < 1 → IsSquare c.den → 3 ≤ padicValRat 2 c → (∃ j : ℕ, Squarefree j ∧ j % 8=7 ∧ ∃ r : ℚ, c=(j:ℚ)*r^2) → test c) → ∀ z : ℤ, ∀ u : ℚ, 0 < u → u < 1/3 → (let g := G (16*(z:ℚ)+8); 4*g.num.natAbs ∣ u.num.natAbs → ∃ s t w : ℚ, (g-u^2)*(1-g^2*s^4)*(1-g^2*t^4)=g*w^2)) := by
  classical
  intro G test H z u hu hub g hdvd
  dsimp only [test] at H
  let x : ℤ := 16 * z + 8
  let N : ℤ := (x^2 - 1) * (x^2 - 9) * (x^2 - 25)
  have hxprod : 0 ≤ z * (z + 1) := by
    by_cases hz : 0 ≤ z
    · exact mul_nonneg hz (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hxsq : 64 ≤ x^2 := by
    dsimp [x]
    nlinarith only [hxprod]
  have hN : 0 < N := by
    exact mul_pos (mul_pos (by omega : 0 < x^2 - 1) (by omega : 0 < x^2 - 9))
      (by omega : 0 < x^2 - 25)
  have hgN : g = (N : ℚ) := by
    dsimp only [g, G, N, x]
    push_cast <;> rfl
  let n := N.natAbs
  have hnN : (n : ℤ) = N := Int.natAbs_of_nonneg hN.le
  have hn : 0 < n := by
    exact_mod_cast (show (0 : ℤ) < (n : ℤ) by rw [hnN]; exact hN)
  have hgn : g = (n : ℚ) := by
    simpa only [← hnN, Int.cast_natCast] using hgN
  have hg1 : (1 : ℚ) ≤ g := by
    rw [hgn]
    exact_mod_cast (show 1 ≤ n by omega)
  have hg : 0 < g := by linarith
  have hnumg : g.num.natAbs = n := by simp only [hgN, Rat.num_intCast, n]
  have hx8 : (x : ZMod 8) = 0 := by
    dsimp only [x]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      show (16 : ZMod 8) = 0 by decide, show (8 : ZMod 8) = 0 by decide,
      zero_mul, add_zero]
  have hN8 : (N : ZMod 8) = 7 := by
    dsimp only [N]
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_one, Int.cast_ofNat, hx8] <;>
      decide
  have hn8 : n % 8 = 7 := by
    have hcast : (n : ZMod 8) = ((7 : ℕ) : ZMod 8) := calc
      (n : ZMod 8) = ((n : ℤ) : ZMod 8) := by simp
      _ = (N : ZMod 8) := by rw [hnN]
      _ = ((7 : ℕ) : ZMod 8) := hN8
    simpa only [ZMod.val_natCast, show (7 : ℕ) % 8 = 7 by decide] using
      congrArg (fun y : ZMod 8 => y.val) hcast
  let a := u.num.natAbs
  let b := u.den
  have hau : 0 < u.num := Rat.num_pos.mpr hu
  have haZ : (a : ℤ) = u.num := Int.natAbs_of_nonneg hau.le
  have ha : 0 < a := by
    exact_mod_cast (show (0 : ℤ) < (a : ℤ) by rw [haZ]; exact hau)
  have hb : 0 < b := u.pos
  have hred : a.Coprime b := u.reduced
  have hurep : u = (a : ℚ) / (b : ℚ) := by
    have haQ : (a : ℚ) = (u.num : ℚ) := by exact_mod_cast haZ
    simpa only [haQ] using u.num_div_den.symm
  rw [hnumg] at hdvd
  obtain ⟨m, hm⟩ := hdvd
  let k := 4 * m
  have hak : a = n * k := calc
    a = (4 * n) * m := hm
    _ = n * k := by dsimp [k]; ring
  have hk : 0 < k := by
    by_contra! h
    have hzero : k = 0 := by omega
    simp only [hzero, mul_zero] at hak
    omega
  let A := n * k^2
  have hA : 0 < A := mul_pos hn (pow_pos hk 2)
  have hAdvd : A ∣ a^2 := by
    refine ⟨n, ?_⟩
    rw [hak]
    dsimp only [A]
    ring
  have hcop : A.Coprime (b^2) := by
    have hleft : (a^2).Coprime b :=
      (Nat.coprime_pow_left_iff (n := 2) (by decide) a b).mpr hred
    have hboth : (a^2).Coprime (b^2) :=
      (Nat.coprime_pow_right_iff (n := 2) (by decide) (a^2) b).mpr hleft
    exact hboth.of_dvd_left hAdvd
  have h8A : (2 : ℕ)^3 ∣ A := by
    refine ⟨2 * n * m^2, ?_⟩
    dsimp only [A, k]
    ring
  have h2b : ¬ (2 : ℕ) ∣ b^2 := by
    intro h
    have h2A : (2 : ℕ) ∣ A := dvd_trans (by decide : (2 : ℕ) ∣ 2^3) h8A
    have hf := Nat.eq_one_of_dvd_coprimes hcop h2A h
    omega
  let c := u^2 / g
  have hc : c = (A : ℚ) / ((b^2 : ℕ) : ℚ) := by
    dsimp only [c]
    rw [hurep, hak, Nat.cast_mul, hgn]
    simp only [A, Nat.cast_mul, Nat.cast_pow]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp [hnQ, hbQ] <;> ring
  have hcpos : 0 < c := div_pos (pow_pos hu 2) hg
  have hclt : c < 1 := by
    change u^2 / g < 1
    apply (div_lt_iff₀ hg).2
    have hu1 : u < 1 := by linarith
    nlinarith only [hu1, hg1, mul_pos hu (sub_pos.mpr hu1)]
  have hbZ : (0 : ℤ) < ((b^2 : ℕ) : ℤ) := by
    exact_mod_cast (pow_pos hb 2)
  have hcopZ : Nat.Coprime ((A : ℤ).natAbs) (((b^2 : ℕ) : ℤ).natAbs) := by
    simpa only [Int.natAbs_natCast] using hcop
  have hcden : c.den = b^2 := by
    have h := Rat.den_div_eq_of_coprime hbZ hcopZ
    simp only [Int.cast_natCast, ← hc] at h
    exact_mod_cast h
  have hcnum : c.num = (A : ℤ) := by
    simpa only [Int.cast_natCast, ← hc] using Rat.num_div_eq_of_coprime hbZ hcopZ
  have hsqden : IsSquare c.den := by
    exact ⟨b, by rw [hcden, pow_two]⟩
  have hval : 3 ≤ padicValRat 2 c := by
    have hfac := (Nat.prime_two.pow_dvd_iff_le_factorization hA.ne').mp h8A
    rw [Nat.factorization_def A Nat.prime_two] at hfac
    have hzero : multiplicity 2 (b^2) = 0 := multiplicity_eq_zero_of_not_dvd h2b
    rw [padicValRat_def, hcnum, hcden, padicValInt.of_nat, hzero]
    simpa only [Nat.cast_zero, sub_zero] using
      (show (3 : ℤ) ≤ (multiplicity 2 A : ℤ) by exact_mod_cast hfac)
  obtain ⟨e, j, hj, hjs⟩ := exists_sq_mul_squarefree n
  have hnodd : ¬ (2 : ℕ) ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero]
    rw [← Nat.mod_mod_of_dvd n (by decide : (2 : ℕ) ∣ 8), hn8]
    decide
  have heodd : ¬ (2 : ℕ) ∣ e := by
    rintro ⟨d, hd⟩
    apply hnodd
    refine ⟨2 * d^2 * j, ?_⟩
    rw [← hj, hd]
    ring
  have he8 : e^2 % 8 = 1 := by
    rw [pow_two, Nat.mul_mod e e 8]
    have hsmall : e % 8 < 8 := Nat.mod_lt _ (by decide)
    have hodd : (e % 8) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd e (by decide : (2 : ℕ) ∣ 8)]
      rw [Nat.dvd_iff_mod_eq_zero] at heodd
      omega
    generalize e % 8 = r at hsmall hodd ⊢
    interval_cases r <;> first
      | decide
      | norm_num at hodd
  have hj8 : j % 8 = 7 := by
    have hh : (e^2 * j) % 8 = 7 := by rw [hj, hn8]
    rw [Nat.mul_mod (e^2) j 8, he8, one_mul, Nat.mod_mod] at hh
    exact hh
  have hclass : ∃ j : ℕ, Squarefree j ∧ j % 8 = 7 ∧ ∃ r : ℚ, c = (j : ℚ) * r^2 := by
    refine ⟨j, hjs, hj8, (e : ℚ) * (k : ℚ) / (b : ℚ), ?_⟩
    have hjQ : (e : ℚ)^2 * (j : ℚ) = (n : ℚ) := by exact_mod_cast hj
    rw [hc]
    simp only [A, Nat.cast_mul, Nat.cast_pow, ← hjQ]
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp [hbQ] <;> ring
  obtain ⟨s, t, w, hw⟩ := H c hcpos hclt hsqden hval hclass
  refine ⟨s / u, t / u, (g^2 / u^4) * w, ?_⟩
  have hfirst : g - u^2 = g * (1-c) := by
    dsimp only [c]
    field_simp [hg.ne'] <;> ring
  have hterm (v : ℚ) :
      1 - g^2 * (v/u)^4 = -(g^2/u^4) * (v^4-c^2) := by
    dsimp only [c]
    field_simp [hg.ne', hu.ne'] <;> ring
  calc
    (g-u^2)*(1-g^2*(s/u)^4)*(1-g^2*(t/u)^4) =
        g * (g^2/u^4)^2 * ((1-c)*(s^4-c^2)*(t^4-c^2)) := by
          rw [hfirst, hterm s, hterm t]
          ring
    _ = g * ((g^2/u^4)*w)^2 := by rw [hw]; ring
