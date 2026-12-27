import Mathlib

open MvPolynomial

private theorem hqqFourSquares (r : ℚ) (hr : 0 ≤ r) :
    ∃ a b c d : ℚ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = r := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares (r.num.natAbs * r.den)
  have hcast : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 =
      (r.num.natAbs : ℚ) * (r.den : ℚ) := by
    exact_mod_cast habcd
  have hnum : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    rw [← Int.cast_natCast r.num.natAbs, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr)]
  have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  refine ⟨(a : ℚ) / r.den, (b : ℚ) / r.den, (c : ℚ) / r.den, (d : ℚ) / r.den, ?_⟩
  calc
    _ = ((r.num : ℚ) * (r.den : ℚ)) / (r.den : ℚ) ^ 2 := by
      simp only [div_pow, ← add_div, hcast, hnum]
    _ = (r.num : ℚ) / (r.den : ℚ) := by field_simp [hd] <;> ring
    _ = r := Rat.num_div_den r

private theorem hqqSquareSumZero (a b c d : ℚ) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro h
    have ha : a ^ 2 = 0 := by linarith only [h, sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b ^ 2 = 0 := by linarith only [h, sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hc : c ^ 2 = 0 := by linarith only [h, sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hd : d ^ 2 = 0 := by linarith only [h, sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    exact ⟨sq_eq_zero_iff.mp ha, sq_eq_zero_iff.mp hb, sq_eq_zero_iff.mp hc, sq_eq_zero_iff.mp hd⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num

theorem Conjectures.CenterManuscripts.HqqIntervalProjection : (by
  classical
  exact let d : ℝ := (1+Real.sqrt 13)/2; let dbl := fun (a b c e : ℚ) => ∃ i j k l : ℚ, let x : ℝ := i+j*Real.sqrt 13; let y : ℝ := k+l*Real.sqrt 13; let r := (3*x^2-d^2)/(2*y); let X := r^2-2*x; y ≠ 0 ∧ y^2=x^3-d^2*x ∧ X=(a:ℝ)+b*Real.sqrt 13 ∧ r*(x-X)-y=(c:ℝ)+e*Real.sqrt 13; let U := fun u : ℚ => ∃ a b c e : ℚ, dbl a b c e ∧ u*(a^2-13*b^2)=1; let Y := fun c e : ℚ => ∃ a b : ℚ, dbl a b c e; let narrow := fun (B : ℕ) (u a b : ℚ) => U u ∧ Y a b ∧ (∃ z : ℤ, a ≤ (z:ℚ) ∧ (z:ℚ) ≤ b) ∧ b-a < ((B:ℚ)^(u.num.natAbs^24))⁻¹; let G := fun x : ℚ => (x^2-1)*(x^2-9)*(x^2-25); let test := fun (g u : ℚ) => ∃ s t z : ℚ, (g-u^2)*(1-g^2*s^4)*(1-g^2*t^4)=g*z^2; (∀ B : ℕ, 1 < B → ∃ m : ℕ, ∃ P : MvPolynomial (Fin 3 ⊕ Fin m) ℤ, ∀ u a b : ℚ, (narrow B u a b ↔ ∃ w : (Fin m → ℚ), MvPolynomial.aeval (Sum.elim (![u,a,b] : Fin 3 → ℚ) w) P = 0)) → ∀ B : ℕ, 1 < B → ∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, ∀ q : ℚ, ((∃ w : (Fin m → ℚ), MvPolynomial.aeval (Fin.cons q w : Fin (m+1) → ℚ) P = 0) ↔ ∃ u a b : ℚ, narrow B u a b ∧ a ≤ q ∧ q ≤ b ∧ test (G (16*q+8)) u)) := by
  classical
  intro d dbl U Y narrow G test h B hB
  obtain ⟨n, P, hP⟩ := h B hB
  let k : Fin 3 ⊕ Fin n → Fin 15 ⊕ Fin n :=
    Sum.elim (fun i => Sum.inl (Fin.castLE (by decide : 4 ≤ 15) i.succ)) Sum.inr
  let V (i : Fin 15) : MvPolynomial (Fin 15 ⊕ Fin n) ℤ := X (Sum.inl i)
  let x := 16 * V 0 + 8
  let g := (x ^ 2 - 1) * (x ^ 2 - 9) * (x ^ 2 - 25)
  let L := V 0 - V 2 - (V 7 ^ 2 + V 8 ^ 2 + V 9 ^ 2 + V 10 ^ 2)
  let R := V 3 - V 0 - (V 11 ^ 2 + V 12 ^ 2 + V 13 ^ 2 + V 14 ^ 2)
  let T := (g - V 1 ^ 2) * (1 - g ^ 2 * V 4 ^ 4) * (1 - g ^ 2 * V 5 ^ 4) -
    g * V 6 ^ 2
  let packed := (rename k P) ^ 2 + L ^ 2 + R ^ 2 + T ^ 2
  have hidx (v : Fin 15 ⊕ Fin n → ℚ) :
      v ∘ k = Sum.elim (![v (.inl 1), v (.inl 2), v (.inl 3)] : Fin 3 → ℚ)
        (fun i => v (.inr i)) := by
    funext i
    rcases i with i | i
    · fin_cases i <;> rfl
    · rfl
  have hdecode (v : Fin 15 ⊕ Fin n → ℚ) :
      let Q := v (.inl 0)
      let u := v (.inl 1)
      let a := v (.inl 2)
      let b := v (.inl 3)
      let s := v (.inl 4)
      let t := v (.inl 5)
      let z := v (.inl 6)
      let y := 16 * Q + 8
      let gv := (y ^ 2 - 1) * (y ^ 2 - 9) * (y ^ 2 - 25)
      aeval v packed = 0 ↔
        aeval (Sum.elim (![u,a,b] : Fin 3 → ℚ) (fun i => v (.inr i))) P = 0 ∧
        Q - a - (v (.inl 7) ^ 2 + v (.inl 8) ^ 2 + v (.inl 9) ^ 2 + v (.inl 10) ^ 2) = 0 ∧
        b - Q - (v (.inl 11) ^ 2 + v (.inl 12) ^ 2 + v (.inl 13) ^ 2 + v (.inl 14) ^ 2) = 0 ∧
        (gv - u ^ 2) * (1 - gv ^ 2 * s ^ 4) * (1 - gv ^ 2 * t ^ 4) - gv * z ^ 2 = 0 := by
    dsimp only
    simp only [packed, map_add, map_pow, hqqSquareSumZero, aeval_rename, hidx,
      L, R, T, g, x, V, map_sub, map_mul, map_one, map_ofNat, aeval_X]
  let e : Fin 15 ⊕ Fin n ≃ Fin ((14 + n) + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  have he : e (Sum.inl 0) = 0 := by
    apply Fin.ext
    rfl
  refine ⟨14 + n, rename e packed, ?_⟩
  intro q
  constructor
  · rintro ⟨w, hw⟩
    rw [aeval_rename] at hw
    let v : Fin 15 ⊕ Fin n → ℚ := (Fin.cons q w : Fin ((14 + n) + 1) → ℚ) ∘ e
    have hv : v (.inl 0) = q := by simp [v, he]
    obtain ⟨hn, hl, hr, ht⟩ := (hdecode v).mp hw
    refine ⟨v (.inl 1), v (.inl 2), v (.inl 3), (hP _ _ _).2 ⟨_, hn⟩, ?_, ?_, ?_⟩
    · rw [← hv]
      apply sub_nonneg.mp
      rw [sub_eq_zero.mp hl]
      positivity
    · rw [← hv]
      apply sub_nonneg.mp
      rw [sub_eq_zero.mp hr]
      positivity
    · refine ⟨v (.inl 4), v (.inl 5), v (.inl 6), ?_⟩
      simpa only [hv, G] using sub_eq_zero.mp ht
  · rintro ⟨u, a, b, hn, ha, hb, htest⟩
    obtain ⟨s, t, z, ht⟩ := htest
    obtain ⟨w, hw⟩ := (hP u a b).1 hn
    obtain ⟨a₁, a₂, a₃, a₄, hleft⟩ := hqqFourSquares (q - a) (sub_nonneg.mpr ha)
    obtain ⟨b₁, b₂, b₃, b₄, hright⟩ := hqqFourSquares (b - q) (sub_nonneg.mpr hb)
    let v : Fin 15 ⊕ Fin n → ℚ :=
      Sum.elim (![q,u,a,b,s,t,z,a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄] : Fin 15 → ℚ) w
    let f : Fin ((14 + n) + 1) → ℚ := v ∘ e.symm
    have he' : e.symm 0 = Sum.inl 0 := by rw [← he, e.symm_apply_apply]
    have hf : f 0 = q := by
      change v (e.symm 0) = q
      rw [he'] <;> rfl
    have hcons : (Fin.cons q (Fin.tail f) : Fin ((14 + n) + 1) → ℚ) = f := by
      rw [← hf, Fin.cons_self_tail]
    have hcomp : f ∘ e = v := by
      funext i
      exact congrArg v (e.symm_apply_apply i)
    refine ⟨Fin.tail f, ?_⟩
    rw [aeval_rename, hcons, hcomp]
    exact (hdecode v).mpr
      ⟨hw, sub_eq_zero.mpr hleft.symm, sub_eq_zero.mpr hright.symm, sub_eq_zero.mpr ht⟩
