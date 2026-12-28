import Mathlib

theorem Conjectures.Bsd.PortStripDeficitRankEleven : (by
  classical
  exact
    (let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
    ∀ s : ℂ, 1 < s.re → s.re ≤ 3/2 → L s ≠ 0) →
    (let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
    ∀ r : ℕ, 0 < r → (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
     ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), (r:ℝ) - 1/2 < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x) →
    (let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
    (11 : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
    (L (9 / 8 : ℂ) ≠ 0 ∧ L (6 / 5 : ℂ) ≠ 0) ∧
    ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)),
      0 < x ∧ x < 1 / 8 ∧ (21 / 2 : ℝ) < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re)) := by
  intro hstrip hdef
  dsimp only at hstrip hdef ⊢
  intro E hE L hL hr
  constructor
  · constructor
    · apply hstrip E hE L hL
      · norm_num [Complex.div_re, Complex.normSq_apply]
      · norm_num [Complex.div_re, Complex.normSq_apply]
    · apply hstrip E hE L hL
      · norm_num [Complex.div_re, Complex.normSq_apply]
      · norm_num [Complex.div_re, Complex.normSq_apply]
  · have hd := hdef E hE L hL 11 (by norm_num) (by norm_num; exact hr)
    have hu : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), x < 1 / 8 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
    filter_upwards [self_mem_nhdsWithin, hu, hd] with x hx hxu hxd
    refine ⟨hx, hxu, ?_⟩
    norm_num at hxd
    linarith
