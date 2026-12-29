import Mathlib

theorem Conjectures.Bsd.PortRadcomTwohundredtwentyeightCoefficient : (by
  classical
  exact
    let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    (∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k →
      (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧
        ∃ u : WeierstrassCurve.VariableChange ℚ,
          u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
            (Int.castRingHom ℚ) ∧
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = (k : ℕ∞)) →
      ∃ P : Fin k → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0) →
    (∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧
        ∃ u : WeierstrassCurve.VariableChange ℚ,
          u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
            (Int.castRingHom ℚ) ∧
          ∃ L : ℂ → ℂ, IsL E L ∧ analyticOrderAt L 1 = ((228 : ℕ) : ℕ∞)) →
      ∃ P : Fin 228 → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
          (Int.castRingHom ℚ)).toAffine.Point,
        (∀ i : Fin 228, P i ≠ 0) ∧
        (∀ (i : Fin 228) (n : ℤ), n • P i = 0 → n = 0) ∧
        (∀ v : Fin 228 → ℤ, (∑ i, v i • P i) = 0 → ∀ i : Fin 228, v i = 0) ∧
        Function.Injective (fun v : Fin 228 → ℤ => ∑ i, v i • P i))) := by
  classical
  intro lf IsL Euler h a b hab hL
  obtain ⟨P, hP⟩ := h a b hab 228 (by norm_num) hL
  have ht : ∀ (i : Fin 228) (n : ℤ), n • P i = 0 → n = 0 := by
    intro i n hn
    have hv := hP (fun j => if j = i then n else 0) (by
      simp [ite_smul, hn])
    simpa using congrFun hv i
  refine ⟨P, ?_, ht, ?_, ?_⟩
  · intro i hi
    have h1 := ht i 1 (by simp [hi])
    norm_num at h1
  · intro v hv i
    exact congrFun (hP v hv) i
  · intro v w hvw
    apply sub_eq_zero.mp
    apply hP
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hvw
