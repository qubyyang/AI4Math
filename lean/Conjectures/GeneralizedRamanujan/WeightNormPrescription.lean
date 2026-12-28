import Mathlib

theorem Conjectures.GeneralizedRamanujan.WeightNormPrescription : (by
  classical
  exact ∀ (r : ℕ) (ι : Type) (a : ι → Fin r → ℤ),
    LinearIndependent ℚ (fun i j => (a i j : ℚ)) →
    ∀ c : ι → ℝ, (∀ i, 0 < c i) →
    ∃ t : Fin r → ℂˣ, ∀ i, ‖((∏ j, t j ^ a i j : ℂˣ) : ℂ)‖ ^ 2 = c i) := by
  classical
  intro r ι a ha c hc
  let b := Module.Basis.span ha
  obtain ⟨L, hL⟩ := (b.constr ℚ (fun i => Real.log (c i) / 2)).exists_extend
  let e : Fin r → Fin r → ℚ := fun j => Pi.single j 1
  refine ⟨fun j => Units.mk0 (Complex.exp (L (e j))) (Complex.exp_ne_zero _), ?_⟩
  intro i
  have h := LinearMap.congr_fun hL (b i)
  rw [LinearMap.comp_apply, Module.Basis.constr_basis] at h
  change L (↑(b i)) = Real.log (c i) / 2 at h
  simp only [b, Module.Basis.span_apply] at h
  have he : (∑ j, a i j • e j) = fun j => (a i j : ℚ) := by
    ext k
    simp [Finset.sum_apply, e, Pi.single_apply, zsmul_eq_mul]
  have hs : (∑ j, (a i j : ℂ) * (L (e j) : ℂ)) =
      ((Real.log (c i) / 2 : ℝ) : ℂ) := by
    rw [← h, ← he, map_sum]
    simp only [map_zsmul]
    simp [zsmul_eq_mul]
  rw [← Units.coeHom_apply, map_prod]
  simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    ← Complex.exp_int_mul, ← Complex.exp_sum, hs, Complex.norm_exp, Complex.ofReal_re]
  rw [sq, ← Real.exp_add, add_halves, Real.exp_log (hc i)]
