import Mathlib

theorem Conjectures.EhMomentFrontier.YounglogfreeConductors : (∀ q a b : ℕ, 0 < q → Nat.Coprime (a*b) q →
  (∑ d ∈ q.divisors,
    if hd : d = 0 then (0 : ℝ) else
      letI : NeZero d := ⟨hd⟩
      letI := Classical.propDecidable
      ∑ χ : DirichletCharacter ℂ d, if χ.IsPrimitive then
        (χ (a : ZMod d) * star (χ (b : ZMod d))).re else 0) =
  if q ∣ (a-b : ℤ).natAbs then (q.totient : ℝ) else 0) := by
  classical
  intro q a b hq hab
  letI : NeZero q := ⟨hq.ne'⟩
  have ha : IsCoprime (a : ℤ) (q : ℤ) :=
    ((Nat.coprime_mul_iff_left.mp hab).1).isCoprime
  have hb : IsCoprime (b : ℤ) (q : ℤ) :=
    ((Nat.coprime_mul_iff_left.mp hab).2).isCoprime
  let weight (d : ℕ) (χ : DirichletCharacter ℂ d) : ℝ :=
    (χ (a : ZMod d) * star (χ (b : ZMod d))).re
  have hmem (χ : DirichletCharacter ℂ q) : χ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hq.ne'⟩
  calc
    _ = ∑ d ∈ q.divisors,
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.conductor = d),
          weight q χ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := by
        intro hz
        exact hq.ne' (by simpa [hz] using hdvd)
      rw [dif_neg hd0]
      change (∑ χ : DirichletCharacter ℂ d, if χ.IsPrimitive then weight d χ else 0) = _
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (DirichletCharacter.changeLevel hdvd) ?_ ?_ ?_ ?_
      · intro χ hχ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (χ.conductor_changeLevel hdvd).trans (Finset.mem_filter.mp hχ).2⟩
      · intro χ _ ψ _ he
        exact DirichletCharacter.changeLevel_injective hdvd he
      · intro χ hχ
        have hc : χ.conductor = d := (Finset.mem_filter.mp hχ).2
        subst d
        exact ⟨χ.primitiveCharacter,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩,
          χ.changeLevel_primitiveCharacter⟩
      · intro χ _
        have la : (DirichletCharacter.changeLevel hdvd χ) (a : ZMod q) =
            χ (a : ZMod d) := by
          simpa only [Int.cast_natCast] using χ.changeLevel_eq_cast_of_dvd' hdvd ha
        have lb : (DirichletCharacter.changeLevel hdvd χ) (b : ZMod q) =
            χ (b : ZMod d) := by
          simpa only [Int.cast_natCast] using χ.changeLevel_eq_cast_of_dvd' hdvd hb
        simp only [weight, la, lb]
    _ = ∑ χ : DirichletCharacter ℂ q, weight q χ :=
      Finset.sum_fiberwise_of_maps_to (fun χ _ => hmem χ) _
    _ = _ := by
      have hu : IsUnit (b : ZMod q) :=
        (ZMod.isUnit_iff_coprime b q).mpr hb.natCoprime
      have hstar (χ : DirichletCharacter ℂ q) :
          star (χ (b : ZMod q)) = χ ((b : ZMod q)⁻¹) := by
        have hn : ‖χ (b : ZMod q)‖ = 1 := by
          rw [← hu.unit_spec]
          exact χ.unit_norm_eq_one hu.unit
        have hmul : χ ((b : ZMod q)⁻¹) * χ (b : ZMod q) = 1 := by
          rw [← map_mul, ZMod.inv_mul_of_unit _ hu, map_one]
        have hne : χ (b : ZMod q) ≠ 0 := (hu.map χ).ne_zero
        exact (Complex.inv_eq_conj hn).symm.trans
          (left_inv_eq_right_inv hmul (mul_inv_cancel₀ hne)).symm
      have heq : ((b : ZMod q) = (a : ZMod q)) ↔ q ∣ (a-b : ℤ).natAbs := by
        have hcast : ((b : ZMod q) = (a : ZMod q)) ↔ (q : ℤ) ∣ (a-b : ℤ) := by
          simpa only [Int.cast_natCast] using
            ZMod.intCast_eq_intCast_iff_dvd_sub (b : ℤ) (a : ℤ) q
        have habs : (q : ℤ).natAbs ∣ (a-b : ℤ).natAbs ↔ (q : ℤ) ∣ (a-b : ℤ) :=
          Int.natAbs_dvd_natAbs
        exact hcast.trans (by simpa only [Int.natAbs_natCast] using habs.symm)
      have hre :
          (∑ χ : DirichletCharacter ℂ q, χ ((b : ZMod q)⁻¹) * χ (a : ZMod q)).re =
            ∑ χ : DirichletCharacter ℂ q, (χ ((b : ZMod q)⁻¹) * χ (a : ZMod q)).re := by
        simpa only [Complex.reCLM_apply] using
          map_sum Complex.reCLM (fun χ : DirichletCharacter ℂ q =>
            χ ((b : ZMod q)⁻¹) * χ (a : ZMod q)) Finset.univ
      calc
        _ = ∑ χ : DirichletCharacter ℂ q,
            (χ ((b : ZMod q)⁻¹) * χ (a : ZMod q)).re := by
          apply Finset.sum_congr rfl
          intro χ _
          exact congrArg Complex.re ((congrArg (χ (a : ZMod q) * ·) (hstar χ)).trans
            (mul_comm _ _))
        _ = _ := by
          rw [← hre, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
          by_cases h : q ∣ (a-b : ℤ).natAbs
          · simp [h, heq.mpr h]
          · have hne : (b : ZMod q) ≠ (a : ZMod q) := fun he => h (heq.mp he)
            simp [h, hne]
