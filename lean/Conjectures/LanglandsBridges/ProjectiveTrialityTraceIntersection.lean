import Mathlib

private theorem trialitySymmetric {A : Type*} [CommRing A]
    {N : Type*} [AddCommGroup N] [Module A N] (q : N)
    (J : Ideal A) (hJ : J = Ideal.span {(3 : A)})
    (P : Ideal (Polynomial A)) (hP : P = Ideal.span {3 * Polynomial.X})
    (e : N ≃ₗ[A] (A ⧸ J)) (he : e q = 1) :
    ∃ E : SymmetricAlgebra A N ≃ₐ[A] (Polynomial A ⧸ P),
      E (SymmetricAlgebra.ι A N q) = Ideal.Quotient.mk P Polynomial.X := by
  let k := Ideal.Quotient.mkₐ A P
  let x := k Polynomial.X
  let i := SymmetricAlgebra.ι A N
  have hx : (3 : A) • x = 0 := by
    unfold x
    rw [← map_smul, Polynomial.smul_eq_C_mul, map_ofNat]
    change Ideal.Quotient.mk P (3 * Polynomial.X) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hP]
    exact Ideal.subset_span (Set.mem_singleton _)
  let t := LinearMap.toSpanSingleton A (Polynomial A ⧸ P) x
  have ht : J ≤ LinearMap.ker t := by
    rw [hJ]
    change Submodule.span A {(3 : A)} ≤ LinearMap.ker t
    apply Submodule.span_le.mpr
    intro b hb
    rw [Set.mem_singleton_iff] at hb
    subst b
    exact LinearMap.mem_ker.mpr hx
  let u : (A ⧸ J) →ₗ[A] (Polynomial A ⧸ P) := J.liftQ t ht
  let f := SymmetricAlgebra.lift (u.comp e.toLinearMap)
  have hf : f (i q) = x := by
    unfold f i
    rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, he]
    change (1 : A) • x = x
    exact one_smul _ _
  have hq : (3 : A) • q = 0 := by
    apply e.injective
    rw [map_smul, he, map_zero, Algebra.smul_def (3 : A) (1 : A ⧸ J), mul_one,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, hJ]
    exact Ideal.subset_span (Set.mem_singleton _)
  let v : Polynomial A →ₐ[A] SymmetricAlgebra A N := Polynomial.aeval (R := A) (i q)
  have hv : ∀ p ∈ P, v p = 0 := by
    intro p hp
    rw [hP, Ideal.mem_span_singleton] at hp
    obtain ⟨b, rfl⟩ := hp
    have hi := congrArg i hq
    rw [map_smul, map_zero, Algebra.smul_def (3 : A) (i q), map_ofNat] at hi
    unfold v
    rw [map_mul, map_mul, map_ofNat, Polynomial.aeval_X, hi, zero_mul]
  let g := Ideal.Quotient.liftₐ P v hv
  have hg : g x = i q := Polynomial.aeval_X (R := A) (i q)
  have hfg : f.comp g = AlgHom.id A (Polynomial A ⧸ P) := by
    have h : (f.comp g).comp k = k := by
      apply Polynomial.algHom_ext
      change f (g x) = x
      rw [hg, hf]
    apply AlgHom.ext
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective A P y
    exact DFunLike.congr_fun h p
  have hgf : g.comp f = AlgHom.id A (SymmetricAlgebra A N) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro n
    change g (f (i n)) = i n
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e n)
    have hn : n = b • q := by
      apply e.injective
      rw [map_smul, he, Algebra.smul_def b (1 : A ⧸ J), mul_one, Ideal.Quotient.algebraMap_eq]
      exact hb.symm
    rw [hn, map_smul, map_smul, map_smul, hf, hg]
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf, hf⟩

theorem Conjectures.LanglandsBridges.ProjectiveTrialityTraceIntersection : (by
  classical
  exact
    ∀ (A : Type*) [CommRing A] [IsDomain A] [CharZero A] (w : A),
      w ^ 2 + w + 1 = 0 → IsUnit (2 : A) →
      let a := Polynomial.C w
      let z := Polynomial.X (R := A)
      let F := z ^ 2 + (a * z + 1) ^ 2 + (a ^ 2 * z + 1 + a) ^ 2
      let tr := fun x : Fin 3 → Fin 3 → Polynomial A =>
        ![3 * x 0 0 + (1 + a) * z * x 0 1 +
            ((1 + a) ^ 2 * z ^ 2 - 2 * (2 + a) * z) * x 0 2,
          2 * a ^ 2 * x 1 0 + (a ^ 2 - 1) * x 1 1,
          2 * a * x 2 0 + (a - a ^ 2) * x 2 1 + (1 + a) * x 2 2]
      let M := Submodule.span A (Set.range tr)
      let N := (Fin 3 → Polynomial A) ⧸ M
      let q := M.mkQ ![(1 : Polynomial A), 0, 0]
      let J := Ideal.span ({(3 : A)} : Set A)
      let P := Ideal.span ({3 * z} : Set (Polynomial A))
      (F = 1 + a ∧ IsUnit F) ∧
      (∃ e : N ≃ₗ[A] (A ⧸ J), e q = 1) ∧
      (∃ E : SymmetricAlgebra A N ≃ₐ[A] (Polynomial A ⧸ P),
        E (SymmetricAlgebra.ι A N q) = Ideal.Quotient.mk P z)) := by
  classical
  intro A _ _ _ w hw htwo a z F tr M N q J P
  have ha : a ^ 2 + a + 1 = 0 := by
    simpa [a] using congrArg (Polynomial.C (R := A)) hw
  have hu : IsUnit (1 + a) :=
    isUnit_iff_exists_inv.mpr ⟨-a, by linear_combination -ha⟩
  have hau : IsUnit a :=
    isUnit_iff_exists_inv.mpr ⟨-(1 + a), by linear_combination -ha⟩
  have h₂ : IsUnit (2 : Polynomial A) := by
    simpa only [map_ofNat] using htwo.map (Polynomial.C (R := A))
  constructor
  · have hF : F = 1 + a := by
      unfold F
      linear_combination ((a ^ 2 - a + 1) * z ^ 2 + 2 * a * z + 1) * ha
    exact ⟨hF, hF.symm ▸ hu⟩
  let d : (Fin 3 → Polynomial A) →ₗ[A] A :=
    (Polynomial.aeval (R := A) (0 : A)).toLinearMap.comp (LinearMap.proj 0)
  let l : (Fin 3 → Polynomial A) →ₗ[A] (A ⧸ J) := J.mkQ.comp d
  have hl : M ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    change Ideal.Quotient.mk J (Polynomial.aeval (R := A) (0 : A) (tr x 0)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    change (3 : A) ∣ Polynomial.aeval (R := A) (0 : A)
      (3 * x 0 0 + (1 + a) * z * x 0 1 +
        ((1 + a) ^ 2 * z ^ 2 - 2 * (2 + a) * z) * x 0 2)
    simp [z]
  let f : N →ₗ[A] (A ⧸ J) := M.liftQ l hl
  have hf : f q = 1 := by
    change Ideal.Quotient.mk J (Polynomial.aeval (R := A) (0 : A) 1) = 1
    rw [map_one, map_one]
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro y hy
    obtain ⟨p, rfl⟩ := M.mkQ_surjective y
    change Ideal.Quotient.mk J (Polynomial.aeval (R := A) (0 : A) (p 0)) = 0 at hy
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy
    obtain ⟨b, hb⟩ := hy
    have hd : z ∣ p 0 - 3 * Polynomial.C b := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_aeval_zero]
      simp [hb]
    obtain ⟨c, hc⟩ := hd
    obtain ⟨s, hs⟩ := hu.exists_right_inv
    obtain ⟨t, ht⟩ := (h₂.mul (hau.pow 2)).exists_right_inv
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    apply Submodule.subset_span
    refine ⟨![![Polynomial.C b, s * c, 0], ![t * p 1, 0, 0], ![0, 0, s * p 2]], ?_⟩
    funext j
    fin_cases j
    · change 3 * Polynomial.C b + (1 + a) * z * (s * c) +
        ((1 + a) ^ 2 * z ^ 2 - 2 * (2 + a) * z) * 0 = p 0
      linear_combination z * c * hs - hc
    · change 2 * a ^ 2 * (t * p 1) + (a ^ 2 - 1) * 0 = p 1
      rw [← mul_assoc, ht, one_mul, mul_zero, add_zero]
    · change 2 * a * 0 + (a - a ^ 2) * 0 + (1 + a) * (s * p 2) = p 2
      rw [← mul_assoc (1 + a), hs, one_mul, mul_zero, mul_zero, zero_add, zero_add]
  have hsur : Function.Surjective f := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨b • q, ?_⟩
    rw [map_smul, hf, Algebra.smul_def b (1 : A ⧸ J), mul_one, Ideal.Quotient.algebraMap_eq]
  let e := LinearEquiv.ofBijective f ⟨hinj, hsur⟩
  exact ⟨⟨e, hf⟩, trialitySymmetric q J rfl P rfl e hf⟩
