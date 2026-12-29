import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem Conjectures.LanglandsBridges.SquareDetectionInSixthPowerFrames : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [Field K] [CharP k 2] [CharP K 2] [Algebra k K],
      (∀ c : k, ∃ d : k, c = d ^ 2) →
      ∀ (t : K) [FiniteDimensional (IntermediateField.adjoin k ({t} : Set K)) K]
        (D : Derivation k K K), D t ≠ 0 →
      ∀ x : K,
        (∃! ab : K × K, x = ab.1 ^ 2 + t * ab.2 ^ 2) ∧
        (∀ u : K, u ≠ 0 →
          D (u ^ 6 * x) = u ^ 6 * D x ∧
          (D (u ^ 6 * x) = 0 ↔ ∃ y : K, x = y ^ 2))) := by
  classical
  intro k K _ _ _ _ _ hperfect t hfinite D ht x
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := IntermediateField.adjoin k ({t} : Set K)
  let τ : F := ⟨t, IntermediateField.subset_adjoin k {t} (Set.mem_singleton t)⟩
  have hτ : (τ : K) = t := rfl
  have hadd (a b : K) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := add_pow_char a b 2
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hsq (a : K) : D (a ^ 2) = 0 := by
    rw [pow_two, D.leibniz, smul_eq_mul, ← two_mul, htwo, zero_mul]
  have hder (a b : K) : D (a ^ 2 + t * b ^ 2) = D t * b ^ 2 := by
    rw [map_add, D.leibniz, hsq, hsq]
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact mul_comm _ _
  have hsquare_inj : Function.Injective (fun a : K => a ^ 2) :=
    (frobenius K 2).injective
  have hcoeff (c : F) : ∃ a b : F, (c : K) = (a : K) ^ 2 + t * (b : K) ^ 2 := by
    refine IntermediateField.adjoin_induction (F := k) (s := ({t} : Set K))
      (motive := fun z _ => ∃ a b : F, z = (a : K) ^ 2 + t * (b : K) ^ 2)
      ?_ ?_ ?_ ?_ ?_ c.property
    · intro z hz
      have hz' : z = t := Set.mem_singleton_iff.mp hz
      subst z
      exact ⟨0, 1, by simp⟩
    · intro z
      obtain ⟨d, hd⟩ := hperfect z
      refine ⟨algebraMap k F d, 0, ?_⟩
      simpa only [IntermediateField.coe_algebraMap_apply, IntermediateField.coe_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, map_pow] using
        congrArg (algebraMap k K) hd
    · intro z w _ _ hz hw
      obtain ⟨a, b, ha⟩ := hz
      obtain ⟨c, d, hc⟩ := hw
      refine ⟨a + c, b + d, ?_⟩
      rw [ha, hc]
      simp only [IntermediateField.coe_add, hadd]
      ring
    · intro z hz hrep
      by_cases hzero : z = 0
      · exact ⟨0, 0, by simp [hzero]⟩
      obtain ⟨a, b, hab⟩ := hrep
      let w : F := ⟨z, hz⟩
      refine ⟨a * w⁻¹, b * w⁻¹, ?_⟩
      change z⁻¹ = ((a : K) * z⁻¹) ^ 2 + t * ((b : K) * z⁻¹) ^ 2
      calc
        z⁻¹ = z⁻¹ * (z * z⁻¹) := by rw [mul_inv_cancel₀ hzero, mul_one]
        _ = z * z⁻¹ ^ 2 := by ring
        _ = ((a : K) ^ 2 + t * (b : K) ^ 2) * z⁻¹ ^ 2 :=
          congrArg (fun r : K => r * z⁻¹ ^ 2) hab
        _ = _ := by ring
    · intro z w _ _ hz hw
      obtain ⟨a, b, ha⟩ := hz
      obtain ⟨c, d, hc⟩ := hw
      refine ⟨a * c + τ * b * d, a * d + b * c, ?_⟩
      rw [ha, hc]
      simp only [IntermediateField.coe_add, IntermediateField.coe_mul, hτ, hadd]
      ring
  let ι := Fin (Module.finrank F K)
  let e : Module.Basis ι F K := Module.finBasis F K
  let v : ι → K := fun i => e i ^ 2
  let L : (ι → F) → K := fun a => ∑ i, (a i : K) * e i
  have hsum (a : ι → F) : L a ^ 2 = ∑ i, (a i : K) ^ 2 * v i := by
    change (∑ i, (a i : K) * e i) ^ 2 = _
    rw [sum_pow_char]
    simp only [mul_pow, v]
  have hexpand (c a b : ι → F)
      (hc : ∀ i, (c i : K) = (a i : K) ^ 2 + t * (b i : K) ^ 2) :
      (∑ i, c i • v i) = L a ^ 2 + t * L b ^ 2 := by
    rw [hsum, hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (c i : K) * v i = _
    rw [hc i]
    ring
  have hL (a : ι → F) (ha : L a = 0) : ∀ i, a i = 0 :=
    Fintype.linearIndependent_iff.mp e.linearIndependent a (by exact ha)
  have hv : LinearIndependent F v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    choose a b hab using fun i => hcoeff (c i)
    have hrel : L a ^ 2 + t * L b ^ 2 = 0 := (hexpand c a b hab).symm.trans hc
    have hd := congrArg (fun z : K => D z) hrel
    change D (L a ^ 2 + t * L b ^ 2) = D 0 at hd
    rw [hder, D.map_zero] at hd
    have hb : L b = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hd).resolve_left ht)
    have ha : L a = 0 := sq_eq_zero_iff.mp (by simpa [hb] using hrel)
    intro i
    apply Subtype.ext
    change (c i : K) = ((0 : F) : K)
    rw [hab i, hL a ha i, hL b hb i]
    simp
  let e₂ : Module.Basis ι F K :=
    basisOfLinearIndependentOfCardEqFinrank' v hv (Fintype.card_fin _)
  have he₂ : (⇑e₂ : ι → K) = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank' v hv (Fintype.card_fin _)
  let c : ι → F := fun i => e₂.repr x i
  choose a b hab using fun i => hcoeff (c i)
  have hxsum : (∑ i, c i • v i) = x := by
    rw [← he₂]
    exact e₂.sum_repr x
  have hx : x = L a ^ 2 + t * L b ^ 2 := hxsum.symm.trans (hexpand c a b hab)
  constructor
  · refine ⟨(L a, L b), hx, ?_⟩
    rintro ⟨p, q⟩ hpq
    change x = p ^ 2 + t * q ^ 2 at hpq
    have heq := hpq.symm.trans hx
    have hd := congrArg (fun z : K => D z) heq
    change D (p ^ 2 + t * q ^ 2) = D (L a ^ 2 + t * L b ^ 2) at hd
    rw [hder, hder] at hd
    have hq : q = L b := hsquare_inj (mul_left_cancel₀ ht hd)
    rw [hq] at heq
    exact Prod.ext (hsquare_inj (add_right_cancel heq)) hq
  · intro u hu
    have hsix : D (u ^ 6) = 0 := by
      rw [show u ^ 6 = (u ^ 3) ^ 2 by rw [← pow_mul]]
      exact hsq _
    have hprod : D (u ^ 6 * x) = u ^ 6 * D x := by
      rw [D.leibniz, hsix]
      simp [smul_eq_mul]
    refine ⟨hprod, ?_⟩
    rw [hprod]
    constructor
    · intro hzero
      have hdx := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 6 hu)
      rw [hx, hder] at hdx
      have hb : L b = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hdx).resolve_left ht)
      exact ⟨L a, by simpa [hb] using hx⟩
    · rintro ⟨y, hy⟩
      rw [hy, hsq, mul_zero]
