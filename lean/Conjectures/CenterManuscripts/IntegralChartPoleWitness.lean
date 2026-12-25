import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Valuation.LocalSubring

open MvPolynomial

theorem Conjectures.CenterManuscripts.IntegralChartPoleWitness : (by
  classical
  exact ∀ (L : Type) [Field L] [IsAlgClosed L] (f d g : MvPolynomial (Fin 2) L), Irreducible f → ∀ u v : Fin 2 → L, MvPolynomial.aeval u f = 0 → MvPolynomial.aeval v f = 0 → MvPolynomial.aeval u d ≠ 0 → MvPolynomial.aeval v d ≠ 0 → MvPolynomial.aeval u g / MvPolynomial.aeval u d ≠ MvPolynomial.aeval v g / MvPolynomial.aeval v d → ∃ (F : Type) (_hF : Field F) (_hL : Algebra L F) (w : Fin 2 → F), IntermediateField.adjoin L (Set.range w) = ⊤ ∧ (∀ q : MvPolynomial (Fin 2) L, MvPolynomial.aeval w q = 0 ↔ f ∣ q) ∧ MvPolynomial.aeval w d ≠ 0 ∧ ∃ v : Subalgebra L F, v ≠ ⊤ ∧ (∀ x : F, x ∈ v ∨ x⁻¹ ∈ v) ∧ MvPolynomial.aeval w g / MvPolynomial.aeval w d ∉ v) := by
  classical
  intro L _ _ f d g hf u v hfu hfv hdu hdv hne
  let I : Ideal (MvPolynomial (Fin 2) L) := Ideal.span {f}
  letI : I.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  let A := MvPolynomial (Fin 2) L ⧸ I
  let F := FractionRing A
  let φ : MvPolynomial (Fin 2) L →ₐ[L] F :=
    (IsScalarTower.toAlgHom L A F).comp (Ideal.Quotient.mkₐ L I)
  let w : Fin 2 → F := φ ∘ X
  have heval (q : MvPolynomial (Fin 2) L) :
      aeval w q = algebraMap A F (Ideal.Quotient.mk I q) :=
    DFunLike.congr_fun (MvPolynomial.aeval_unique φ).symm q
  have hker (q : MvPolynomial (Fin 2) L) : aeval w q = 0 ↔ f ∣ q := by
    rw [heval, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  have specialize (p : Fin 2 → L) (hp : aeval p f = 0)
      (q : MvPolynomial (Fin 2) L) (hq : aeval w q = 0) : aeval p q = 0 := by
    obtain ⟨r, rfl⟩ := (hker q).mp hq
    rw [map_mul, hp, zero_mul]
  have hd : aeval w d ≠ 0 := fun h => hdu (specialize u hfu d h)
  refine ⟨F, inferInstance, inferInstance, w, ?_, hker, hd, ?_⟩
  · let E := IntermediateField.adjoin L (Set.range w)
    have hmem (a : A) : algebraMap A F a ∈ E := by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← heval]
      induction q using MvPolynomial.induction_on with
      | C c =>
        rw [aeval_C]
        exact E.algebraMap_mem c
      | add p q hp hq =>
        rw [map_add]
        exact E.add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, aeval_X]
        exact E.mul_mem hp (IntermediateField.subset_adjoin L (Set.range w) ⟨i, rfl⟩)
    apply top_unique
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
    exact E.div_mem (hmem a) (hmem b)
  · let x := aeval w g / aeval w d
    have hx : x ∉ (integralClosure L F).toSubring := by
      intro hx
      obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
        (k := L) (K := integralClosure L F)).2 ⟨x, hx⟩
      have hc' : algebraMap L F c = x :=
        congrArg (fun t : integralClosure L F => (t : F)) hc
      have hrel : aeval w (g - C c * d) = 0 := by
        rw [map_sub, map_mul, aeval_C, sub_eq_zero]
        exact (div_eq_iff hd).mp hc'.symm
      have value (p : Fin 2 → L) (hp : aeval p f = 0) (hpd : aeval p d ≠ 0) :
          aeval p g / aeval p d = c := by
        have h := specialize p hp _ hrel
        rw [map_sub, map_mul, aeval_C, sub_eq_zero] at h
        exact (div_eq_iff hpd).mpr h
      exact hne ((value u hfu hdu).trans (value v hfv hdv).symm)
    obtain ⟨V, hV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
    let B : Subalgebra L F :=
      { V.toSubring.toSubsemiring with
        algebraMap_mem' := fun c => hV ((integralClosure L F).algebraMap_mem c) }
    refine ⟨B, ?_, V.mem_or_inv_mem, hxV⟩
    intro hB
    apply hxV
    change x ∈ B
    rw [hB]
    exact Algebra.mem_top
