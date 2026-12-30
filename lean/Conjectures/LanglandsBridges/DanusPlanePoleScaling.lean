import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation

theorem Conjectures.LanglandsBridges.DanusPlanePoleScaling : (by
  classical
  exact
    ∀ (k : Type) [Field k] [Infinite k] [CharP k 3] (x y l m z : k) (F : MvPolynomial (Fin 5) k),
      let P := fun t : k => (![x,y,t*l,t*m,t^2*z] : Fin 5 → k)
      let Q := fun t : k => (![0,0,l,m,t^3*z] : Fin 5 → k)
      ∀ A ∈ ({P,Q} : Set (k → Fin 5 → k)), MvPolynomial.eval (A 0) F ≠ 0 →
        Set.Finite {t : k | MvPolynomial.eval (A t) F = 0} ∧
        (∀ D : Finset k, ∃ t : kˣ, t.val ∉ D ∧ MvPolynomial.eval (A t.val) F ≠ 0)) := by
  classical
  intro k _ _ _ x y l m z F P Q A hA h0
  have hempty (t : k) : Polynomial.eval t ∘ (![] : Fin 0 → Polynomial k) = ![] :=
    Matrix.empty_eq _
  obtain ⟨G, hG⟩ : ∃ G : Fin 5 → Polynomial k, ∀ t : k, Polynomial.eval t ∘ G = A t := by
    rcases Set.mem_insert_iff.mp hA with hP | hQ
    · refine ⟨![Polynomial.C x, Polynomial.C y, Polynomial.X * Polynomial.C l,
        Polynomial.X * Polynomial.C m, Polynomial.X ^ 2 * Polynomial.C z], ?_⟩
      intro t
      simp only [hP, P, Matrix.vecCons, Fin.comp_cons, hempty, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow]
    · have hQ' : A = Q := Set.mem_singleton_iff.mp hQ
      refine ⟨![0, 0, Polynomial.C l, Polynomial.C m, Polynomial.X ^ 3 * Polynomial.C z], ?_⟩
      intro t
      simp only [hQ', Q, Matrix.vecCons, Fin.comp_cons, hempty, Polynomial.eval_zero,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow]
  let p : Polynomial k := MvPolynomial.eval₂Hom Polynomial.C G F
  have heval (t : k) : p.eval t = MvPolynomial.eval (A t) F := by
    have hC : (Polynomial.evalRingHom t).comp (Polynomial.C : k →+* Polynomial k) =
        RingHom.id k := by
      apply RingHom.ext
      intro a
      change (Polynomial.C a).eval t = a
      exact Polynomial.eval_C
    change Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C G F) =
      MvPolynomial.eval (A t) F
    rw [MvPolynomial.map_eval₂Hom, hC]
    change MvPolynomial.eval (Polynomial.eval t ∘ G) F = MvPolynomial.eval (A t) F
    rw [hG t]
  have hp : p ≠ 0 := by
    intro hp0
    exact h0 (by rw [← heval 0, hp0, Polynomial.eval_zero])
  let roots := p.roots.toFinset
  have hroots (t : k) : t ∈ roots ↔ MvPolynomial.eval (A t) F = 0 := by
    change t ∈ p.roots.toFinset ↔ _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def, heval]
  refine ⟨roots.finite_toSet.subset ?_, ?_⟩
  · intro t ht
    exact (hroots t).2 ht
  · intro D
    obtain ⟨t, ht⟩ := (insert 0 (D ∪ roots)).exists_notMem
    simp only [Finset.mem_insert, Finset.mem_union, hroots, not_or] at ht
    exact ⟨Units.mk0 t ht.1, ht.2.1, ht.2.2⟩
