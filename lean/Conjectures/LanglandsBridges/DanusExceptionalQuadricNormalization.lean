import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusExceptionalQuadricNormalization : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] (a b : Fin 8 → k) (c : k),
      let V := (Fin 8 → k) × (Fin 8 → k) × k
      let Q := fun x : V => (∑ i, x.1 i*x.2.1 i) + x.2.2^2 + x.2.2
      ∃ u : V, ∀ x : V,
        Q (x+u) = Q x + (∑ i, (a i*x.1 i + b i*x.2.1 i)) + c) := by
  classical
  intro k _ _ _ a b c
  let offset : k := c - ∑ i, b i * a i
  let p : Polynomial k := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (-offset)
  have hp : p.degree = 2 := by
    simpa only [p, Polynomial.C_1, one_mul] using
      (Polynomial.degree_quadratic (a := (1 : k)) (b := (1 : k))
        (c := -offset) one_ne_zero)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p (by
    rw [hp]
    decide)
  have ht' : t ^ 2 + t = offset := by
    apply sub_eq_zero.mp
    simpa only [p, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_add_neg] using ht
  have hconstant : (∑ i, b i * a i) + (t ^ 2 + t) = c := by
    rw [ht']
    change (∑ i, b i * a i) + (c - ∑ i, b i * a i) = c
    ring
  refine ⟨(b, a, t), ?_⟩
  intro x
  change (∑ i, (x.1 i + b i) * (x.2.1 i + a i)) + (x.2.2 + t) ^ 2 + (x.2.2 + t) =
    (∑ i, x.1 i * x.2.1 i) + x.2.2 ^ 2 + x.2.2 +
      (∑ i, (a i * x.1 i + b i * x.2.1 i)) + c
  have hsum :
      (∑ i, (x.1 i + b i) * (x.2.1 i + a i)) =
        (∑ i, x.1 i * x.2.1 i) + (∑ i, (a i * x.1 i + b i * x.2.1 i)) +
          (∑ i, b i * a i) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum, CharTwo.add_sq, ← hconstant]
  ring
