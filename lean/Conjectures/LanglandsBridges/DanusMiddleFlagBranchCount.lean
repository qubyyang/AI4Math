import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

theorem Conjectures.LanglandsBridges.DanusMiddleFlagBranchCount : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (a b c : k)
      (rhs : k → Fin 12 → k) (u : k) (last : k → k),
      a ≠ 0 → (∀ z, rhs z 5 + rhs z 6 = a*z^2 + b*z + c) →
      let L := fun x : Fin 13 → k =>
        (![x 0,x 1,x 2,x 3,x 4,x 5,x 5,x 6+x 7,x 8,x 9,x 10,x 11] : Fin 12 → k)
      let S := {p : k × (Fin 13 → k) | L p.2 = rhs p.1 ∧ p.2 6 = u ∧ p.2 12 = last p.1}
      (∃ e : S ≃ {z : k // a*z^2 + b*z + c = 0},
        ∀ p, (e p).val = p.val.1) ∧ S.Finite ∧ S.ncard ≤ 2) := by
  classical
  intro k _ _ a b c rhs u last ha hsum L S
  let R : Set k := {z | a * z ^ 2 + b * z + c = 0}
  have hdouble (x : k) : x + x = 0 := by
    rw [← two_mul, CharP.ofNat_eq_zero k 2, zero_mul]
  have haddTwice (x y : k) : x + (x + y) = y := by
    rw [← add_assoc, hdouble, zero_add]
  have hrow (p : S) (i : Fin 12) : L p.val.2 i = rhs p.val.1 i := by
    have hp : L p.val.2 = rhs p.val.1 := p.property.1
    exact congrFun hp i
  let toRoot (p : S) : R := by
    refine ⟨p.val.1, ?_⟩
    have h5 : p.val.2 5 = rhs p.val.1 5 := hrow p 5
    have h6 : p.val.2 5 = rhs p.val.1 6 := hrow p 6
    change a * p.val.1 ^ 2 + b * p.val.1 + c = 0
    rw [← hsum p.val.1, ← h5, ← h6]
    exact hdouble _
  let fill (z : k) : Fin 13 → k :=
    ![rhs z 0, rhs z 1, rhs z 2, rhs z 3, rhs z 4, rhs z 5,
      u, u + rhs z 7, rhs z 8, rhs z 9, rhs z 10, rhs z 11, last z]
  let fromRoot (z : R) : S := by
    have hsum0 : rhs z.val 5 + rhs z.val 6 = 0 :=
      (hsum z.val).trans z.property
    have h56 : rhs z.val 5 = rhs z.val 6 := by
      simpa only [hsum0, add_zero] using haddTwice (rhs z.val 5) (rhs z.val 6)
    have h7 : u + (u + rhs z.val 7) = rhs z.val 7 := haddTwice u _
    refine ⟨(z.val, fill z.val), ?_⟩
    change L (fill z.val) = rhs z.val ∧ fill z.val 6 = u ∧ fill z.val 12 = last z.val
    refine ⟨?_, rfl, rfl⟩
    funext i
    fin_cases i <;> first | rfl | exact h56 | exact h7
  let e : S ≃ R :=
    { toFun := toRoot
      invFun := fromRoot
      left_inv := by
        intro p
        have h6 : p.val.2 6 = u := p.property.2.1
        have h12 : p.val.2 12 = last p.val.1 := p.property.2.2
        have h7 : p.val.2 7 = u + rhs p.val.1 7 := by
          have hi : p.val.2 6 + p.val.2 7 = rhs p.val.1 7 := hrow p 7
          rw [h6] at hi
          calc
            p.val.2 7 = u + (u + p.val.2 7) := (haddTwice u _).symm
            _ = u + rhs p.val.1 7 := congrArg (fun y => u + y) hi
        refine Subtype.ext (Prod.ext rfl ?_)
        change fill p.val.1 = p.val.2
        funext i
        fin_cases i
        · exact (hrow p 0).symm
        · exact (hrow p 1).symm
        · exact (hrow p 2).symm
        · exact (hrow p 3).symm
        · exact (hrow p 4).symm
        · exact (hrow p 5).symm
        · exact h6.symm
        · exact h7.symm
        · exact (hrow p 8).symm
        · exact (hrow p 9).symm
        · exact (hrow p 10).symm
        · exact (hrow p 11).symm
        · exact h12.symm
      right_inv := fun _ => Subtype.ext rfl }
  let q : Polynomial k :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hdegree : q.natDegree = 2 := Polynomial.natDegree_quadratic ha
  have hq : q ≠ 0 := by
    intro h
    simpa [h] using hdegree
  have hroots : R = (q.roots.toFinset : Set k) := by
    apply Set.ext
    intro z
    change (a * z ^ 2 + b * z + c = 0) ↔ z ∈ q.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
    change (a * z ^ 2 + b * z + c = 0) ↔ q.eval z = 0
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X_pow, Polynomial.eval_X]
  refine ⟨⟨e, fun _ => rfl⟩, ?_, ?_⟩
  · rw [← Set.encard_lt_top_iff, Set.encard_congr e, hroots]
    exact (Finset.finite_toSet _).encard_lt_top
  · rw [Set.ncard_congr' e, hroots, Set.ncard_coe_finset]
    calc
      q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le q.roots
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ 2 := hdegree.le
