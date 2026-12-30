import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Commute
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusGradedCyclicReduction : (by
  classical
  exact
    ∀ (k A X : Type) [Field k] [Ring A] [Algebra k A] (a : X → A)
      (w : X → ℕ),
      let deg := fun l : List X => (l.map w).sum
      let P := fun l : List X => (l.map a).prod
      let C := fun (u v : List X) =>
        P u * P v - ((-1 : k)^(deg u * deg v)) • (P v * P u)
      Submodule.span k {z | ∃ u v, C u v = z} =
        Submodule.span k {z | ∃ x v, C [x] v = z}) := by
  intro k A X _ _ _ a w deg P C
  have deg_append (u v : List X) : deg (u ++ v) = deg u + deg v := by
    simp only [deg, List.map_append, List.sum_append]
  have prod_append (u v : List X) : P (u ++ v) = P u * P v := by
    simp only [P, List.map_append, List.prod_append]
  have sign_mul (i j n : ℕ) :
      (-1 : k) ^ (i * (j + n)) * (-1 : k) ^ (j * (n + i)) =
        (-1 : k) ^ ((i + j) * n) := by
    have exponents : i * (j + n) + j * (n + i) = (i + j) * n + 2 * (i * j) := by
      ring
    rw [← pow_add, exponents, pow_add, pow_mul (-1 : k) 2 (i * j),
      neg_one_sq, one_pow, mul_one]
  have hrotate (x : X) (u v : List X) :
      C ([x] ++ u) v =
        C [x] (u ++ v) +
          ((-1 : k) ^ (deg [x] * (deg u + deg v))) • C u (v ++ [x]) := by
    simp only [C, deg_append, prod_append, mul_assoc, smul_sub, smul_smul,
      sign_mul, sub_add_sub_cancel]
  let S : Submodule k A := Submodule.span k {z | ∃ x v, C [x] v = z}
  have mem_span (u : List X) : ∀ v : List X, C u v ∈ S := by
    induction u with
    | nil =>
        intro v
        have hnil : C [] v = 0 := by
          simp only [C, deg, P, List.map_nil, List.sum_nil, List.prod_nil,
            zero_mul, pow_zero, one_smul, one_mul, mul_one, sub_self]
        rw [hnil]
        exact S.zero_mem
    | cons x u ih =>
        intro v
        have hx : C [x] (u ++ v) ∈ S := by
          apply Submodule.subset_span
          exact ⟨x, u ++ v, rfl⟩
        change C ([x] ++ u) v ∈ S
        rw [hrotate x u v]
        exact S.add_mem hx (S.smul_mem _ (ih (v ++ [x])))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨u, v, rfl⟩
    exact mem_span u v
  · apply Submodule.span_le.mpr
    rintro z ⟨x, v, rfl⟩
    apply Submodule.subset_span
    exact ⟨[x], v, rfl⟩
