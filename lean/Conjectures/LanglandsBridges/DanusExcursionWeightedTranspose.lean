import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Matrix.Mul

theorem Conjectures.LanglandsBridges.DanusExcursionWeightedTranspose : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] (w : I → kˣ)
      (S : Matrix I I k) (f : I → k) (lam : k),
      let L := fun b : I → k => ∑ i, b i * f i / (w i : k)
      let D : Matrix I I k := Matrix.of fun i j => (w i : k) * S j i / (w j : k)
      ((∀ b, L (S.mulVec b) = lam * L b) ↔ D.mulVec f = lam • f) ∧
        (f ≠ 0 ↔ (∃ b, L b ≠ 0))) := by
  classical
  intro k I _ _ w S f lam L D
  let a : I → k := fun i => f i / (w i : k)
  let c : I → k := fun j => ∑ i, S i j * a i
  let e : I → I → k := fun j i => if i = j then 1 else 0
  have hw (j : I) : (w j : k) ≠ 0 := (w j).ne_zero
  have hL (b : I → k) : L b = ∑ i, b i * a i := by
    simp only [L, a, div_eq_mul_inv, mul_assoc]
  have hAction (b : I → k) : L (S.mulVec b) = ∑ j, b j * c j := by
    rw [hL]
    simp only [Matrix.mulVec_apply_eq_sum, Finset.sum_mul, c, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro i _
    ac_rfl
  have hScalar (b : I → k) : lam * L b = ∑ j, b j * (lam * a j) := by
    rw [hL, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ac_rfl
  have hD (j : I) : (D.mulVec f) j = (w j : k) * c j := by
    simp only [Matrix.mulVec_apply_eq_sum, D, Matrix.of_apply, c, a, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [div_eq_mul_inv]
    ac_rfl
  have hScale (j : I) : (w j : k) * (lam * a j) = (lam • f) j := by
    change (w j : k) * (lam * (f j / (w j : k))) = lam * f j
    calc
      _ = lam * (f j / (w j : k) * (w j : k)) := by ac_rfl
      _ = _ := by rw [div_mul_cancel₀ _ (hw j)]
  have hSingle (g : I → k) (j : I) : (∑ i, e j i * g i) = g j := by
    calc
      _ = e j j * g j := by
        refine Fintype.sum_eq_single j ?_
        intro i hi
        simp [e, hi]
      _ = _ := by simp [e]
  constructor
  · constructor
    · intro h
      funext j
      have hj : c j = lam * a j := by
        simpa only [hAction, hScalar, hSingle] using h (e j)
      rw [hD, hj, hScale]
    · intro h b
      rw [hAction, hScalar]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hj := congrFun h j
      rw [hD, ← hScale j] at hj
      exact congrArg (fun x : k => b j * x) (mul_left_cancel₀ (hw j) hj)
  · constructor
    · intro hf
      apply Classical.byContradiction
      intro hn
      apply hf
      funext j
      change f j = 0
      apply Classical.byContradiction
      intro hj
      apply hn
      refine ⟨e j, ?_⟩
      rw [hL, hSingle a j]
      exact div_ne_zero hj (hw j)
    · intro h hf
      obtain ⟨b, hb⟩ := h
      apply hb
      simp [L, hf]
