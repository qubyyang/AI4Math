import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.IntervalCases

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusAdjointWindowRank : (by
  classical
  exact
    ∀ (I : Type) [Fintype I] (a b : I → ℤ),
      (∀ i, 0 ≤ a i ∧ a i ≤ 2 ∧ |b i| ≤ 2) →
      (∑ i, a i) = 34 → (∑ i, b i) = 18 →
      let W := fun w : I → ℤ =>
        Finset.univ.filter (fun p : I × Bool × Fin 4 =>
          (p.2.2.val : ℤ) < (if p.2.1 then w p.1 else -w p.1))
      (W a).card = 34 ∧ 52 ≤ (W (a+b)).card) := by
  classical
  intro I inst a b h ha hb W
  have windowCount (x : ℤ) (hl : -4 ≤ x) (hu : x ≤ 4) :
      (∑ q : Bool × Fin 4,
        if (q.2.val : ℤ) < (if q.1 then x else -x) then (1 : ℤ) else 0) = |x| := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four]
    interval_cases x <;> first | decide | norm_num
  have card_eq_sum_abs (w : I → ℤ) (hw : ∀ i, -4 ≤ w i ∧ w i ≤ 4) :
      ((W w).card : ℤ) = ∑ i, |w i| := by
    dsimp only [W]
    rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => windowCount (w i) (hw i).1 (hw i).2
  have haBounds (i : I) : -4 ≤ a i ∧ a i ≤ 4 := by
    obtain ⟨h0, h2, _⟩ := h i
    omega
  have habBounds (i : I) : -4 ≤ (a + b) i ∧ (a + b) i ≤ 4 := by
    obtain ⟨h0, h2, hbAbs⟩ := h i
    obtain ⟨hbLo, hbHi⟩ := abs_le.mp hbAbs
    change -4 ≤ a i + b i ∧ a i + b i ≤ 4
    omega
  have haCard : ((W a).card : ℤ) = 34 := calc
    ((W a).card : ℤ) = ∑ i, |a i| := card_eq_sum_abs a haBounds
    _ = ∑ i, a i := Finset.sum_congr rfl fun i _ => abs_of_nonneg (h i).1
    _ = 34 := ha
  have habSum : (∑ i, (a + b) i) = 52 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha, hb] <;> decide
  have habCard : (52 : ℤ) ≤ ((W (a + b)).card : ℤ) := calc
    (52 : ℤ) = ∑ i, (a + b) i := habSum.symm
    _ ≤ ∑ i, |(a + b) i| := Finset.sum_le_sum fun i _ => le_abs_self _
    _ = ((W (a + b)).card : ℤ) := (card_eq_sum_abs (a + b) habBounds).symm
  exact ⟨by omega, by omega⟩
