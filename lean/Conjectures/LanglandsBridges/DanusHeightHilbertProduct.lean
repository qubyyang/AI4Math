import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusHeightHilbertProduct : (by
  classical
  exact
    ∀ (k : Type) [Field k] (q : k) (h m : ℕ → ℕ) (n : ℕ),
      (∀ j ∈ Finset.range n, h (j+1) = h (j+2) + m (j+1)) →
      h (n+1) = 0 → (∀ i ≤ n+1, 0 < i → q^i ≠ 1) →
      (∏ j ∈ Finset.range n, ((1-q^(j+2))/(1-q^(j+1)))^(h (j+1))) =
        (∏ j ∈ Finset.range n, (1-q^(j+2))^(m (j+1))) / (1-q)^(h 1)) := by
  intro k inst q h m n hstep hlast hq
  let a (j : ℕ) : k := (1 - q ^ (j + 1)) ^ (h (j + 1))
  let b (j : ℕ) : k := (1 - q ^ (j + 2)) ^ (m (j + 1))
  let f (j : ℕ) : k := ((1 - q ^ (j + 2)) / (1 - q ^ (j + 1))) ^ (h (j + 1))
  have ha (j : ℕ) (hj : j ≤ n) : a j ≠ 0 := by
    change (1 - q ^ (j + 1)) ^ (h (j + 1)) ≠ 0
    exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (hq (j + 1) (Nat.succ_le_succ hj) (Nat.succ_pos j))))
  have hfactor (j : ℕ) (hj : j < n) : f j * a j = b j * a (j + 1) := by
    calc
      f j * a j = (1 - q ^ (j + 2)) ^ (h (j + 1)) := by
        dsimp only [f]
        rw [div_pow]
        exact div_mul_cancel₀ _ (ha j (Nat.le_of_lt hj))
      _ = b j * a (j + 1) := by
        rw [hstep j (Finset.mem_range.mpr hj)]
        exact (pow_add (1 - q ^ (j + 2)) (h (j + 2)) (m (j + 1))).trans (mul_comm _ _)
  have hprod (r : ℕ) (hr : r ≤ n) :
      (∏ j ∈ Finset.range r, f j) * a 0 = (∏ j ∈ Finset.range r, b j) * a r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hlt : r < n := Nat.lt_of_succ_le hr
      rw [Finset.prod_range_succ f r, Finset.prod_range_succ b r]
      calc
        ((∏ j ∈ Finset.range r, f j) * f r) * a 0 =
            ((∏ j ∈ Finset.range r, f j) * a 0) * f r := mul_right_comm _ _ _
        _ = ((∏ j ∈ Finset.range r, b j) * a r) * f r := by
          rw [ih (Nat.le_of_lt hlt)]
        _ = ((∏ j ∈ Finset.range r, b j) * b r) * a (r + 1) := by
          rw [mul_assoc, mul_comm (a r) (f r), hfactor r hlt, ← mul_assoc]
  have ha_last : a n = 1 := by
    simp only [a, hlast, pow_zero]
  have hmul := hprod n (Nat.le_refl n)
  rw [ha_last, mul_one] at hmul
  have hdiv := (eq_div_iff (ha 0 (Nat.zero_le n))).2 hmul
  simpa only [f, b, a, Nat.zero_add, pow_one] using hdiv
