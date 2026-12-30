import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Order

theorem Conjectures.LanglandsBridges.DanusPeriodicBlockPrefix : (by
  classical
  exact
    ∀ (s : ℕ → Fin 8 → ℤ),
      let w := fun (i j : Fin 8) => if j = i then (1 : ℤ) else 0
      s 0 = w 3 → s 1 = w 5 - w 3 → s 2 = 2 • w 6 - w 5 →
      (∀ n, s (n+3) = s n) →
      ∀ m : ℕ, let p := ∑ i ∈ Finset.range m, s i
        p = (2*(m/3)) • w 6 + (if m % 3 = 0 then 0 else if m % 3 = 1 then w 3 else w 5) ∧
        (∀ j, 0 ≤ p j) ∧ p 3 + p 5 ≤ 1 ∧
        4*p 3 + 6*p 5 + 4*p 6 = 2*(m : ℤ) + 2*↑((m+2)/3 : ℕ)) := by
  intro s w hs0 hs1 hs2 hper m p
  let partialSum (n : ℕ) := ∑ i ∈ Finset.range n, s i
  have hstep (n : ℕ) : partialSum (n + 1) = partialSum n + s n :=
    Finset.sum_range_succ s n
  have hshift (k r : ℕ) : s (3 * k + r) = s r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 3 * k.succ + r = (3 * k + r) + 3 by omega, hper, ih]
  have hfirst (k : ℕ) : s (3 * k) = w 3 := by
    simpa only [Nat.add_zero] using (hshift k 0).trans hs0
  have hsecond (k : ℕ) : s (3 * k + 1) = w 5 - w 3 :=
    (hshift k 1).trans hs1
  have hthird (k : ℕ) : s (3 * k + 1 + 1) = 2 • w 6 - w 5 := by
    simpa only [Nat.add_assoc] using (hshift k 2).trans hs2
  have hfull (k : ℕ) : partialSum (3 * k) = (2 * k) • w 6 := by
    induction k with
    | zero => simp [partialSum]
    | succ k ih =>
      rw [show 3 * k.succ = 3 * k + 1 + 1 + 1 by omega,
        hstep (3 * k + 1 + 1), hstep (3 * k + 1), hstep (3 * k),
        ih, hfirst k, hsecond k, hthird k,
        show 2 * k.succ = 2 * k + 2 by omega, add_nsmul] <;> abel
  let k := m / 3
  let r := m % 3
  have hm : m = 3 * k + r := by
    simpa only [k, r, Nat.add_comm] using (Nat.mod_add_div m 3).symm
  have hrange : r < 3 := Nat.mod_lt m (by decide)
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hp : p = (2 * k) • w 6 + (if r = 0 then 0 else if r = 1 then w 3 else w 5) := by
    calc
      p = partialSum (3 * k + r) := congrArg partialSum hm
      _ = _ := by
        rcases hcases with h | h | h
        · simpa [h] using hfull k
        · rw [h, hstep (3 * k), hfull k, hfirst k] <;> simp
        · rw [h]
          change partialSum (3 * k + 1 + 1) = _
          rw [hstep (3 * k + 1), hstep (3 * k), hfull k, hfirst k, hsecond k]
          simp <;> abel
  have heval (j : Fin 8) :
      p j = (2 * (k : ℤ)) * w 6 j +
        (if r = 0 then 0 else if r = 1 then w 3 j else w 5 j) := by
    rcases hcases with h | h | h <;>
      simp [hp, h, Pi.add_apply, Pi.smul_apply, Int.nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hw (i j : Fin 8) : 0 ≤ w i j := by
    by_cases h : j = i <;> simp [w, h]
  have h35 : (3 : Fin 8) ≠ 5 := by decide
  have h36 : (3 : Fin 8) ≠ 6 := by decide
  have h56 : (5 : Fin 8) ≠ 6 := by decide
  have hp3 : p 3 = (if r = 0 then 0 else if r = 1 then 1 else 0) := by
    simp [heval, w, h35, h36]
  have hp5 : p 5 = (if r = 0 then 0 else if r = 1 then 0 else 1) := by
    simp [heval, w, h35.symm, h56]
  have hp6 : p 6 = 2 * (k : ℤ) := by
    simp [heval, w, h36.symm, h56.symm]
  have hceil : (m + 2) / 3 = k + (if r = 0 then 0 else 1) := by
    rcases hcases with h | h | h <;> simp [h] <;> omega
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro j
    have hbase : 0 ≤ (2 * (k : ℤ)) * w 6 j :=
      mul_nonneg (by omega) (hw 6 j)
    have htail : 0 ≤ (if r = 0 then 0 else if r = 1 then w 3 j else w 5 j) := by
      rcases hcases with h | h | h
      · simp [h]
      · simpa [h] using hw 3 j
      · simpa [h] using hw 5 j
    rw [heval j]
    exact add_nonneg hbase htail
  · rcases hcases with h | h | h <;> simp [hp3, hp5, h] <;> omega
  · rcases hcases with h | h | h <;>
      simp [hp3, hp5, hp6, hceil, h, Nat.cast_add] <;> omega
