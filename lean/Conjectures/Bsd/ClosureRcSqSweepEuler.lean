import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega

open Conjectures.Bsd.RcSqVfMega.NSA Conjectures.Bsd.RcSqVfMega.Growth

theorem Conjectures.Bsd.ClosureRcSqSweepEuler : (∀ [Conjectures.Bsd.RcSqVfMega.SQ.Soundness] [Conjectures.Bsd.RcSqVfMega.SQ.Tight], Conjectures.Bsd.RcSqVfMega.SQ.SweepStatementAndEuler) := by
  intro _ _
  unfold Conjectures.Bsd.RcSqVfMega.SQ.SweepStatementAndEuler
  intro z k I inst q u d paid _ collect hp
  let B : HReal := max 2 |k.g.v|
  have hB : 2 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  let Small (x : HReal) : Prop := ∀ n : ℕ, B ^ n * x < 1
  have down : ∀ {x y : HReal}, Small y → x ≤ y → Small x := by
    intro x y hy hxy n
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxy (pow_nonneg hB0 n)) (hy n)
  have smallZero : Small 0 := by
    intro n
    rw [mul_zero]
    exact zero_lt_one
  have ofAlmost : ∀ {x y : HReal}, AlmostLE k.g.v x y → Small (x - y) := by
    intro x y h n
    have ht : B ^ n * |max (x - y) 0| < 1 := by
      apply lt_of_not_ge
      intro hge
      apply h
      exact ⟨n, by rw [abs_one]; exact hge⟩
    rw [abs_of_nonneg (le_max_right (x - y) 0)] at ht
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hB0 n)) ht
  have toAlmost : ∀ {x y : HReal}, Small (x - y) → AlmostLE k.g.v x y := by
    intro x y h
    rintro ⟨n, hn⟩
    change |(1 : HReal)| ≤ B ^ n * |max (x - y) 0| at hn
    rw [abs_one, abs_of_nonneg (le_max_right (x - y) 0)] at hn
    rcases le_total 0 (x - y) with hpos | hneg
    · rw [max_eq_left hpos] at hn
      exact (h n).not_ge hn
    · rw [max_eq_right hneg] at hn
      exact (smallZero n).not_ge hn
  have smallAdd : ∀ {x y : HReal}, Small x → Small y → Small (x + y) := by
    intro x y hx hy n
    have ht := add_lt_add (hx (n + 1)) (hy (n + 1))
    rw [← mul_add, pow_succ', mul_assoc] at ht
    apply lt_of_not_ge
    intro hge
    have hb := mul_le_mul_of_nonneg_left hge hB0
    rw [mul_one] at hb
    exact ht.not_ge (le_trans (by simpa only [one_add_one_eq_two] using hB) hb)
  have smallMul : ∀ {a x : HReal}, 0 ≤ a → k.g.Mod a → Small x → Small (a * x) := by
    intro a x ha hm hx
    rcases le_total x 0 with hneg | hpos
    · exact down smallZero (mul_nonpos_of_nonneg_of_nonpos ha hneg)
    obtain ⟨m, hm'⟩ := hm
    rw [abs_one, mul_one, abs_of_nonneg ha] at hm'
    intro n
    have ht := hx (n + m)
    rw [pow_add, mul_assoc] at ht
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm' hpos) (pow_nonneg hB0 n)) ht
  have smallSum (f : I → HReal) (hf : ∀ i, Small (f i)) (s : Finset I) :
      Small (∑ i ∈ s, f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using smallZero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact smallAdd (hf i) ih
  have ledger (i : I) : Small
      ((q.α i).val * ((u.expense i (d i)).val + (u.credit i).val) +
        (q.p i).val * (q.ν i).val * (q.μ i).val -
        ((q.α i).val * (u.burden i).val +
          (q.p i).val * (2 * (q.j i).val + 3 * q.κ.val * (z.G.res q.A).val * (q.μ i).val) +
          (u.traceAt d i).val)) := by
    have hv := smallMul (q.α_nn i) (q.α_mod i)
      (smallMul (q.r_nn i) (q.r_mod i) (ofAlmost (q.body_vol_upper i)))
    have hr := ofAlmost (u.restore d paid i)
    apply down (smallAdd hr hv)
    rw [hp i]
    have har := mul_nonneg (q.α_nn i) (q.r_nn i)
    have hc := mul_le_mul_of_nonneg_left (collect i) (q.α_nn i)
    have hs := mul_le_mul_of_nonneg_left (q.self_le i) har
    have hj := mul_nonneg har (q.j_nn i)
    have hk := mul_nonneg har (mul_nonneg (mul_nonneg q.κ_nn q.A_nn) (q.μ_nn i))
    linarith only [hc, hs, hj, hk]
  have total := smallSum _ ledger Finset.univ
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at total
  apply toAlmost
  apply down (smallAdd (ofAlmost (u.allowance paid)) total)
  rw [u.trace_eq d]
  linarith only [q.slack_ge]
