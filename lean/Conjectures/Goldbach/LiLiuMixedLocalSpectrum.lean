import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring

open scoped ComplexConjugate

theorem Conjectures.Goldbach.LiLiuMixedLocalSpectrum : (by
  classical
  exact ∀ (H : ℕ) [NeZero H] (a b : ℕ → ℝ),
    let F := fun (v : ℕ → ℝ) (k : ZMod H) =>
      ∑ j ∈ Finset.range H, (v j : ℂ) * ZMod.stdAddChar (k * (j : ZMod H))
    let M := (∑ j ∈ Finset.range H, a j) * (∑ j ∈ Finset.range H, b j)
    let R := ∑ j ∈ Finset.range H, a j * b j
    (∑ k ∈ (Finset.univ : Finset (ZMod H)).erase 0,
      (‖F a k + F b k‖ ^ 2 - ‖F a k - F b k‖ ^ 2)) =
      4 * ((H : ℝ) * R - M)) := by
  classical
  intro H inst a b F M R
  have pair (v w : ℕ → ℝ) :
      (∑ k : ZMod H, F v k * conj (F w k)) =
        (H : ℂ) * ↑(∑ j ∈ Finset.range H, v j * w j) := by
    have term (i j : ℕ) (k : ZMod H) :
        ((v i : ℂ) * ZMod.stdAddChar (k * (i : ZMod H))) *
          conj ((w j : ℂ) * ZMod.stdAddChar (k * (j : ZMod H))) =
        ((v i : ℂ) * (w j : ℂ)) *
          ZMod.stdAddChar (k * ((i : ZMod H) - (j : ZMod H))) := by
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
        mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
    simp only [F, map_sum, Finset.sum_mul_sum, term, Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar H)]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp only [sub_self, ite_true, ZMod.card]
      exact mul_comm _ _
    · intro j hj hji
      have hne : (i : ZMod H) ≠ (j : ZMod H) := by
        intro heq
        apply hji
        simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using
          congrArg ZMod.val heq.symm
      rw [ite_eq_right (sub_ne_zero.mpr hne), Nat.cast_zero, mul_zero]
  have pol (x y : ℂ) :
      ((‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 : ℝ) : ℂ) = 2 * (x * conj y + y * conj x) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_pow, ← Complex.mul_conj',
      map_add, map_sub]
    ring
  have zeroMode (v : ℕ → ℝ) : F v 0 = ↑(∑ j ∈ Finset.range H, v j) := by
    simp [F, AddChar.map_zero_eq_one, Complex.ofReal_sum]
  have swap : (∑ j ∈ Finset.range H, b j * a j) = R :=
    Finset.sum_congr rfl fun j _ => mul_comm (b j) (a j)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, Complex.ofReal_sum]
  simp_rw [pol]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, pair a b, pair b a, swap,
    zeroMode a, zeroMode b, Complex.conj_ofReal, Complex.conj_ofReal]
  dsimp only [M, R]
  push_cast
  ring
