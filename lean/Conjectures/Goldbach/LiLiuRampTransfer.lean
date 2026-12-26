import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

theorem Conjectures.Goldbach.LiLiuRampTransfer : (by
  classical
  exact ∀ X : ℕ, 1 < X →
    let W : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) *
      (Real.log X / 3 - Real.log d)
    let H := fun n : ℕ => ∑ d ∈ n.divisors.filter (fun d => d ^ 3 ≤ X), W d
    let T := fun n : ℕ =>
      (∑ d ∈ n.divisors.filter (fun d => X < d ^ 3), W d) -
        (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n)
    ∀ (I : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ i ∈ I, 1 < f i ∧ 0 < w i) →
      ((0 < (∑ i ∈ I, w i * H (f i)) + (∑ i ∈ I, w i * T (f i))) ↔
        ∃ i ∈ I, (f i).Prime)) := by
  classical
  intro X _hX W H T I f w h
  have htotal (n : ℕ) (hn : 1 < n) :
      (∑ d ∈ n.divisors, W d) = ArithmeticFunction.vonMangoldt n := by
    have hlog := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
    simp only [ArithmeticFunction.log_apply] at hlog
    simp only [W, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne hn.ne',
      hlog, Int.cast_zero, zero_mul, zero_sub, neg_neg]
  have hterm (i : ℕ) (hi : i ∈ I) :
      w i * H (f i) + w i * T (f i) =
        if (f i).Prime then w i * Real.log (f i) else 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (f i).divisors
      (fun d => d ^ 3 ≤ X) W
    simp only [not_le] at hsplit
    rw [← mul_add]
    unfold H T
    rw [← add_sub_assoc, hsplit, htotal (f i) (h i hi).1]
    by_cases hp : (f i).Prime
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp]
  have hpos (i : ℕ) (hi : i ∈ I) : 0 < w i * Real.log (f i) := by
    exact mul_pos (h i hi).2 (Real.log_pos (by exact_mod_cast (h i hi).1))
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm,
    Finset.sum_pos_iff_of_nonneg]
  · constructor
    · rintro ⟨i, hi, hgt⟩
      refine ⟨i, hi, ?_⟩
      by_contra hp
      simp [hp] at hgt
    · rintro ⟨i, hi, hp⟩
      exact ⟨i, hi, by simpa only [hp, ↓reduceIte] using hpos i hi⟩
  · intro i hi
    split
    · exact (hpos i hi).le
    · exact le_rfl
