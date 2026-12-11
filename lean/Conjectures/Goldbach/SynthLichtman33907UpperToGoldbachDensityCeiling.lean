import Mathlib

theorem Conjectures.Goldbach.SynthLichtman33907UpperToGoldbachDensityCeiling : (letI := Classical.propDecidable;
∀ (X : ℕ) (sing : ℕ → ℝ),
  16 ≤ X →
  let evens : Finset ℕ := (Finset.Ioc (X / 2) X).filter (fun N : ℕ => 2 ∣ N);
  (∀ N ∈ evens, 0 ≤ sing N) →
  (∀ N ∈ evens,
    (((Finset.Ico 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
      ((33907 : ℝ) / 10000) * sing N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) →
  (∑ N ∈ evens,
    (((Finset.Ico 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ)) ≤
    ((33907 : ℝ) / 10000) * ((X : ℝ) / ((Real.log ((X : ℝ) / 2)) ^ 2)) *
      (∑ N ∈ evens, sing N)) := by
  intro X sing hX evens hsing hbound
  have hXreal : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX2_gt1 : (1 : ℝ) < (X : ℝ) / 2 := by linarith
  have hX2_pos : (0 : ℝ) < (X : ℝ) / 2 := by linarith
  have hlog_pos : 0 < Real.log ((X : ℝ) / 2) := Real.log_pos hX2_gt1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun N hN => ?_
  have hNmem : X / 2 < N ∧ N ≤ X :=
    Finset.mem_Ioc.mp
      (@Finset.filter_subset ℕ (fun N : ℕ => 2 ∣ N)
        (fun _ => Classical.propDecidable _) (Finset.Ioc (X / 2) X) N hN)
  have h2N : X < 2 * N := by omega
  have hN_gt : (X : ℝ) / 2 < (N : ℝ) := by
    have h2Nr : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast h2N
    linarith
  have hN_le : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast hNmem.2
  have hlog_le : Real.log ((X : ℝ) / 2) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hX2_pos hN_gt.le
  have hlog2_le : (Real.log ((X : ℝ) / 2)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog_pos.le hlog_le 2
  have hdiv_le :
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (X : ℝ) / (Real.log ((X : ℝ) / 2)) ^ 2 :=
    div_le_div₀ (by positivity) hN_le (by positivity) hlog2_le
  have hsingN : 0 ≤ sing N := hsing N hN
  refine (hbound N hN).trans ?_
  calc ((33907 : ℝ) / 10000) * sing N * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)
      = ((33907 : ℝ) / 10000) * sing N * ((N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by ring
    _ ≤ ((33907 : ℝ) / 10000) * sing N * ((X : ℝ) / ((Real.log ((X : ℝ) / 2)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    _ = ((33907 : ℝ) / 10000) * ((X : ℝ) / ((Real.log ((X : ℝ) / 2)) ^ 2)) * sing N := by ring
