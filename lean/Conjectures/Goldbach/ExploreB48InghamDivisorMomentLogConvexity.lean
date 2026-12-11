import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private theorem cs_finset (S : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ i ∈ S, a i * b i) ^ 2 ≤ (∑ i ∈ S, a i ^ 2) * (∑ i ∈ S, b i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ S, a i ^ 2) * (∑ i ∈ S, b i ^ 2)) - 2 * (∑ i ∈ S, a i * b i) ^ 2 := by
    have h1 : ∀ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * (∑ j ∈ S, b j ^ 2) - 2 * (a i * b i) * (∑ j ∈ S, a j * b j) +
        b i ^ 2 * (∑ j ∈ S, a j ^ 2) := by
      intro i _
      have hrew : ∀ j ∈ S, (a i * b j - a j * b i) ^ 2 =
          a i ^ 2 * b j ^ 2 - 2 * (a i * b i) * (a j * b j) + b i ^ 2 * a j ^ 2 :=
        fun j _ => by ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, sq]
    ring
  linarith

theorem Conjectures.Goldbach.ExploreB48InghamDivisorMomentLogConvexity : (letI := Classical.propDecidable;
∀ (S : Finset ℕ) (f : ℕ → ℝ) (C2 C4 X : ℝ),
  (∀ n ∈ S, 0 ≤ f n) → 0 < C2 → 0 < C4 → 1 < X →
  let M1 : ℝ := Finset.sum S (fun n => f n);
  let M2 : ℝ := Finset.sum S (fun n => (f n) ^ 2);
  let M3 : ℝ := Finset.sum S (fun n => (f n) ^ 3);
  let M4 : ℝ := Finset.sum S (fun n => (f n) ^ 4);
  (M2 ^ 2 ≤ M1 * M3) ∧
  (M3 ^ 2 ≤ M2 * M4) ∧
  ((M2 ≤ C2 * X * (Real.log X) ^ 3 ∧ M4 ≤ C4 * X * (Real.log X) ^ 15) →
    M3 ≤ Real.sqrt (C2 * C4) * X * (Real.log X) ^ 9)) := by
  intro S f C2 C4 X hf hC2 hC4 hX M1 M2 M3 M4
  have hpart1 : M2 ^ 2 ≤ M1 * M3 := by
    have hcs := cs_finset S (fun n => Real.sqrt (f n)) (fun n => f n * Real.sqrt (f n))
    have h1 : ∑ i ∈ S, Real.sqrt (f i) ^ 2 = M1 :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi)
    have h2 : ∑ i ∈ S, (f i * Real.sqrt (f i)) ^ 2 = M3 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (hf i hi)]; ring
    have h3 : ∑ i ∈ S, Real.sqrt (f i) * (f i * Real.sqrt (f i)) = M2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hsq : Real.sqrt (f i) * Real.sqrt (f i) = f i := Real.mul_self_sqrt (hf i hi)
      calc
        Real.sqrt (f i) * (f i * Real.sqrt (f i))
          = f i * (Real.sqrt (f i) * Real.sqrt (f i)) := by ring
        _ = f i * f i := by rw [hsq]
        _ = f i ^ 2 := by ring
    rwa [h1, h2, h3] at hcs
  have hpart2 : M3 ^ 2 ≤ M2 * M4 := by
    have hcs := cs_finset S f (fun n => f n ^ 2)
    have h2 : ∑ i ∈ S, (f i ^ 2) ^ 2 = M4 :=
      Finset.sum_congr rfl fun i _ => by ring
    have h3 : ∑ i ∈ S, f i * f i ^ 2 = M3 :=
      Finset.sum_congr rfl fun i _ => by ring
    rwa [h2, h3] at hcs
  refine ⟨hpart1, hpart2, ?_⟩
  rintro ⟨hM2, hM4⟩
  have hM2_nn : 0 ≤ M2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hM4_nn : 0 ≤ M4 := Finset.sum_nonneg fun n _ => by positivity
  have hXpos : 0 < X := zero_lt_one.trans hX
  have hlog_pos : 0 < Real.log X := Real.log_pos hX
  have hRHS_nn : 0 ≤ Real.sqrt (C2 * C4) * X * (Real.log X) ^ 9 := by positivity
  have hsq_le : M3 ^ 2 ≤ (Real.sqrt (C2 * C4) * X * (Real.log X) ^ 9) ^ 2 := by
    have hprod : M2 * M4 ≤ (C2 * X * (Real.log X) ^ 3) * (C4 * X * (Real.log X) ^ 15) :=
      mul_le_mul hM2 hM4 hM4_nn (by positivity)
    refine (hpart2.trans hprod).trans_eq ?_
    have hsqrt : Real.sqrt (C2 * C4) ^ 2 = C2 * C4 := Real.sq_sqrt (by positivity)
    calc
      C2 * X * Real.log X ^ 3 * (C4 * X * Real.log X ^ 15)
        = (C2 * C4) * (X ^ 2 * Real.log X ^ 18) := by ring
      _ = Real.sqrt (C2 * C4) ^ 2 * (X ^ 2 * Real.log X ^ 18) := by rw [hsqrt]
      _ = (Real.sqrt (C2 * C4) * X * Real.log X ^ 9) ^ 2 := by ring
  nlinarith
