import Mathlib

theorem Conjectures.Goldbach.ExploreBdhVarianceMarkovBadModulusCount : (letI := Classical.propDecidable;
∀ (X Q_max : ℕ) (C η : ℝ) (E : ℕ → ℕ → ℝ),
  16 ≤ X → 1 ≤ Q_max → 0 ≤ C → 0 < η →
  (∑ q ∈ Finset.Icc 1 Q_max,
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2) ≤
    C * (X : ℝ) * (Q_max : ℝ) * Real.log (X : ℝ) →
  (∑ q ∈ Finset.Icc 1 Q_max,
    (((Finset.Icc 1 q).filter (fun a : ℕ =>
      Nat.Coprime a q ∧ η * (X : ℝ) / (Q_max : ℝ) ≤ |E q a|)).card : ℝ)) ≤
    (C / (η ^ 2)) * (((Q_max : ℝ) ^ 3) * Real.log (X : ℝ) / (X : ℝ))) := by
  intro X Q_max C η E hX hQ _hC hη hvar
  set t : ℝ := η * (X : ℝ) / (Q_max : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hX)
  have hQpos : (0 : ℝ) < (Q_max : ℝ) := Nat.cast_pos.mpr hQ
  have htpos : 0 < t := by positivity
  have ht2pos : 0 < t ^ 2 := by positivity
  have hq : ∀ q : ℕ,
      t ^ 2 *
        (((Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q ∧ t ≤ |E q a|)).card : ℝ) ≤
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2 := by
    intro q
    have hsub :
        (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q ∧ t ≤ |E q a|) ⊆
        (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q) := by
      intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1⟩
    calc t ^ 2 *
          (((Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q ∧ t ≤ |E q a|)).card : ℝ)
        = ∑ _a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q ∧ t ≤ |E q a|),
            t ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q ∧ t ≤ |E q a|),
            (E q a) ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          simp only [Finset.mem_filter] at ha
          have hle : t ^ 2 ≤ |E q a| ^ 2 := pow_le_pow_left₀ htpos.le ha.2.2 2
          simpa [sq_abs] using hle
      _ ≤ ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => sq_nonneg (E q a))
  have hsum :
      t ^ 2 *
        (∑ q ∈ Finset.Icc 1 Q_max,
          (((Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q ∧ t ≤ |E q a|)).card : ℝ)) ≤
      C * (X : ℝ) * (Q_max : ℝ) * Real.log (X : ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun q _ => hq q).trans ?_
    convert hvar
  have hdiv :
      (C * (X : ℝ) * (Q_max : ℝ) * Real.log (X : ℝ)) / t ^ 2 =
      (C / (η ^ 2)) * (((Q_max : ℝ) ^ 3) * Real.log (X : ℝ) / (X : ℝ)) := by
    simp only [t]
    field_simp
  rw [← hdiv]
  convert (le_div_iff₀' ht2pos).mpr hsum
