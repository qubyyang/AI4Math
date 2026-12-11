import Mathlib

theorem Conjectures.Goldbach.SynthGm24B30over13AlmostAllShortGoldbachDensity : (letI := Classical.propDecidable;
∀ (X : ℕ) (ε A C C_pp : ℝ),
  16 ≤ X → 0 < ε → 0 < A → 0 ≤ C → 0 ≤ C_pp →
  let H : ℕ := Nat.floor ((X : ℝ) ^ (((2 : ℝ) / 15) + ε));
  1 ≤ H →
  let psi_diff : ℕ → ℝ := fun n =>
    ∑ m ∈ Finset.Ioc n (n + H), ArithmeticFunction.vonMangoldt m;
  let theta_diff : ℕ → ℝ := fun n =>
    ∑ m ∈ (Finset.Ioc n (n + H)).filter Nat.Prime, ArithmeticFunction.vonMangoldt m;
  (∑ n ∈ Finset.Ioc X (2 * X), (psi_diff n - (H : ℝ)) ^ 2) ≤
    C * (X : ℝ) * ((H : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) →
  (∑ n ∈ Finset.Ioc X (2 * X), (psi_diff n - theta_diff n)) ≤
    C_pp * (H : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 2)) →
  (((Finset.Ioc X (2 * X)).filter (fun n : ℕ =>
    theta_diff n < ((1 : ℝ) / 2) * (H : ℝ))).card : ℝ) ≤
    16 * C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) +
      4 * C_pp * ((X : ℝ) ^ ((1 : ℝ) / 2))) := by
  classical
  intro X ε A C C_pp _hX _hε _hA _hC _hCpp H hH psi_diff theta_diff hvar hpp
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hnonneg : ∀ n : ℕ, 0 ≤ psi_diff n - theta_diff n := by
    intro n
    refine sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg)
    exact @Finset.filter_subset ℕ Nat.Prime (fun _ => Classical.propDecidable _) _
  set I : Finset ℕ := Finset.Ioc X (2 * X)
  set S₁ : Finset ℕ := I.filter (fun n => ((H : ℝ) / 4) ^ 2 ≤ (psi_diff n - (H : ℝ)) ^ 2)
  set S₂ : Finset ℕ := I.filter (fun n => (H : ℝ) / 4 ≤ psi_diff n - theta_diff n)
  have hsub :
      @Finset.filter ℕ (fun n : ℕ => theta_diff n < ((1 : ℝ) / 2) * (H : ℝ))
        (fun _ => Classical.propDecidable _) I ⊆ S₁ ∪ S₂ := by
    intro n hn
    have hnI : n ∈ I :=
      @Finset.filter_subset ℕ (fun n : ℕ => theta_diff n < ((1 : ℝ) / 2) * (H : ℝ))
        (fun _ => Classical.propDecidable _) I n hn
    have hfail : theta_diff n < ((1 : ℝ) / 2) * (H : ℝ) :=
      ((@Finset.mem_filter ℕ (fun n : ℕ => theta_diff n < ((1 : ℝ) / 2) * (H : ℝ))
        (fun _ => Classical.propDecidable _) I n).mp hn).2
    rw [Finset.mem_union]
    rcases le_or_gt ((H : ℝ) / 4) (psi_diff n - theta_diff n) with h2 | h2
    · exact Or.inr (Finset.mem_filter.mpr ⟨hnI, h2⟩)
    · refine Or.inl (Finset.mem_filter.mpr ⟨hnI, ?_⟩)
      nlinarith
  have hcard :
      (((@Finset.filter ℕ (fun n : ℕ => theta_diff n < ((1 : ℝ) / 2) * (H : ℝ))
        (fun _ => Classical.propDecidable _) I).card : ℝ)) ≤
      (S₁.card : ℝ) + (S₂.card : ℝ) := by
    have hnat := (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
    exact_mod_cast hnat
  have hS1_mul : ((H : ℝ) / 4) ^ 2 * (S₁.card : ℝ) ≤
      C * (X : ℝ) * ((H : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) := by
    calc ((H : ℝ) / 4) ^ 2 * (S₁.card : ℝ)
        = ∑ _n ∈ S₁, ((H : ℝ) / 4) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ S₁, (psi_diff n - (H : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2
      _ ≤ ∑ n ∈ I, (psi_diff n - (H : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun n _ _ => sq_nonneg _)
      _ ≤ C * (X : ℝ) * ((H : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) := hvar
  have hS1 : (S₁.card : ℝ) ≤ 16 * C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) := by
    have hpos : (0 : ℝ) < ((H : ℝ) / 4) ^ 2 := by positivity
    calc (S₁.card : ℝ)
        ≤ (C * (X : ℝ) * ((H : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) / ((H : ℝ) / 4) ^ 2 :=
          (le_div_iff₀' hpos).mpr hS1_mul
      _ = 16 * C * (X : ℝ) * ((Real.log (X : ℝ)) ^ (-A)) := by field_simp; ring
  have hS2_mul : ((H : ℝ) / 4) * (S₂.card : ℝ) ≤
      C_pp * (H : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 2)) := by
    calc ((H : ℝ) / 4) * (S₂.card : ℝ)
        = ∑ _n ∈ S₂, ((H : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ S₂, (psi_diff n - theta_diff n) :=
          Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2
      _ ≤ ∑ n ∈ I, (psi_diff n - theta_diff n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun n _ _ => hnonneg n)
      _ ≤ C_pp * (H : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 2)) := hpp
  have hS2 : (S₂.card : ℝ) ≤ 4 * C_pp * ((X : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hpos : (0 : ℝ) < (H : ℝ) / 4 := by positivity
    calc (S₂.card : ℝ)
        ≤ (C_pp * (H : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 2))) / ((H : ℝ) / 4) :=
          (le_div_iff₀' hpos).mpr hS2_mul
      _ = 4 * C_pp * ((X : ℝ) ^ ((1 : ℝ) / 2)) := by field_simp
  linarith
