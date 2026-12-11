import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreChenP2VsSwitchedP3PositiveDensityCriterion : (letI := Classical.propDecidable;
∀ (N : ℕ) (c_low I_sw C_BT : ℝ),
  16 ≤ N → 2 ∣ N → 0 < c_low → 0 < I_sw → 0 < C_BT →
  C_BT < 2 * c_low / I_sw →
  let A_sf : Finset ℕ := (Finset.Ico 2 N).filter (fun p : ℕ =>
    Nat.Prime p ∧ 2 ≤ N - p ∧ Squarefree (N - p));
  c_low * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤ (A_sf.card : ℝ) →
  ((A_sf.filter (fun p : ℕ => 3 ≤ (N - p).primeFactors.card)).card : ℝ) ≤
    ((1 : ℝ) / 2) * C_BT * I_sw * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) →
  (c_low - ((1 : ℝ) / 2) * C_BT * I_sw) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
    ((A_sf.filter (fun p : ℕ => (N - p).primeFactors.card ≤ 2)).card : ℝ) ∧
  0 < (c_low - ((1 : ℝ) / 2) * C_BT * I_sw) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by
  intro N c_low I_sw C_BT hN _ _ hI _ hCBT A_sf hlow hhigh
  let F_le2 : Finset ℕ :=
    @Finset.filter ℕ (fun p : ℕ => (N - p).primeFactors.card ≤ 2)
      (fun _ => Classical.propDecidable _) A_sf
  let F_ge3 : Finset ℕ :=
    @Finset.filter ℕ (fun p : ℕ => 3 ≤ (N - p).primeFactors.card)
      (fun _ => Classical.propDecidable _) A_sf
  have hsub : A_sf ⊆ F_le2 ∪ F_ge3 := by
    intro p hp
    rw [Finset.mem_union]
    by_cases h2 : (N - p).primeFactors.card ≤ 2
    · exact Or.inl ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hp, h2⟩)
    · exact Or.inr ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hp, Nat.lt_of_not_le h2⟩)
  have hcard : (A_sf.card : ℝ) ≤ (F_le2.card : ℝ) + (F_ge3.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le F_le2 F_ge3)
  have hhigh' : (F_ge3.card : ℝ) ≤ ((1 : ℝ) / 2) * C_BT * I_sw * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := hhigh
  have hpart1 :
      (c_low - ((1 : ℝ) / 2) * C_BT * I_sw) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤ (F_le2.card : ℝ) := by
    have heq :
        (c_low - ((1 : ℝ) / 2) * C_BT * I_sw) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) =
          c_low * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) -
          ((1 : ℝ) / 2) * C_BT * I_sw * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by ring
    linarith
  have hdiff : 0 < c_low - ((1 : ℝ) / 2) * C_BT * I_sw := by
    have h1 : C_BT * I_sw < 2 * c_low := (lt_div_iff₀ hI).mp hCBT
    linarith
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num : 1 < 16) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  exact ⟨hpart1, by positivity⟩
