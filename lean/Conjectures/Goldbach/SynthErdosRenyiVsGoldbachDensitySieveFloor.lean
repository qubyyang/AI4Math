import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.SynthErdosRenyiVsGoldbachDensitySieveFloor : (letI := Classical.propDecidable;
∀ (X : ℕ) (A : Finset ℕ) (c₁ C_sieve C₂ M : ℝ), 3 ≤ X → 0 < c₁ → 0 < C_sieve → 0 < C₂ → 0 < M → c₁ * (X : ℝ) / Real.log (X : ℝ) ≤ (A.card : ℝ) → M ≤ C_sieve * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 → let S : Finset ℕ := A.biUnion (fun a => A.image (fun b => a + b)); let r : ℕ → ℕ := fun s => (A.filter (fun a => a ≤ s ∧ s - a ∈ A)).card; (∀ s ∈ S, (r s : ℝ) ≤ M) → (c₁ ^ 2 / C_sieve) * (X : ℝ) ≤ (S.card : ℝ) ∧ (c₁ ^ 2 / C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 ≤ ((A.card : ℝ) ^ 2 / (X : ℝ)) / (C₂ * Real.log (X : ℝ))) := by
  intro X A c₁ C_sieve C₂ M hX hc₁ hCs hC₂ hM hA hM_ub S r hr
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos hXgt1
  have hA_sq : (c₁ * (X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤ (A.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hA 2
  have hS_eq : S = (A ×ˢ A).image (fun p : ℕ × ℕ => p.1 + p.2) := by
    ext s
    simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      exact ⟨a, b, ⟨ha, hb⟩, h⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
      exact ⟨a, ha, b, hb, h⟩
  have hr_eq : ∀ s : ℕ, r s = ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = s)).card := by
    intro s
    dsimp only [r]
    refine Finset.card_bij (fun a _ => (a, s - a)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter] at ha
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha.1, ha.2.2⟩, by omega⟩
    · intro a₁ _ a₂ _ h
      exact congrArg Prod.fst h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨p.1, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        refine ⟨hp.1.1, by omega, ?_⟩
        have hsub : s - p.1 = p.2 := by omega
        rw [hsub]
        exact hp.1.2
      · ext
        · rfl
        · dsimp
          omega
  have hsum_nat : ∑ s ∈ S, r s = A.card * A.card := by
    have hfib :
        ∑ s ∈ (A ×ˢ A).image (fun p : ℕ × ℕ => p.1 + p.2),
          ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = s)).card = (A ×ˢ A).card :=
      (Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A)
        ((A ×ˢ A).image (fun p : ℕ × ℕ => p.1 + p.2)) (fun p => p.1 + p.2)).trans (by
          rw [Finset.filter_true_of_mem]
          intro p hp
          exact Finset.mem_image_of_mem _ hp)
    rw [Finset.sum_congr rfl (fun s _ => hr_eq s), hS_eq, hfib]
    exact Finset.card_product A A
  have hsum_real : (A.card : ℝ) ^ 2 = ∑ s ∈ S, (r s : ℝ) := by
    have hcast : ((∑ s ∈ S, r s : ℕ) : ℝ) = ((A.card * A.card : ℕ) : ℝ) :=
      congrArg (Nat.cast : ℕ → ℝ) hsum_nat
    simpa [pow_two] using hcast.symm
  have hA2_le_SM : (A.card : ℝ) ^ 2 ≤ (S.card : ℝ) * M := by
    rw [hsum_real]
    calc
      ∑ s ∈ S, (r s : ℝ) ≤ ∑ _s ∈ S, M := Finset.sum_le_sum hr
      _ = (S.card : ℝ) * M := by simp
  constructor
  · have hstep : (c₁ * (X : ℝ) / Real.log (X : ℝ)) ^ 2 ≤
        (S.card : ℝ) * (C_sieve * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
      hA_sq.trans (hA2_le_SM.trans (mul_le_mul_of_nonneg_left hM_ub (Nat.cast_nonneg _)))
    have hfac : 0 < C_sieve * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by positivity
    have hrew : (c₁ * (X : ℝ) / Real.log (X : ℝ)) ^ 2 =
        (c₁ ^ 2 / C_sieve) * (X : ℝ) * (C_sieve * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      field_simp
    rw [hrew] at hstep
    exact le_of_mul_le_mul_right hstep hfac
  · have hden : 0 < (X : ℝ) * (C₂ * Real.log (X : ℝ)) := by positivity
    have hdiv := div_le_div_of_nonneg_right hA_sq hden.le
    have hlhs : (c₁ * (X : ℝ) / Real.log (X : ℝ)) ^ 2 / ((X : ℝ) * (C₂ * Real.log (X : ℝ))) =
        (c₁ ^ 2 / C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
      field_simp
    have hrhs : (A.card : ℝ) ^ 2 / ((X : ℝ) * (C₂ * Real.log (X : ℝ))) =
        ((A.card : ℝ) ^ 2 / (X : ℝ)) / (C₂ * Real.log (X : ℝ)) := by
      field_simp
    rwa [hlhs, hrhs] at hdiv
