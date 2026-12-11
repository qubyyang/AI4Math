import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthBsgEnergyThresholdToSumsetCoverageDichotomy : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (τ : ℝ), A.Nonempty → 0 < τ → let P := A ×ˢ A; let S := P.image (fun p => p.1 + p.2); let r := fun s : ℕ => (P.filter (fun p => p.1 + p.2 = s)).card; let E := Finset.sum S (fun s => (r s : ℝ) ^ 2); τ * (A.card : ℝ) ^ 3 ≤ E ∨ (A.card : ℝ) / τ < (S.card : ℝ)) := by
  intro A τ hA hτ P S r E
  by_cases hE : τ * (A.card : ℝ) ^ 3 ≤ E
  · exact Or.inl hE
  · right
    have hElt : E < τ * (A.card : ℝ) ^ 3 := lt_of_not_ge hE
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hS_eq : S = Finset.image (fun p : ℕ × ℕ => p.1 + p.2) P := by
      ext s
      simp only [S, Finset.mem_image]
    have hsum_nat : ∑ s ∈ S, r s = A.card * A.card := by
      have hfib :
          ∑ s ∈ Finset.image (fun p : ℕ × ℕ => p.1 + p.2) P,
            (Finset.filter (fun p : ℕ × ℕ => p.1 + p.2 = s) P).card = P.card :=
        Finset.sum_card_fiberwise_eq_card_filter P
          (Finset.image (fun p : ℕ × ℕ => p.1 + p.2) P) (fun p => p.1 + p.2) |>.trans (by
            rw [Finset.filter_true_of_mem]
            intro p hp
            exact Finset.mem_image_of_mem _ hp)
      have hr_eq : ∀ s ∈ S, r s = (Finset.filter (fun p : ℕ × ℕ => p.1 + p.2 = s) P).card := by
        intro s _
        dsimp only [r]
        congr 1
        ext p
        simp only [Finset.mem_filter]
      rw [Finset.sum_congr rfl hr_eq, hS_eq, hfib]
      exact Finset.card_product A A
    have hsum_real : ∑ s ∈ S, (r s : ℝ) = (A.card : ℝ) ^ 2 := by
      have hcast : ((∑ s ∈ S, r s : ℕ) : ℝ) = ((A.card * A.card : ℕ) : ℝ) :=
        congrArg (Nat.cast : ℕ → ℝ) hsum_nat
      simpa [pow_two] using hcast
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun s => (r s : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [hsum_real] at hcs
    have hpow4 : (A.card : ℝ) ^ 4 ≤ (S.card : ℝ) * E := by
      have hsq : ((A.card : ℝ) ^ 2) ^ 2 = (A.card : ℝ) ^ 4 := by ring
      rw [← hsq]
      exact hcs
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by
      by_contra hS0
      have hSle : (S.card : ℝ) ≤ 0 := le_of_not_gt hS0
      have hSzero : (S.card : ℝ) = 0 := le_antisymm hSle (Nat.cast_nonneg _)
      rw [hSzero, zero_mul] at hpow4
      have hA4 : (0 : ℝ) < (A.card : ℝ) ^ 4 := pow_pos hApos 4
      linarith
    have hstrict : (A.card : ℝ) ^ 4 < (S.card : ℝ) * (τ * (A.card : ℝ) ^ 3) :=
      lt_of_le_of_lt hpow4 (mul_lt_mul_of_pos_left hElt hSpos)
    have hmul : (A.card : ℝ) ^ 3 * (A.card : ℝ) < (A.card : ℝ) ^ 3 * ((S.card : ℝ) * τ) := by
      have h1 : (A.card : ℝ) ^ 4 = (A.card : ℝ) ^ 3 * (A.card : ℝ) := by ring
      have h2 : (S.card : ℝ) * (τ * (A.card : ℝ) ^ 3) = (A.card : ℝ) ^ 3 * ((S.card : ℝ) * τ) := by
        ring
      linarith
    have hlt : (A.card : ℝ) < (S.card : ℝ) * τ :=
      lt_of_mul_lt_mul_left hmul (pow_nonneg hApos.le 3)
    exact (div_lt_iff₀ hτ).mpr hlt
