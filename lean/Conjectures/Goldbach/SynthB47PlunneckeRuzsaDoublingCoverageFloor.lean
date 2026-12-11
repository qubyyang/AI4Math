import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB47PlunneckeRuzsaDoublingCoverageFloor : (letI := Classical.propDecidable;
∀ (A : Finset ℤ) (N c K : ℝ),
  A.Nonempty → 0 < N → 0 < c → 1 ≤ K →
  let diffAA : Finset ℤ := A.biUnion (fun x => A.image (fun y => x - y));
  let sum2 : Finset ℤ := A.biUnion (fun x => A.image (fun y => x + y));
  let sum3 : Finset ℤ := sum2.biUnion (fun s => A.image (fun z => s + z));
  let alpha : ℝ := (A.card : ℝ) / N;
  ((diffAA.card : ℝ) ≤ K ^ 2 * (A.card : ℝ)) →
  ((sum3.card : ℝ) ≤ K ^ 3 * (A.card : ℝ)) →
  (c * N ≤ (sum3.card : ℝ)) →
  Real.log ((diffAA.card : ℝ) / Real.sqrt ((A.card : ℝ) * (A.card : ℝ))) ≤ 2 * Real.log K ∧
  (c / alpha) ^ ((1 : ℝ) / 3) ≤ K) := by
  intro A N c K hAne hN hc hK
  dsimp only
  intro hdiff_le hsum3_le hcov
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 hAne.card_pos
  have hKpos : 0 < K := by linarith
  constructor
  · rcases hAne with ⟨x, hx⟩
    have hdiff_ne :
        (@Finset.biUnion ℤ ℤ (fun a b => Classical.propDecidable (a = b)) A
          (fun x => @Finset.image ℤ ℤ (fun a b => Classical.propDecidable (a = b))
            (fun y => x - y) A)).Nonempty := by
      refine ⟨x - x, ?_⟩
      simp only [Finset.mem_biUnion, Finset.mem_image]
      exact ⟨x, hx, x, hx, rfl⟩
    have hdiff_pos : (0 : ℝ) <
        ((@Finset.biUnion ℤ ℤ (fun a b => Classical.propDecidable (a = b)) A
          (fun x => @Finset.image ℤ ℤ (fun a b => Classical.propDecidable (a = b))
            (fun y => x - y) A)).card : ℝ) := Nat.cast_pos.2 hdiff_ne.card_pos
    rw [Real.sqrt_mul_self (le_of_lt hApos)]
    have hdiv_le :
        ((@Finset.biUnion ℤ ℤ (fun a b => Classical.propDecidable (a = b)) A
          (fun x => @Finset.image ℤ ℤ (fun a b => Classical.propDecidable (a = b))
            (fun y => x - y) A)).card : ℝ) / (A.card : ℝ) ≤ K ^ 2 :=
      (div_le_iff₀ hApos).2 hdiff_le
    have hlog_le := Real.log_le_log (div_pos hdiff_pos hApos) hdiv_le
    simpa [Real.log_pow] using hlog_le
  · have halpha_pos : 0 < (A.card : ℝ) / N := div_pos hApos hN
    have hle_K3 : c / ((A.card : ℝ) / N) ≤ K ^ 3 := by
      have h1 : c * N ≤ K ^ 3 * (A.card : ℝ) := le_trans hcov hsum3_le
      rw [div_le_iff₀ halpha_pos]
      have h2 : K ^ 3 * ((A.card : ℝ) / N) = K ^ 3 * (A.card : ℝ) / N := by ring
      rw [h2, le_div_iff₀ hN]
      exact h1
    have hle_rpow : (c / ((A.card : ℝ) / N)) ^ ((1 : ℝ) / 3) ≤ (K ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      simpa [Real.rpow_natCast] using hle_K3
    have hK_eq : (K ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) = K := by
      rw [← Real.rpow_mul (le_of_lt hKpos)]
      norm_num
    rwa [hK_eq] at hle_rpow
