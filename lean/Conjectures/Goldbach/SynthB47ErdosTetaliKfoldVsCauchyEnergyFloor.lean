import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB47ErdosTetaliKfoldVsCauchyEnergyFloor : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (C X : ℝ),
  A.Nonempty → 0 < C → 1 < X →
  let S : Finset ℕ := A.biUnion (fun a => A.image (fun b => a + b));
  let r (n : ℕ) : ℕ := ((A.product A).filter (fun p => p.1 + p.2 = n)).card;
  (∀ n ∈ S, (r n : ℝ) ≤ C * Real.log X) →
  let E : ℝ := Finset.sum S (fun n => ((r n : ℝ) ^ 2));
  (Finset.sum S (fun n => r n) = A.card ^ 2) ∧
  ((A.card : ℝ) ^ 4 / (S.card : ℝ) ≤ E) ∧
  (E ≤ C * Real.log X * (A.card : ℝ) ^ 2) ∧
  ((A.card : ℝ) ^ 2 / (C * Real.log X) ≤ (S.card : ℝ))) := by
  intro A C X hA hC hX S r hceil E
  let fib (n : ℕ) : Finset (ℕ × ℕ) :=
    @Finset.filter (ℕ × ℕ) (fun p => p.1 + p.2 = n) (fun _ => Classical.propDecidable _) (A.product A)
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) fib := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    have e1 := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h1).2
    have e2 := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h2).2
    exact hne (e1.symm.trans e2)
  have hunion : S.biUnion fib = A.product A := by
    ext p
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨n, _, hp⟩
      exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hp).1
    · intro hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hmemS : p.1 + p.2 ∈ S := by
        simp only [S, Finset.mem_biUnion]
        exact ⟨p.1, hp1, (@Finset.mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mpr ⟨p.2, hp2, rfl⟩⟩
      exact ⟨p.1 + p.2, hmemS,
        (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hp, rfl⟩⟩
  have hsum_nat : ∑ n ∈ S, r n = A.card ^ 2 := by
    have h1 : ∑ n ∈ S, (fib n).card = (S.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    change ∑ n ∈ S, (fib n).card = A.card ^ 2
    rw [h1, hunion, Finset.product_eq_sprod, Finset.card_product, sq]
  have hsum : ∑ n ∈ S, (r n : ℝ) = (A.card : ℝ) ^ 2 := by
    rw [← Nat.cast_sum, hsum_nat, Nat.cast_pow]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    obtain ⟨a, ha⟩ := hA
    have haS : a + a ∈ S := by
      simp only [S, Finset.mem_biUnion]
      exact ⟨a, ha, (@Finset.mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mpr ⟨a, ha, rfl⟩⟩
    exact_mod_cast (Finset.card_pos.mpr ⟨a + a, haS⟩)
  have hcs : (∑ n ∈ S, (r n : ℝ)) ^ 2 ≤ (S.card : ℝ) * E := by
    have hnn : 0 ≤ ∑ s ∈ S, ∑ t ∈ S, ((r s : ℝ) - (r t : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ s ∈ S, ∑ t ∈ S, ((r s : ℝ) - (r t : ℝ)) ^ 2 =
        2 * ((S.card : ℝ) * E) - 2 * (∑ s ∈ S, (r s : ℝ)) ^ 2 := by
      have h1 : ∀ s ∈ S, ∑ t ∈ S, ((r s : ℝ) - (r t : ℝ)) ^ 2 =
          (S.card : ℝ) * (r s : ℝ) ^ 2 - 2 * (r s : ℝ) * (∑ t ∈ S, (r t : ℝ)) +
          E := by
        intro s _
        have hrew : ∀ t ∈ S, ((r s : ℝ) - (r t : ℝ)) ^ 2 =
            (r s : ℝ) ^ 2 - 2 * (r s : ℝ) * (r t : ℝ) + (r t : ℝ) ^ 2 := fun t _ => by ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmid : ∑ s ∈ S, 2 * (r s : ℝ) * (∑ t ∈ S, (r t : ℝ)) =
          2 * (∑ s ∈ S, (r s : ℝ)) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
      rw [hmid]
      change (S.card : ℝ) * E - 2 * (∑ s ∈ S, (r s : ℝ)) ^ 2 + (S.card : ℝ) * E = _
      ring
    linarith
  have hpart2 : (A.card : ℝ) ^ 4 / (S.card : ℝ) ≤ E := by
    rw [div_le_iff₀ hSpos]
    have h4 : (A.card : ℝ) ^ 4 = (∑ n ∈ S, (r n : ℝ)) ^ 2 := by rw [hsum]; ring
    linarith
  have hpart3 : E ≤ C * Real.log X * (A.card : ℝ) ^ 2 := by
    calc
      E = ∑ n ∈ S, (r n : ℝ) * (r n : ℝ) := by
        dsimp only [E]; refine Finset.sum_congr rfl fun n _ => sq _
      _ ≤ ∑ n ∈ S, (C * Real.log X) * (r n : ℝ) :=
        Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hceil n hn) (Nat.cast_nonneg _)
      _ = C * Real.log X * ∑ n ∈ S, (r n : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = C * Real.log X * (A.card : ℝ) ^ 2 := by rw [hsum]
  have hpart4 : (A.card : ℝ) ^ 2 / (C * Real.log X) ≤ (S.card : ℝ) := by
    have hClog : 0 < C * Real.log X := mul_pos hC (Real.log_pos hX)
    have hA2 : (0 : ℝ) < (A.card : ℝ) ^ 2 := by
      have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
      positivity
    have hcomb : (A.card : ℝ) ^ 4 ≤ (C * Real.log X * (A.card : ℝ) ^ 2) * (S.card : ℝ) :=
      (div_le_iff₀ hSpos).mp (hpart2.trans hpart3)
    have hcancel : (A.card : ℝ) ^ 2 ≤ (C * Real.log X) * (S.card : ℝ) := by
      have h1 : (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 ≤
          ((C * Real.log X) * (S.card : ℝ)) * (A.card : ℝ) ^ 2 := by linarith
      exact le_of_mul_le_mul_right h1 hA2
    rw [div_le_iff₀ hClog]
    linarith
  exact ⟨hsum_nat, hpart2, hpart3, hpart4⟩
