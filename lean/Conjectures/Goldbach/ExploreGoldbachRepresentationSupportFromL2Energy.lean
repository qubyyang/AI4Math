import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreGoldbachRepresentationSupportFromL2Energy : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (K N : ℝ), A.Nonempty → 0 < K → 0 < N → let P := A ×ˢ A; let S := P.image (fun p => p.1 + p.2); let r := fun s : ℕ => (P.filter (fun p => p.1 + p.2 = s)).card; Finset.sum S (fun s => (r s : ℝ) ^ 2) ≤ K * (A.card : ℝ) ^ 4 / N → N / K ≤ (S.card : ℝ) ∧ (K ≤ 2 → N / 2 ≤ (S.card : ℝ))) := by
  intro A K N hA hK hN P S r hL2
  let fib (s : ℕ) : Finset (ℕ × ℕ) :=
    @Finset.filter (ℕ × ℕ) (fun p => p.1 + p.2 = s) (fun _ => Classical.propDecidable _) P
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) fib := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    have e1 := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h1).2
    have e2 := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h2).2
    exact hne (e1.symm.trans e2)
  have hunion : S.biUnion fib = P := by
    ext p
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨s, _, hp⟩
      exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hp).1
    · intro hp
      exact ⟨p.1 + p.2, (@Finset.mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mpr ⟨p, hp, rfl⟩,
        (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hp, rfl⟩⟩
  have hsum_nat : ∑ s ∈ S, r s = A.card ^ 2 := by
    have h1 : ∑ s ∈ S, (fib s).card = (S.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    change ∑ s ∈ S, (fib s).card = A.card ^ 2
    rw [h1, hunion, Finset.card_product, sq]
  have hsum : ∑ s ∈ S, (r s : ℝ) = (A.card : ℝ) ^ 2 := by
    rw [← Nat.cast_sum, hsum_nat, Nat.cast_pow]
  have hcs : (∑ s ∈ S, (r s : ℝ)) ^ 2 ≤ (S.card : ℝ) * ∑ s ∈ S, (r s : ℝ) ^ 2 := by
    have hnn : 0 ≤ ∑ s ∈ S, ∑ t ∈ S, ((r s : ℝ) - (r t : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ s ∈ S, ∑ t ∈ S, ((r s : ℝ) - (r t : ℝ)) ^ 2 =
        2 * ((S.card : ℝ) * ∑ s ∈ S, (r s : ℝ) ^ 2) - 2 * (∑ s ∈ S, (r s : ℝ)) ^ 2 := by
      have h1 : ∀ s ∈ S, ∑ t ∈ S, ((r s : ℝ) - (r t : ℝ)) ^ 2 =
          (S.card : ℝ) * (r s : ℝ) ^ 2 - 2 * (r s : ℝ) * (∑ t ∈ S, (r t : ℝ)) +
          ∑ t ∈ S, (r t : ℝ) ^ 2 := by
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
      ring
    linarith
  have hA4 : (0 : ℝ) < (A.card : ℝ) ^ 4 := by
    have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
    positivity
  have hchain : (A.card : ℝ) ^ 4 ≤ (S.card : ℝ) * (K * (A.card : ℝ) ^ 4 / N) := by
    calc
      (A.card : ℝ) ^ 4 = ((A.card : ℝ) ^ 2) ^ 2 := by ring
      _ = (∑ s ∈ S, (r s : ℝ)) ^ 2 := by rw [hsum]
      _ ≤ (S.card : ℝ) * ∑ s ∈ S, (r s : ℝ) ^ 2 := hcs
      _ ≤ (S.card : ℝ) * (K * (A.card : ℝ) ^ 4 / N) :=
        mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg _)
  have hpart1 : N / K ≤ (S.card : ℝ) := by
    have hmul : N * (A.card : ℝ) ^ 4 ≤ (S.card : ℝ) * (K * (A.card : ℝ) ^ 4) := by
      have h1 := mul_le_mul_of_nonneg_right hchain hN.le
      rw [mul_assoc, div_mul_cancel₀ _ hN.ne'] at h1
      linarith
    have hNK : N ≤ (S.card : ℝ) * K := by
      have h1 : N * (A.card : ℝ) ^ 4 ≤ ((S.card : ℝ) * K) * (A.card : ℝ) ^ 4 := by linarith
      exact le_of_mul_le_mul_right h1 hA4
    exact (div_le_iff₀ hK).mpr hNK
  refine ⟨hpart1, fun hK2 => ?_⟩
  exact (div_le_div_of_nonneg_left hN.le hK hK2).trans hpart1
