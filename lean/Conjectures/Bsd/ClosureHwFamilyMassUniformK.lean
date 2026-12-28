import Mathlib
import Conjectures.Bsd.ClosureHwMixedboundMassFifth
import Conjectures.Bsd.ClosureHwMixedPolyAggregation

theorem Conjectures.Bsd.ClosureHwFamilyMassUniformK : (∀ (ι : Type) (s : Finset ι) (S : ι → Set Nat.Primes) (θ : ι → Nat.Primes → ℝ) (d r1 r2 cover charge debit N cost error : ι → ℝ) (C : ℝ), 0 ≤ C → (∀ i ∈ s, 0 ≤ cost i + error i * cover i) → (∀ i ∈ s, Conjectures.Bsd.SeedTests.Window.mass (S i) (d i) ≤ C * (cost i + error i * cover i)) → (∀ i ∈ s, r1 i - cover i ≤ charge i * (1 + 30 / N i) - debit i + Conjectures.Bsd.SeedTests.Window.mass (S i) (d i) / 5) → (∀ i ∈ s, r2 i - cover i ≤ charge i * (1 + 30 / N i) - debit i + Conjectures.Bsd.SeedTests.Window.mass (S i) (d i) / 5) → ∃ K : ℝ, 1 ≤ K ∧ K ≤ max 1 (C / 5) ∧ (∀ i ∈ s, Conjectures.Bsd.SeedTests.Window.MixedBound (S i) (θ i) (d i) ((C / 5) * (cost i + error i * cover i))) ∧ (∀ i ∈ s, r1 i - cover i ≤ charge i * (1 + 30 / N i) - debit i + K * (cost i + error i * cover i)) ∧ (∀ i ∈ s, r2 i - cover i ≤ charge i * (1 + 30 / N i) - debit i + K * (cost i + error i * cover i)) ∧ ∀ K' : ℝ, K ≤ K' → (∀ i ∈ s, r1 i - cover i ≤ charge i * (1 + 30 / N i) - debit i + K' * (cost i + error i * cover i)) ∧ (∀ i ∈ s, r2 i - cover i ≤ charge i * (1 + 30 / N i) - debit i + K' * (cost i + error i * cover i))) := by
  intro ι s S θ d r1 r2 cover charge debit N cost error C hC hnn hmass hr1 hr2
  refine ⟨max 1 (C / 5), le_max_left _ _, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := (Conjectures.Bsd.ClosureHwMixedboundMassFifth (S i) (θ i) (d i)).1
    have h2 : Conjectures.Bsd.SeedTests.Window.mass (S i) (d i) / 5 ≤
        (C / 5) * (cost i + error i * cover i) := by
      have := hmass i hi
      linarith
    exact (Conjectures.Bsd.ClosureHwMixedPolyAggregation (S i) (θ i)).2.1 _ _ _ h1 h2
  · intro i hi
    have h1 := hr1 i hi
    have h2 := hmass i hi
    have h3 := mul_le_mul_of_nonneg_right (le_max_right 1 (C / 5)) (hnn i hi)
    linarith
  · intro i hi
    have h1 := hr2 i hi
    have h2 := hmass i hi
    have h3 := mul_le_mul_of_nonneg_right (le_max_right 1 (C / 5)) (hnn i hi)
    linarith
  · intro K' hK'
    constructor
    · intro i hi
      have h1 := hr1 i hi
      have h2 := hmass i hi
      have h3 := mul_le_mul_of_nonneg_right (le_trans (le_max_right 1 (C / 5)) hK') (hnn i hi)
      linarith
    · intro i hi
      have h1 := hr2 i hi
      have h2 := hmass i hi
      have h3 := mul_le_mul_of_nonneg_right (le_trans (le_max_right 1 (C / 5)) hK') (hnn i hi)
      linarith
