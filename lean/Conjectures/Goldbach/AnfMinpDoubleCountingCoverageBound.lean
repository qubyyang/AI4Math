import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Goldbach.AnfMinpDoubleCountingCoverageBound : (by
  classical
  exact
    ∀ L X : ℕ, 2 ≤ L → 2 ≤ X →
      ((Finset.Icc 2 X).filter (fun m =>
        ∃ p ∈ (Finset.Icc 2 L).filter Nat.Prime, p ≤ 2 * m ∧ (2 * m - p).Prime)).card ≤
      ((Finset.Icc 2 L).filter Nat.Prime).card *
      ((Finset.Icc 2 (2 * X)).filter Nat.Prime).card) := by
  classical
  intro L X _ _
  let smallPrimes := (Finset.Icc 2 L).filter Nat.Prime
  let largePrimes := (Finset.Icc 2 (2 * X)).filter Nat.Prime
  let covered := (Finset.Icc 2 X).filter (fun m =>
    ∃ p ∈ smallPrimes, p ≤ 2 * m ∧ (2 * m - p).Prime)
  let midpoint : ℕ × ℕ → ℕ := fun pq => (pq.1 + pq.2) / 2
  change covered.card ≤ smallPrimes.card * largePrimes.card
  have hsubset : covered ⊆ (smallPrimes.product largePrimes).image midpoint := by
    intro m hm
    obtain ⟨hmRange, p, hp, hpLe, hqPrime⟩ := Finset.mem_filter.mp hm
    have hmLe := (Finset.mem_Icc.mp hmRange).2
    have hq : 2 * m - p ∈ largePrimes :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqPrime.two_le, by omega⟩, hqPrime⟩
    refine Finset.mem_image.mpr ⟨(p, 2 * m - p), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    change (p + (2 * m - p)) / 2 = m
    omega
  calc
    covered.card ≤ ((smallPrimes.product largePrimes).image midpoint).card :=
      Finset.card_le_card hsubset
    _ ≤ (smallPrimes.product largePrimes).card := Finset.card_image_le
    _ = smallPrimes.card * largePrimes.card := Finset.card_product _ _
