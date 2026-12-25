import Mathlib
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window

theorem Conjectures.Bsd.ClosureHwBudgetsDivert : ((∀ {S T : Set Nat.Primes} (h : S ⊆ T) {θ : Nat.Primes → ℝ} {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (R : Conjectures.Bsd.SeedTests.Window.Tracks T θ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (K : ℝ), OAI.NumberTheory.RankCircuits.Assembly.Budget G R χ K → OAI.NumberTheory.RankCircuits.Assembly.Budget G ⟨fun p hp => R.rail p (h hp)⟩ χ K) ∧ (∀ {S T : Set Nat.Primes} (h : S ⊆ T) {θ : Nat.Primes → ℝ} {χ : Conjectures.Bsd.SeedTests.Window.Color} {r : ℝ}, OAI.NumberTheory.RankCircuits.Assembly.Budgets T θ χ r → OAI.NumberTheory.RankCircuits.Assembly.Budgets S θ χ r)) := by
  have divert : ∀ {S T : Set Nat.Primes} (h : S ⊆ T) {θ : Nat.Primes → ℝ} {r : ℝ}
      (G : Gear r) (R : Tracks T θ) (χ : Color) (K : ℝ),
      Budget G R χ K → Budget G ⟨fun p hp => R.rail p (h hp)⟩ χ K := by
    intro S T h θ r G R χ K hB I E _ _ L hL hχ
    have hT : L.Legal T :=
      ⟨h hL.prime, hL.pairs, hL.rank, hL.separate, hL.span,
        fun a => ⟨h (hL.edges a).1, (hL.edges a).2⟩, hL.injective, hL.route⟩
    have hr : L.reward (⟨fun p hp => R.rail p (h hp)⟩ : Tracks S θ) χ =
        L.reward R χ := by
      unfold Layout.reward
      refine Finset.sum_congr rfl ?_
      intro a _
      simp only [Strip.reward, Tracks.strip, dif_pos (hL.edges a).1, dif_pos (hT.edges a).1]
    unfold Layout.Bound
    rw [hr]
    exact hB L hT hχ
  refine ⟨divert, ?_⟩
  intro S T h θ χ r hB G
  obtain ⟨R, K, hK, hc, hχ⟩ := hB G
  exact ⟨⟨fun p hp => R.rail p (h hp)⟩, K, hK, divert h G R _ K hc, divert h G R χ K hχ⟩
