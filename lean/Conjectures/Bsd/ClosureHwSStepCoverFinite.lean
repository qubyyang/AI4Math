import Mathlib
import Conjectures.Bsd.ClosureHwSPrimeCapFinite

open scoped BigOperators

theorem Conjectures.Bsd.ClosureHwSStepCoverFinite : ((∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ p ∈ S, p = L.ret.p ∨ ∃ a : E, p = (L.step a).q.1) → S.Finite ∧ (S.ncard : ℝ) ≤ ((Finset.univ : Finset E).card : ℝ) + 1 ∧ ∃ M : ℕ, (∀ p ∈ S, p.val ≤ M) ∧ 2 ≤ M ∧ ∀ ε C : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → L.cost ≤ C * (L.d.N : ℝ) → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log (M : ℝ)) / ε) ^ 2 * ((M : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (ε * Real.log 200)))) ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log (M : ℝ)) / ε) ^ 2 * ((M : ℝ) - 1) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log (M : ℝ)) / ε) * (Real.sqrt (C / (ε * Real.log 200))))) := by
  classical
  intro I E _ _ S L hLegal hCover
  let steps : Finset Nat.Primes :=
    (Finset.univ : Finset E).image (fun a => (L.step a).q.1)
  let primes : Finset Nat.Primes := insert L.ret.p steps
  have hSubset : S ⊆ (primes : Set Nat.Primes) := by
    intro p hp
    change p ∈ insert L.ret.p steps
    rcases hCover p hp with rfl | ⟨a, rfl⟩
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      change (L.step a).q.1 ∈
        (Finset.univ : Finset E).image (fun a => (L.step a).q.1)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  have hSteps : steps.card ≤ (Finset.univ : Finset E).card := by
    exact Finset.card_image_le
  have hCard : S.ncard ≤ (Finset.univ : Finset E).card + 1 := by
    calc
      S.ncard ≤ (primes : Set Nat.Primes).ncard :=
        Set.ncard_le_ncard hSubset primes.finite_toSet
      _ = primes.card := Set.ncard_coe_finset primes
      _ ≤ steps.card + 1 := Finset.card_insert_le L.ret.p steps
      _ ≤ (Finset.univ : Finset E).card + 1 := Nat.add_le_add_right hSteps 1
  let M : ℕ := primes.sup (fun p => p.val)
  have hCap : ∀ p ∈ S, p.val ≤ M := by
    intro p hp
    exact Finset.le_sup (f := fun q : Nat.Primes => q.val) (hSubset hp)
  obtain ⟨hFinite, _, hTwo, _, _, hBounds⟩ :=
    Conjectures.Bsd.ClosureHwSPrimeCapFinite L hLegal M hCap
  refine ⟨hFinite, ?_, M, hCap, hTwo, hBounds⟩
  exact_mod_cast hCard
