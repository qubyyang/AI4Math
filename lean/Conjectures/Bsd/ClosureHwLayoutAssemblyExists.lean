import Mathlib
import Conjectures.Bsd.ClosureHwJointSminusCost
import Conjectures.Bsd.ClosureHwEpsLayoutMin
import Conjectures.Bsd.ClosureHwCapsLayoutMax

theorem Conjectures.Bsd.ClosureHwLayoutAssemblyExists : ((∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ ε K B P : ℝ, ∃ k : ℕ, 0 < ε ∧ ε ≤ 1 / 10 ∧ 0 ≤ K ∧ 0 ≤ B ∧ 2 ≤ P ∧ 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ L.ret.p ∈ S ∧ (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) ∧ (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) ∧ (∀ i : I, (L.slot (i, false)).b * (L.slot (i, false)).m ≤ K) ∧ (∀ i : I, (L.slot (i, false)).b ≤ B) ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K) ∧ (∀ j : I × Bool, (L.slot j).m ≤ K / 1000) ∧ (L.ret.p.val : ℝ) ≤ P ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ ((Finset.univ : Finset I).card : ℝ) ∧ (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → L.cost / (L.d.N : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ L.cost ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) * (L.d.N : ℝ) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) / (ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / ε) * (Real.sqrt (((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) / (ε * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) / (ε * Real.log 200) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / ε ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / ε) ^ 2 * ((S.ncard : ℝ) - 1))) := by
  intro I E _ _ S L hL
  classical
  obtain ⟨ε, hε, hεmax, hfalse, hall, _, hdistinct, _⟩ :=
    Conjectures.Bsd.ClosureHwEpsLayoutMin L hL
  obtain ⟨K, B, P, hK, hB, hKfalse, hBfalse, hKall, _, hm, hP, hPtwo, _⟩ :=
    Conjectures.Bsd.ClosureHwCapsLayoutMax L hL
  obtain ⟨k, hk, hη, hret, hjoint⟩ :=
    Conjectures.Bsd.ClosureHwJointSminusCost L hL
  refine ⟨ε, K, B, P, k, ?_⟩
  rintro ⟨hε', hεmax', hK', hB', hPtwo', hk', hη', hret', hfalse', hall',
    hKfalse', hBfalse', hKall', hm', hP', hdistinct', hslot⟩ hS
  exact hjoint ε K B P hε hK hB hfalse hall hslot hS hP hKfalse hBfalse
