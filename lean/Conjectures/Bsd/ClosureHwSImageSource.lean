import Mathlib
import Conjectures.Bsd.ClosureHwLegalInjectiveRoute
import Conjectures.Bsd.ClosureHwCoverPosSource

theorem Conjectures.Bsd.ClosureHwSImageSource : ((∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∀ a : E, (L.step a).q.1 ∈ S ∧ (L.step a).q.1 ≠ L.ret.p) ∧ (∀ p ∈ (Finset.univ.image (fun a : E => (L.step a).q.1)), p ∈ S ∧ p ≠ L.ret.p) ∧ (S.Finite → (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) ≤ (S.ncard : ℝ) ∧ (L.ret.p ∈ S → (((Finset.univ.image (fun a : E => (L.step a).q.1)).card : ℕ) : ℝ) + 1 ≤ (S.ncard : ℝ))) ∧ ∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 * (S.ncard : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε ∧ (L.ret.p ∈ S → (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) / ε) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (L.cost / ((L.d.N : ℝ) * ε * Real.log 200))))))) := by
  intro I E _ _ S L hL
  let T := Finset.univ.image (fun a : E => (L.step a).q.1)
  have hstep := (Conjectures.Bsd.ClosureHwLegalInjectiveRoute L hL).2.1
  have himage : ∀ p ∈ T, p ∈ S ∧ p ≠ L.ret.p := by
    intro p hp
    change p ∈ Finset.univ.image (fun a : E => (L.step a).q.1) at hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact hstep a
  have hcounts (hS : S.Finite) :
      (T.card : ℝ) ≤ (S.ncard : ℝ) ∧
        (L.ret.p ∈ S → (T.card : ℝ) + 1 ≤ (S.ncard : ℝ)) := by
    have hsub : T ⊆ hS.toFinset := by
      intro p hp
      exact hS.mem_toFinset.mpr (himage p hp).1
    have hcard : T.card ≤ S.ncard := by
      rw [Set.ncard_eq_toFinset_card S hS]
      exact Finset.card_le_card hsub
    refine ⟨by exact_mod_cast hcard, ?_⟩
    intro hret
    have hnot : L.ret.p ∉ T := fun hp => (himage _ hp).2 rfl
    have hins : insert L.ret.p T ⊆ hS.toFinset := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hS.mem_toFinset.mpr hret
      · exact hsub hp
    have hcard' : T.card + 1 ≤ S.ncard := by
      rw [Set.ncard_eq_toFinset_card S hS, ← Finset.card_insert_of_notMem hnot]
      exact Finset.card_le_card hins
    exact_mod_cast hcard'
  refine ⟨hstep, himage, hcounts, ?_⟩
  intro ε hε hell hpos hS
  have hcover := (Conjectures.Bsd.ClosureHwCoverPosSource L hL).2.2.2.2
  obtain ⟨hmain, hsum, _, hslots⟩ :=
    hcover ε (S.ncard : ℝ) hε hell hpos (hcounts hS).1
  refine ⟨hmain, hsum, hslots, ?_⟩
  intro hret
  have hbound : (T.card : ℝ) ≤ (S.ncard : ℝ) - 1 :=
    le_sub_iff_add_le.mpr ((hcounts hS).2 hret)
  exact (hcover ε ((S.ncard : ℝ) - 1) hε hell hpos hbound).1
