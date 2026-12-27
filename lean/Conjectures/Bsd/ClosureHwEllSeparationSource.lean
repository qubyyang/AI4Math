import Mathlib
import Conjectures.Bsd.ClosureHwEtaTaxlogCost
import Conjectures.Bsd.ClosureHwKElimAssembly

open scoped BigOperators

theorem Conjectures.Bsd.ClosureHwEllSeparationSource : ((∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ ∀ δ C P : ℝ, 0 < δ → (∀ j1 j2 : I × Bool, (L.slot j1).ℓ ≠ (L.slot j2).ℓ → δ ≤ |(L.slot j1).ℓ - (L.slot j2).ℓ|) → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) → (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → (L.ret.p.val : ℝ) ≤ P → L.cost ≤ C * (L.d.N : ℝ) → (∀ j : I × Bool, δ ≤ (L.slot j).ℓ) ∧ (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) ∧ (∀ j : I × Bool, (L.slot j).taxLog L.d ≤ Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / δ)) ∧ ((Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)).card : ℝ) ≤ 1 / (10 * δ) + 1 ∧ 0 ≤ C ∧ (∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ (Real.sqrt (C / (δ * Real.log (200 * (L.d.N : ℝ))))) ∧ (L.slot j).m ≤ (Real.sqrt (C / (δ * Real.log (200 * (L.d.N : ℝ))))) / 1000) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / δ) ^ 2 * ((S.ncard : ℝ) - 1) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (C / (δ * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / δ) * (Real.sqrt (C / (δ * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ C / (δ * Real.log (200 * (L.d.N : ℝ))) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / δ ∧ ((Finset.univ : Finset E).card : ℝ) ≤ ((2 * Real.log P) / δ) ^ 2 * ((S.ncard : ℝ) - 1))) := by
  intro I E _ _ S L hL
  obtain ⟨k, hk, hη, htax, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwEtaTaxlogCost L hL
  obtain ⟨_, -, -, -, hK⟩ := Conjectures.Bsd.ClosureHwKElimAssembly L hL
  refine ⟨k, hk, hη, ?_⟩
  intro δ C P hδ hsep hfloor hfalse hmass hfinite hP hcost
  refine ⟨hfloor, hfalse, ?_, ?_, hK δ C P hδ hfloor hfalse hmass hfinite hP hcost⟩
  · intro j
    have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hN : (0 : ℝ) < (L.d.N : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
    have hnum : 0 < 4 * (k : ℝ) * (L.d.N : ℝ) := by positivity
    rw [(htax j).2]
    exact Real.log_le_log (div_pos hnum (lt_of_lt_of_le hδ (hfloor j)))
      (div_le_div_of_nonneg_left hnum.le hδ (hfloor j))
  · have pack (s : Finset ℝ) :
        ∀ B : ℝ, 0 ≤ B → (∀ x ∈ s, δ ≤ x ∧ x ≤ B) →
          (∀ x ∈ s, ∀ y ∈ s, x < y → δ ≤ y - x) →
          (s.card : ℝ) * δ ≤ B := by
      induction s using Finset.induction_on_max with
      | empty =>
        intro B hB _ _
        simpa using hB
      | insert a s hmax ih =>
        intro B _ hbounds hgap
        have ha : a ∈ insert a s := Finset.mem_insert_self a s
        have haBounds := hbounds a ha
        have htail : (s.card : ℝ) * δ ≤ a - δ := by
          apply ih (a - δ) (sub_nonneg.mpr haBounds.1)
          · intro x hx
            have hx' : x ∈ insert a s := Finset.mem_insert_of_mem hx
            exact ⟨(hbounds x hx').1,
              le_sub_comm.mp (hgap x hx' a ha (hmax x hx))⟩
          · intro x hx y hy hxy
            exact hgap x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
        have hnot : a ∉ s := fun hs => (lt_irrefl a) (hmax a hs)
        rw [Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
        nlinarith only [htail, haBounds.2]
    let t := Finset.univ.image (fun j : I × Bool => (L.slot j).ℓ)
    have ht : (t.card : ℝ) * δ ≤ 1 / 10 := by
      apply pack t (1 / 10) (by norm_num)
      · intro x hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨hfloor j, (L.slot j).short⟩
      · intro x hx y hy hxy
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
        simpa only [abs_of_nonneg (sub_nonneg.mpr hxy.le)] using hsep j i hxy.ne.symm
    have hcard : (t.card : ℝ) ≤ 1 / (10 * δ) :=
      (le_div_iff₀ (by positivity : 0 < 10 * δ)).2 (by nlinarith only [ht])
    exact hcard.trans (le_add_of_nonneg_right zero_le_one)
