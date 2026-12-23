import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomTwoCores : (by classical exact ∀ {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (ν : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure ν] {A : Set X}, MeasurableSet A → ∀ {ε : ℝ}, 0 < ε → ∃ F ⊆ A, ∃ F' ⊆ Aᶜ, IsClosed F ∧ IsClosed F' ∧ ν.real (F ∪ F')ᶜ < ε) := by
  classical
  intro X _ _ _ _ _ _ ν _ A hA ε hε
  have hε2 : (0 : ENNReal) < ENNReal.ofReal (ε / 2) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨F, hFA, hFclosed, hFlt⟩ :=
    hA.exists_isClosed_sdiff_lt (MeasureTheory.measure_ne_top ν A) (ne_of_gt hε2)
  obtain ⟨F', hF'Ac, hF'closed, hF'lt⟩ :=
    hA.compl.exists_isClosed_sdiff_lt (MeasureTheory.measure_ne_top ν Aᶜ) (ne_of_gt hε2)
  refine ⟨F, hFA, F', hF'Ac, hFclosed, hF'closed, ?_⟩
  have hsub : (F ∪ F')ᶜ ⊆ (A \ F) ∪ (Aᶜ \ F') := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hx
    by_cases hxa : x ∈ A
    · exact Or.inl ⟨hxa, hx.1⟩
    · exact Or.inr ⟨hxa, hx.2⟩
  have hlt : ν (F ∪ F')ᶜ < ENNReal.ofReal ε := by
    calc
      ν (F ∪ F')ᶜ ≤ ν ((A \ F) ∪ (Aᶜ \ F')) := MeasureTheory.measure_mono hsub
      _ ≤ ν (A \ F) + ν (Aᶜ \ F') := MeasureTheory.measure_union_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hFlt hF'lt
      _ = ENNReal.ofReal (ε / 2 + ε / 2) := by
          rw [ENNReal.ofReal_add (by linarith) (by linarith)]
      _ = ENNReal.ofReal ε := by ring_nf
  rw [MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_lt_of_lt_ofReal hlt)
