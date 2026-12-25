import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1

theorem Conjectures.Cuts.Refute1cbb3d9ab52e56b8eb16aa9d : ¬ (Conjectures.Bsd.LowerWaveCV1.WorldRawGroupSelectorTheory) := by
  intro h
  obtain ⟨s⟩ := h.2.2.2 ℤ Empty
  have he : (Set.univ : Set Empty)ᶜ = Set.univ := by
    ext x
    cases x
  have hc := s.event_compl Set.univ
  rw [he, s.event_univ] at hc
  have hz : (0 : ℤ) ∈ (Set.univ : Set ℤ)ᶜ := by
    rw [← hc]
    exact Set.mem_univ _
  exact hz (Set.mem_univ _)
