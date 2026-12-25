import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1

theorem Conjectures.Bsd.WavecChartColumnsWeave : (Conjectures.Bsd.LowerWaveCV1.ChartColumnsWeaveTheory) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G S T c c' A B f h
    exact ⟨fun hx => h.iff hx, fun hx => h.eq hx⟩
  · intro G X c h
    exact ⟨fun A i => (h.inc A i).pole_eq, fun A i => (h.pr A i).pole_eq⟩
  · intro G S c A B f h
    exact ⟨h.deg_ker_im, h.pole_eq, h.iso⟩
  · intro C _ Γ _ W X α β Λ M g g' c e b hg eq p
    exact hg.rebase eq p
  · intro C _ _ Γ _ W α Λ U V g d φ _ hg
    exact hg.pull φ
