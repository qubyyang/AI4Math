import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixReachesEmptyDetection : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} {a : ℕ} (M : Conjectures.Bsd.MegaC14C15.Mix T W a) {b : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q P : Conjectures.Bsd.SeedEcTower.HMat ℕ}, ((M.H b Q).full = ⊥ → M.Reaches b Q P ∅) ∧ (∀ {s : Finset (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Arr}, M.Reaches b Q P s → (∀ U : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut, U ≤ (M.H b Q).full → U ≠ ⊥ → ∃ f ∈ s, ¬ U ≤ f.ker ∧ ∀ V : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut, U ≤ V → V ≤ (M.H b Q).full → ¬ V ≤ f.ker) ∧ ((M.H b Q).full ≠ ⊥ → ∃ f ∈ s, ¬ (M.H b Q).full ≤ f.ker))) := by
  intro T W a M b Q P
  constructor
  · intro hfull
    constructor
    · intro f hf
      exact (Finset.notMem_empty f hf).elim
    · intro f hf
      exact (Finset.notMem_empty f hf).elim
    · intro f d m hf
      exact (Finset.notMem_empty f hf).elim
    · intro U hU _
      rw [hfull] at hU
      exact le_antisymm hU bot_le
  · intro s hs
    have detect (U : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut)
        (hU : U ≤ (M.H b Q).full) (hne : U ≠ ⊥) : ∃ f ∈ s, ¬ U ≤ f.ker := by
      by_contra h
      apply hne
      apply hs.joint hU
      intro f hf
      by_contra hk
      exact h ⟨f, hf, hk⟩
    constructor
    · intro U hU hne
      obtain ⟨f, hf, hk⟩ := detect U hU hne
      exact ⟨f, hf, hk, fun _ hUV _ hVk => hk (le_trans hUV hVk)⟩
    · exact detect (M.H b Q).full le_rfl
