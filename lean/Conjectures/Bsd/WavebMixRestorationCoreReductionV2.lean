import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixRestorationCoreReductionV2 : (((∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} {a : ℕ} [T.Laws] [W.Here] (gs : Conjectures.Bsd.MegaC14C15.GaugeSpec T.E) (M : Conjectures.Bsd.MegaC14C15.Mix T W a) [Conjectures.Bsd.MegaC14C15.Mix.Laws M] [Conjectures.Bsd.MegaC14C15.Mix.Action M gs] [Conjectures.Bsd.MegaC14C15.Mix.Energy M], Nonempty (W.Linear ℂ) → ∀ {b : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q P D : Conjectures.Bsd.SeedEcTower.HMat ℕ}, b.OK Q → b.OK P → D.Step → D.On b.aux → Conjectures.Bsd.MegaC14C15.hmatInner D b.gram = 0 → P - D ≤ Q → ∃ s : Finset (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Arr, M.Reaches b Q P s) ↔ Conjectures.Bsd.LowerWaveBV1.RestorationCore) ∧ (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} {a : ℕ} (M : Conjectures.Bsd.MegaC14C15.Mix T W a) {b : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q P : Conjectures.Bsd.SeedEcTower.HMat ℕ} {s : Finset (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Arr}, M.Reaches b Q P s → ∀ U : (Conjectures.Bsd.MegaC14C15.Sheet.Back W.G).Cut, U ≤ (M.H b Q).full → U ≠ ⊥ → ∃ f ∈ s, ¬ U ≤ f.ker)) := by
  constructor
  · constructor
    · intro h
      constructor
      · exact @h
      · intro T W a hT hW gs M hL hA hE hℂ
        constructor
        intro b Q P D
        exact h gs M hℂ (b := b) (Q := Q) (P := P) (D := D)
    · rintro ⟨h, _⟩
      exact @h
  · intro T W a M b Q P s hr U hU hne
    by_contra hn
    apply hne
    apply hr.joint hU
    intro f hf
    by_contra hk
    exact hn ⟨f, hf, hk⟩
