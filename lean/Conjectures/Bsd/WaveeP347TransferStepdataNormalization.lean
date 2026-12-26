import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepdataNormalization : (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → (∀ n : ℕ, 0 < (Y n).rk ∧ 0 < ((B' n).restr (s (n + 1) \ s n)).detP ∧ (Y n).rk = (((B' n).restr (s (n + 1) \ s n)).detP)⁻¹) ∧ (∀ m n : ℕ, m ≤ n → s m ⊆ s n) ∧ (∀ m n : ℕ, m ≤ n → (s m).card ≤ (s n).card) ∧ (∀ n : ℕ, s (n + 1) = s n ∨ (s n).card < (s (n + 1)).card)) := by
  intro s B' N inst Y h
  have hs : Monotone s := monotone_nat_of_le_succ h.mono
  refine ⟨?_, fun _ _ hmn => hs hmn, fun _ _ hmn => Finset.card_le_card (hs hmn), ?_⟩
  · intro n
    let A := (B' n).restr (s (n + 1) \ s n)
    have hn : A.detP * (Y n).rk = 1 := h.norm n
    have hd : 0 < A.detP := by
      refine lt_of_le_of_ne A.detP_nonneg ?_
      intro hz
      rw [← hz, zero_mul] at hn
      exact zero_ne_one hn
    have hr : (Y n).rk = A.detP⁻¹ := by
      rw [← one_div, eq_div_iff hd.ne', mul_comm]
      exact hn
    exact ⟨hr.symm ▸ inv_pos.mpr hd, hd, hr⟩
  · intro n
    rcases le_or_gt (s (n + 1)).card (s n).card with hle | hlt
    · exact Or.inl (Finset.eq_of_subset_of_card_le (h.mono n) hle).symm
    · exact Or.inr hlt
