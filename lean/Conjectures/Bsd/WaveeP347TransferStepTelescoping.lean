import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepTelescoping : (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → (∀ Nn : ℕ, (∏ n ∈ Finset.range Nn, ((B' n).restr (s (n + 1) \ s n)).detP) * (∏ n ∈ Finset.range Nn, (Y n).rk) = 1) ∧ (∀ Nn : ℕ, (s Nn).card = (s 0).card + ∑ n ∈ Finset.range Nn, (s (n + 1) \ s n).card) ∧ (∀ i j : ℕ, i < j → Disjoint (s (i + 1) \ s i) (s (j + 1) \ s j)) ∧ (∀ i Nn : ℕ, i < Nn → s (i + 1) \ s i ⊆ s Nn)) := by
  intro s B' N inst Y h
  have hs : Monotone s := monotone_nat_of_le_succ h.mono
  have inc : ∀ i j : ℕ, i < j → s (i + 1) \ s i ⊆ s j := by
    intro i j hij
    exact Finset.Subset.trans Finset.sdiff_subset (hs (Nat.succ_le_of_lt hij))
  refine ⟨?_, ?_, ?_, inc⟩
  · intro Nn
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun n _ => h.norm n
  · intro Nn
    induction Nn with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc, ← ih, Nat.add_comm (s n).card]
      exact (Finset.card_sdiff_add_card_eq_card (h.mono n)).symm
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 (inc i j hij ha)
