import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepInterval : (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → (∀ m Nn : ℕ, (∏ n ∈ Finset.Ico m (m + Nn), ((B' n).restr (s (n + 1) \ s n)).detP) * (∏ n ∈ Finset.Ico m (m + Nn), (Y n).rk) = 1) ∧ (∀ m Nn : ℕ, (s (m + Nn)).card = (s m).card + ∑ n ∈ Finset.Ico m (m + Nn), (s (n + 1) \ s n).card) ∧ (∀ n : ℕ, (Conjectures.Bsd.SeedC04.WallDom.rat (s (n + 1) \ s n)).Valid (B' n) ∧ (B' n).PosDefOn (s (n + 1) \ s n) ∧ (∀ i j : ℕ, i ≠ j → B' n i j = 0)) ∧ (∀ i m Nn : ℕ, m ≤ i → i < m + Nn → Disjoint (s m) (s (i + 1) \ s i) ∧ s (i + 1) \ s i ⊆ s (m + Nn))) := by
  intro s B' N inst Y h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m Nn
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun n _ => h.norm n
  · intro m Nn
    induction Nn with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right m k),
        ← Nat.add_assoc, ← ih]
      exact (Finset.card_sdiff_add_card_eq_card (h.mono (m + k))).symm.trans
        (Nat.add_comm _ _)
  · intro n
    exact ⟨h.valid n, h.posDef n, fun i j hij => h.diag n hij⟩
  · intro i m Nn hmi hi
    have hs : Monotone s := monotone_nat_of_le_succ h.mono
    have hsub : s m ⊆ s i := hs hmi
    refine ⟨Finset.disjoint_left.mpr ?_, Finset.Subset.trans Finset.sdiff_subset
      (hs (Nat.succ_le_of_lt hi))⟩
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 (hsub hx)
