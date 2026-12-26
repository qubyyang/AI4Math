import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyBasicMonotone : (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Basic] {ι : Type} [Fintype ι] {E : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G} (hE : E.Lsc), (∀ k k' : ι → ℝ, (∀ i, k i ≤ k' i) → S.vol E k ≤ S.vol E k') ∧ (∀ k : ι → ℝ, (∀ i, k i ≤ 0) → Nonempty ι → S.vol E k = 0) ∧ (∀ (k : ι → ℝ) (i : ι) {s : ℝ}, 0 ≤ s → S.vol E (k + Conjectures.Bsd.LowerWaveFV1.atOne i s) ≤ S.vol E k + s * S.vol (E.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i))) := by
  classical
  intro G a S hS ι hι E hE
  refine ⟨?_, ?_, ?_⟩
  · intro k k' hkk'
    let w (t : Finset ι) (j : ι) := if j ∈ t then k' j else k j
    have mono (t : Finset ι) : S.vol E k ≤ S.vol E (w t) := by
      induction t using Finset.induction_on with
      | empty =>
        have hw : w ∅ = k := by funext j; simp [w]
        exact le_of_eq (congrArg (S.vol E) hw.symm)
      | @insert i t hi ih =>
        have hw : w (insert i t) = w t + atOne i (k' i - k i) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [w, atOne, hi] <;> ring
          · simp [w, atOne, hj]
        rw [hw]
        exact ih.trans (sub_nonneg.mp
          (Sky.Basic.secant (S := S) hE (w t) i (sub_nonneg.mpr (hkk' i))).1)
    have hw : w Finset.univ = k' := by funext j; simp [w]
    simpa only [hw] using mono Finset.univ
  · intro k hk hne
    obtain ⟨i⟩ := hne
    refine le_antisymm ?_ (Sky.Basic.nonneg (S := S) E k)
    exact (Sky.Basic.bound (S := S) hE k).trans_eq
      (Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right (hk i)))
  · intro k i s hs
    exact sub_le_iff_le_add'.mp (Sky.Basic.secant (S := S) hE k i hs).2
