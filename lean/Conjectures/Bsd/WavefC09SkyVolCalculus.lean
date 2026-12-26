import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolCalculus : (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], (∀ {ι : Type} [Fintype ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → ∀ k : ι → ℝ, S.vol E' k ≤ S.vol Conjectures.Bsd.LowerWaveFV1.ProfileEdges.zeroEdge k) ∧ (∀ {ι : Type} [Fintype ι] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → ∀ (k : ι → ℝ) (i : ι) {t : ℝ}, 0 ≤ t → S.vol E' k ≤ S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t) ∧ S.vol E' (k + Conjectures.Bsd.LowerWaveFV1.atOne i t) ≤ S.vol E' k + t * S.vol (E'.erase i) (Conjectures.Bsd.LowerWaveFV1.verase k i)) ∧ (∀ {ι : Type} [Fintype ι] (B' : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (k r u : ι → ℝ), S.v ((B'.rescale r).rescale u) (fun i => Real.exp (u i) * (Real.exp (r i) * k i)) = Real.exp (∑ i, u i) * (Real.exp (∑ i, r i) * S.v B' k)) ∧ (∀ {ι : Type} [Fintype ι] (B' : Conjectures.Bsd.LowerWaveFV1.Edges ι Conjectures.Bsd.LowerWaveFV1.Packet) (k : ι → ℝ), S.v (B'.rescale 0) k = S.v B' k)) := by
  intro G a S hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι inst E hE k
    rw [Sky.Basic.zero (S := S) k]
    exact Sky.Basic.bound (S := S) hE k
  · intro ι inst E hE k i t ht
    have h := Sky.Basic.secant (S := S) hE k i ht
    exact ⟨sub_nonneg.mp h.1, (sub_le_iff_le_add.mp h.2).trans_eq (add_comm _ _)⟩
  · intro ι inst B k r u
    rw [Sky.Basic.scale (S := S) (B.rescale r) (fun i => Real.exp (r i) * k i) u,
        Sky.Basic.scale (S := S) B k r]
  · intro ι inst B k
    simpa using Sky.Basic.scale (S := S) B k 0
