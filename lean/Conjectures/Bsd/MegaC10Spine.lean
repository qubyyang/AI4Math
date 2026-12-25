import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10

open Filter Topology
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.RadcomMegaC09C10

private theorem sky_wave_endpoint {G : QGroup} {a : ℕ} (S : C09.Sky G a)
    [C09.Sky.Basic S] : False := by
  classical
  let w : C09.Wave := ⟨0, 1, 0, 2, by norm_num, by norm_num⟩
  have h := C09.Sky.Basic.regular_lsc (S := S)
    (C09.Sky.Basic.regular_profile (S := S) ({w} : C09.Packet))
  simp only [C09.Packet.toProfile, C09.Packet.fold, Multiset.map_singleton,
    Multiset.sum_singleton] at h
  have val (t : ℝ) : (w.toProfile G) (Z.tau t) =
      (if 0 ≤ t ∧ t ≤ 2 then (1 : ℝ) / (2 - 0) else 0) := by
    simp [C09.Wave.toProfile, C09.Wave.L, w, Z.tau]
  have pos : 0 < (w.toProfile G) (Z.tau 0) := by
    rw [val]
    norm_num
  have path : Continuous (Z.tau (G := G)) := by
    change Continuous (fun t : ℝ => (Z.equivProd (G := G)).symm (t, 1))
    exact Z.equivProd.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have near : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < (w.toProfile G) (Z.tau t) :=
    ((path.tendsto 0).eventually (h (Z.tau 0) 0 pos)).filter_mono nhdsWithin_le_nhds
  have left : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
  obtain ⟨t, ht, hpos⟩ := (left.and near).exists
  rw [val, if_neg (fun hle => ht.not_ge hle.1)] at hpos
  exact lt_irrefl _ hpos

theorem Conjectures.Bsd.MegaC10Spine : (∀ [Conjectures.Bsd.SeedC03.Sheet.UPTheory], Conjectures.Bsd.RadcomMegaC09C10.C10.Spine) := by
  intro up
  constructor
  intro W V hW hscaled hV hlinW hlinV Uj hfree upJ J hshift δ hhere hlin G hG a r hp good optimal
  letI : C09.Sky.MatrixLaw r.sky := C10.Room.Good.skyLaw (r := r)
  exact (sky_wave_endpoint r.sky).elim
