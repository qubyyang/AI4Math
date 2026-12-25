import Conjectures.Bsd.ClosureBridgeLowerMega

theorem Conjectures.Bsd.BridgeLowerEcMrpC11C13ToShort : (∀ [Conjectures.Bsd.SeedC03.Sheet.UPTheory] [Conjectures.Bsd.SeedC04.EvalTheory], Conjectures.Bsd.BridgeLowerMega.MegaEcMrpCoreBundle → Conjectures.Bsd.BridgeLowerMega.C04C10StageInputs → Conjectures.Bsd.BridgeLowerMega.C07C08LowerSupply → Conjectures.Bsd.BridgeLowerMega.C08SpineBundle → Conjectures.Bsd.BridgeLowerMega.MegaC11C13Bundle → Conjectures.Bsd.BridgeLowerMega.MegaC14C15FullBundle → Conjectures.Bsd.BridgeLowerMega.EcMrpToSeedEcAdapter → Conjectures.Bsd.BridgeLowerMega.C09C10ToC11C13Adapter → Conjectures.Bsd.BridgeLowerMega.C11C13ToC14C15Adapter → Conjectures.Bsd.BridgeLowerMega.ShortCurvePointAdapter → Conjectures.Bsd.BridgeLowerMega.SpineLowerShort ∧ Conjectures.Bsd.BridgeLowerMega.PortShortTrackData) := by
  intro up ev core stages supply spine middle last ecAdapter midAdapter finalAdapter curveAdapter
  have lower : Conjectures.Bsd.BridgeLowerMega.SpineLowerShort := by
    intro a b h k hk order
    have room := stages.build (h := h) hk order (ecAdapter.toSeedEc core.tower)
    have mix := midAdapter.toC11C13 supply spine middle room
    have inputs := finalAdapter.toC14C15 last.horizontal last.arithmetic mix
    obtain ⟨T, laws, levels, bridge, hE, W, coords, complete, scaled, Ps, regular,
      gs, hd, bm, M, mixCore, energy, transfer, translates, cfg⟩ := inputs.exists_final
    exact curveAdapter.map_indep (h := h) T.E hE
      (@Conjectures.Bsd.MegaC14C15.C15.Stage.points last.c15Stage T laws levels bridge
        W coords complete scaled Ps regular k gs hd bm M mixCore energy transfer translates cfg)
  refine ⟨lower, ?_⟩
  intro a b h k hk order
  obtain ⟨P, independent⟩ := lower a b h k hk order
  unfold Conjectures.Bsd.BridgeLowerMega.TrackQuadDatum
  refine ⟨1, fun _ => (200 : ℚ) * k, by norm_num, ?_, P, 0, 1, ?_⟩
  · intro i
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk
    norm_num only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, mul_one]
    exact le_self_pow₀ (by linarith) (by decide)
  · intro w hw hsize
    have hw0 := independent w hw
    simp [hw0] at hsize
