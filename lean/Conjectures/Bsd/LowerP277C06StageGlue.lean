import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.LowerSweetSpotV1
open Conjectures.Bsd.RadcomMegaC07C08 (cohN)

private theorem splitting_bound (C : Sheet) [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [SheetSplitting C] :
    let X := (1 : C.Ob)
    let A := X.plus X
    let u := (X.inl X).im
    let s := u * A.full
    let z := (X.id * A.swap A).map s
    len X.full * len X.full ≤ len (s ⊔ z) - len (s ⊓ z) := by
  intro X A u s z
  have hu : u ≤ (X * A).full := by
    rw [show X * A = A from one_mul A]
    exact (X.inl X).im_le_full
  obtain ⟨v, hv, hd⟩ := SheetSplitting.descent (X := X) (A := A) hu
  have hm (f : C.Arr) (hf : f.On A X) (he : f.Epi) :
      f.map (v * A.full) = v := by
    have h := Rectangle.map_mul (f := X.id) (g := f) (U := v) (V := A.full)
      hv (by rw [hf.src])
    have hf' : f.map A.full = X.full :=
      (Arr.map_full hf.src).trans (he.trans (congrArg Ob.full hf.tgt))
    rw [show X.id = 1 from Tensor.id_one, one_mul] at h
    have hi : (1 : C.Arr).map v = v := by
      rw [← Tensor.id_one, Ob.map_id, inf_of_le_left hv]
    rw [hi, hf', show X.full = 1 from Rectangle.full_one, mul_one] at h
    exact h
  have h₁ := (X.fst X).gap_map_le u (v * A.full)
  have h₂ := (X.snd X).gap_map_le (v * A.full) u
  have hleft : (X.fst X).map u = X.full := by
    unfold u
    rw [← Arr.im_comp, Ob.fst_inl, Ob.im_id]
  have hright : (X.snd X).map u = ⊥ := by
    unfold u
    rw [← Arr.im_comp, Ob.snd_inl, Ob.im_zero]
  rw [hleft, hm _ ⟨rfl, rfl⟩ Ob.epi_fst] at h₁
  rw [hright, hm _ ⟨rfl, rfl⟩ Ob.epi_snd] at h₂
  have hl : len X.full ≤ dist u (v * A.full) := by
    have h := add_le_add h₁ h₂
    change gap X.full v + gap v ⊥ ≤ dist u (v * A.full) at h
    rw [gap, gap, inf_of_le_right hv, inf_bot_eq, Cut.len_bot] at h
    simpa only [sub_zero, sub_add_cancel] using h
  change dist u (v * A.full) * A.rk ≤ dist s z at hd
  have hb := (mul_le_mul_of_nonneg_right hl A.rk_nonneg).trans hd
  have ha : A.rk = len X.full + len X.full := Ob.rk_plus X X
  rw [ha, Cut.dist_eq, d1_eq_sub] at hb
  nlinarith only [hb, sq_nonneg (len X.full)]

private theorem splitting_rescale (C : Sheet) [C.Tensor] [C.Rectangle]
    [C.Length] [C.Ranked] [C.ProductLength]
    (split : ∀ [l : C.Length] [r : C.Ranked], SheetSplitting C) : False := by
  let X := (1 : C.Ob)
  let A := X.plus X
  let s := (X.inl X).im * A.full
  let z := (X.id * A.swap A).map s
  let t := len (s ⊔ z) - len (s ⊓ z) + 1
  have ht : 0 < t := by
    unfold t
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr
      (len_mono (inf_le_left.trans le_sup_left))) zero_lt_one
  have strict : StrictMono (len : C.Cut → ℝ) := Ranked.strict
  -- State the bound in the original length before introducing the scaled instance.
  have b : (t * len X.full) * (t * len X.full) ≤
      t * len (s ⊔ z) - t * len (s ⊓ z) := by
    let L : C.Length :=
      { eval := fun U => t * len U
        zero := by rw [Cut.len_bot, mul_zero]
        val := by
          intro U V
          rw [← mul_add, len_val, mul_add]
        map := by
          intro f U hU
          rw [← mul_add, f.len_map_add hU]
        mono := fun _ _ h => mul_le_mul_of_nonneg_left (len_mono h) ht.le }
    have R : @Ranked C L :=
      ⟨fun _ _ h => mul_lt_mul_of_pos_left (strict h) ht⟩
    exact @splitting_bound C _ _ L R (@split L R)
  have hone : len X.full = 1 := by
    rw [show X.full = 1 from Rectangle.full_one, ProductLength.len_one]
  rw [hone, mul_one, ← mul_sub] at b
  have hlt : len (s ⊔ z) - len (s ⊓ z) < t := lt_add_one _
  exact (not_lt_of_ge b) (mul_lt_mul_of_pos_left hlt ht)

theorem Conjectures.Bsd.LowerP277C06StageGlue : (Conjectures.Bsd.LowerSweetSpotV1.GlueC06Stage) := by
  intro up theory marker paired
  constructor
  intro T laws levels bridge W P coords dense trimmed monster tor scaled regular linear
    wide length tensor neutralLinear tag sep input
  exfalso
  apply splitting_rescale (cohN W)
  intro l r
  exact SplitTheoryAndNSat.neutral_splitting W
