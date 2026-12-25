import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet

theorem Conjectures.Bsd.ClosureVmarkCopairApi : ((∀ {C : Conjectures.Bsd.SeedC03.Sheet} (f g : C.Arr), (f.copair g).src = f.src.plus g.src ∧ (f.copair g).tgt = f.tgt) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {X Y Z : C.Ob} {f g : C.Arr}, f.On X Z → g.On Y Z → (f.copair g).On (X.plus Y) Z) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} (f g : C.Arr) (z : C.El), f.copair g z = f (f.src.fst g.src z) + f.tgt.id (g (f.src.snd g.src z))) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {f g : C.Arr}, f.tgt = g.tgt → ∀ z : C.El, f.copair g z = f (f.src.fst g.src z) + g (f.src.snd g.src z)) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {X Y : C.Ob} {f g : C.Arr}, f.src = X → g.src = Y → f.tgt = g.tgt → ∀ x y : C.El, f.copair g (X.zip Y x y) = f x + g y) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {X Y : C.Ob} {f g : C.Arr}, f.src = X → g.src = Y → (f.copair g).comp (X.inl Y) = f) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {X Y : C.Ob} {f g : C.Arr}, f.src = X → g.src = Y → f.tgt = g.tgt → (f.copair g).comp (X.inr Y) = g) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {f g : C.Arr} (a : C.Arr), f.tgt = g.tgt → a.comp (f.copair g) = (a.comp f).copair (a.comp g)) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {f g a b : C.Arr}, a.tgt = f.src → b.tgt = g.src → (f.copair g).comp (a.plus b) = (f.comp a).copair (g.comp b)) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {f g a b : C.Arr}, a.tgt = f.src → b.tgt = g.src → (f.copair g).comp (a.pair b) = f.comp a + g.comp b) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {X Y : C.Ob} {f g : C.Arr}, f.src = X → g.src = Y → f.tgt = g.tgt → ∀ U V : C.Cut, (f.copair g).map (X.box Y U V) = f.map U ⊔ g.map V) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {f g : C.Arr}, f.tgt = g.tgt → (f.copair g).im = f.im ⊔ g.im) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {f : C.Arr}, f.Epi → ∀ g : C.Arr, (f.copair g).Epi) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {f g : C.Arr}, g.Epi → f.tgt = g.tgt → (f.copair g).Epi) ∧ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} {f g : C.Arr}, f.tgt = g.tgt → ((f.copair g).Mono ↔ f.Mono ∧ g.Mono ∧ Disjoint f.im g.im))) := by
  have raw {C : Sheet} (f g : C.Arr) (z : C.El) :
      f.copair g z = f (f.src.fst g.src z) + f.tgt.id (g (f.src.snd g.src z)) :=
    congrArg (fun t => f (f.src.fst g.src z) + f.tgt.id (g t))
      (Arr.apply_id (f := f.src.snd g.src) rfl z)
  have evalZip {C : Sheet} (f g : C.Arr) (x y : C.El) :
      f.copair g (f.src.zip g.src x y) = f x + f.tgt.id (g y) := by
    rw [raw, Ob.fst_zip, Ob.snd_zip, Arr.apply_id (f := f) rfl,
      Arr.apply_id (f := g) rfl]
  have left {C : Sheet} (f g : C.Arr) :
      (f.copair g).comp (f.src.inl g.src) = f := by
    refine Arr.ext rfl rfl fun x => ?_
    rw [Arr.comp_apply, raw, Ob.fst_inl_apply, Ob.snd_inl_apply,
      Arr.apply_id (f := f) rfl, map_zero, map_zero, add_zero]
  have right {C : Sheet} (f g : C.Arr) (h : f.tgt = g.tgt) :
      (f.copair g).comp (f.src.inr g.src) = g := by
    refine Arr.ext rfl h fun x => ?_
    rw [Arr.comp_apply, raw, Ob.fst_inr_apply, Ob.snd_inr_apply,
      Arr.apply_id (f := g) rfl, Arr.id_apply_apply (f := g) h.symm, map_zero, zero_add]
  have imageBox {C : Sheet} (f g : C.Arr) (h : f.tgt = g.tgt) (U V : C.Cut) :
      (f.copair g).map (f.src.box g.src U V) = f.map U ⊔ g.map V := by
    rw [Ob.box, Arr.map_sup, ← Arr.map_comp, ← Arr.map_comp, left f g, right f g h]
  refine ⟨?_, ?_, @raw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C f g
    exact ⟨rfl, rfl⟩
  · intro C X Y Z f g hf hg
    exact ⟨congrArg₂ Ob.plus hf.src hg.src, hf.tgt⟩
  · intro C f g h z
    rw [raw, Arr.id_apply_apply (f := g) h.symm]
  · intro C X Y f g hf hg h x y
    rw [← hf, ← hg, evalZip, Arr.id_apply_apply (f := g) h.symm]
  · intro C X Y f g hf hg
    subst X Y
    exact left f g
  · intro C X Y f g hf hg h
    subst X Y
    exact right f g h
  · intro C f g a h
    exact Arr.comp_add a (f := f.comp (f.src.fst g.src))
      (g := g.comp (f.src.snd g.src)) ⟨rfl, h⟩
  · intro C f g a b ha hb
    refine Arr.ext rfl rfl fun z => ?_
    rw [Arr.comp_apply, Arr.plus_apply, ha, hb, evalZip, raw (f.comp a) (g.comp b)]
    rfl
  · intro C f g a b ha hb
    refine Arr.ext rfl rfl fun z => ?_
    rw [Arr.comp_apply, Arr.pair_apply', ha, hb, evalZip]
    rfl
  · intro C X Y f g hf hg h U V
    subst X Y
    exact imageBox f g h U V
  · intro C f g h
    change (f.copair g).map (f.src.plus g.src).full = f.im ⊔ g.im
    rw [← Ob.box_full_full, imageBox f g h]
    rfl
  · intro C f hf g
    apply Arr.Epi.of_comp (f := f.src.inl g.src)
    rw [left f g]
    exact hf
  · intro C f g hg h
    apply Arr.Epi.of_comp (f := f.src.inr g.src)
    rw [right f g h]
    exact hg
  · intro C f g h
    constructor
    · intro m
      have ml := m.comp (Ob.mono_inl (X := f.src) (Y := g.src)) rfl
      have mr := m.comp (Ob.mono_inr (X := f.src) (Y := g.src)) rfl
      rw [left f g] at ml
      rw [right f g h] at mr
      refine ⟨ml, mr, ?_⟩
      have d := m.map_inf (f.src.inl g.src).im (f.src.inr g.src).im
      rw [disjoint_iff.mp (Ob.disjoint_im_inl_inr (X := f.src) (Y := g.src)),
        Arr.map_bot, ← Arr.im_comp, ← Arr.im_comp, left f g, right f g h] at d
      exact disjoint_iff.mpr d.symm
    · rintro ⟨mf, mg, hd⟩
      apply Arr.mono_iff.mpr
      intro z hz he
      change z ∈ (f.src.plus g.src).full at hz
      rw [← Ob.box_full_full] at hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Ob.mem_box_iff_exists.mp hz
      rw [evalZip, Arr.id_apply_apply (f := g) h.symm] at he
      have hxy : f x ∈ f.im ⊓ g.im := by
        refine ⟨f.apply_mem_im x, ?_⟩
        rw [eq_neg_of_add_eq_zero_left he]
        exact Cut.neg_mem _ (g.apply_mem_im y)
      rw [disjoint_iff.mp hd, Cut.mem_bot] at hxy
      rw [hxy, zero_add] at he
      rw [Arr.mono_iff.mp mf hx hxy, Arr.mono_iff.mp mg hy he, Ob.zip_zero_zero]
