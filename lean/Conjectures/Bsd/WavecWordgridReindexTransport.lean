import Conjectures.Bsd.ClosureLowerWaveCV1

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC10C13c
open Conjectures.Bsd.LowerWaveCV1

namespace WavecGridProof

variable {C : Sheet}

private theorem pickEq {X Y : C.Ob} {P : C.Arr → Prop} {i : C.Arr}
    (hi : i.On X Y ∧ P i) (hu : ∀ j : C.Arr, j.On X Y ∧ P j → j = i) :
    Arr.pick X Y P = i := by
  have h : ∃! j : C.Arr, j.On X Y ∧ P j := ⟨i, hi, hu⟩
  unfold Arr.pick
  rw [dite_eq_left h]
  exact hu _ h.exists.choose_spec

-- The two linear-only laws need the inverse even on a sheet without a tensor.
private theorem inverseFacts {X Y : C.Ob} {f : C.Arr} (hf : f.On X Y) (hi : f.Iso) :
    f.inv.On Y X ∧ f.inv.Iso ∧ f.comp f.inv = Y.id ∧ f.inv.comp f = X.id := by
  have ex (x : C.El) := hi.epi.surj (f.tgt.id_mem x)
  choose g hg he using ex
  let b : C.El →+ C.El := {
    toFun := g
    map_zero' := by
      apply hi.mono.inj (hg _) (Cut.zero_mem _)
      rw [he, map_zero, map_zero]
    map_add' := by
      intro x y
      apply hi.mono.inj (hg _) (Cut.add_mem _ (hg _) (hg _))
      rw [he, map_add, map_add, he, he]
  }
  have left (x : C.El) : g (f x) = f.src.id x := by
    apply hi.mono.inj (hg _) (f.src.id_mem x)
    rw [he, Ob.id_apply (f.apply_mem x), Arr.apply_id (f := f) rfl]
  have good : b ∈ C.arrows f.tgt f.src := by
    refine C.graph_rule f.tgt f.src b ?_ hg ?_
    · intro x
      change g (f.tgt.id x) = g x
      apply hi.mono.inj (hg _) (hg _)
      rw [he, he, Ob.id_apply (f.tgt.id_mem x)]
    · have eq : (C.fiber f.tgt).map
          (C.inl f.tgt f.src + (C.inr f.tgt f.src).comp b) = (f.pair f.src.id).im.sg := by
        ext t
        change (∃ x ∈ f.tgt.full, f.tgt.zip f.src x (g x) = t) ↔ t ∈ (f.pair f.src.id).im
        rw [Arr.mem_im]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨g x, hg x, ?_⟩
          rw [Arr.pair_apply (f := f) (g := f.src.id) rfl, he, Ob.id_apply hx,
            Ob.id_apply (hg x), Ob.tgt_id]
        · rintro ⟨x, hx, rfl⟩
          refine ⟨f x, f.apply_mem x, ?_⟩
          rw [Arr.pair_apply (f := f) (g := f.src.id) rfl, Ob.tgt_id, left]
      rw [eq]
      exact (f.pair f.src.id).im.adm
  let i : C.Arr := ⟨f.tgt, f.src, b, good⟩
  have li : i.comp f = f.src.id := Arr.extA _ _ rfl rfl left
  have ri : f.comp i = f.tgt.id := Arr.extA _ _ rfl rfl he
  have selected : f.inv = i := by
    change Arr.pick f.tgt f.src (fun j => f.comp j = f.tgt.id) = i
    refine pickEq ⟨⟨rfl, rfl⟩, ri⟩ ?_
    intro j hj
    exact hi.mono.cancel hj.1.tgt rfl (hj.2.trans ri.symm)
  rw [selected]
  exact ⟨⟨hf.tgt, hf.src⟩,
    ⟨Arr.mono_of_left_inv (f := i) (g := f) ri, Arr.epi_of_right_inv (f := i) (g := f) li⟩,
    ri.trans (congrArg Ob.id hf.tgt), li.trans (congrArg Ob.id hf.src)⟩

private theorem composeSquare {a b c f l : C.Arr}
    (h : a.comp f = f.comp b) (k : b.comp l = l.comp c) :
    a.comp (f.comp l) = (f.comp l).comp c := by
  rw [← Arr.comp_assoc, h, Arr.comp_assoc, k, Arr.comp_assoc]

private theorem inverseSquare {X Y : C.Ob} {f : C.Arr}
    (right : f.comp f.inv = X.id) (left : f.inv.comp f = Y.id)
    (a : X.End) (b : Y.End) (h : a.arr.comp f = f.comp b.arr) :
    b.arr.comp f.inv = f.inv.comp a.arr := by
  have t := congrArg (fun z : C.Arr => f.inv.comp (z.comp f.inv)) h
  change f.inv.comp ((a.arr.comp f).comp f.inv) =
    f.inv.comp ((f.comp b.arr).comp f.inv) at t
  rw [Arr.comp_assoc a.arr f f.inv, right, Arr.comp_id a.on.src,
    Arr.comp_assoc f b.arr f.inv, ← Arr.comp_assoc f.inv f, left,
    Arr.id_comp (f := b.arr.comp f.inv) (X := Y) b.on.tgt] at t
  exact t.symm

private theorem tensorSquare [C.Tensor] {Y Y' Z Z' : C.Ob} {l r : C.Arr}
    (hl : l.On Y' Y) (hr : r.On Z' Z)
    {a : Y.End} {b : Y'.End} {c : Z.End} {d : Z'.End}
    (h : a.arr.comp l = l.comp b.arr) (k : c.arr.comp r = r.comp d.arr) :
    (a.arr * c.arr).comp (l * r) = (l * r).comp (b.arr * d.arr) := by
  rw [← (inferInstance : C.Tensor).comp_mul_comp
    (f := a.arr) (g := l) (h := c.arr) (k := r)
    (hl.tgt.trans a.on.src.symm) (hr.tgt.trans c.on.src.symm), h, k]
  exact (inferInstance : C.Tensor).comp_mul_comp
    (b.on.tgt.trans hl.src.symm) (d.on.tgt.trans hr.src.symm)

private theorem service (C : Sheet) [C.Linear KB] (Γ : Type) [AddCommGroup Γ] :
    Conjectures.Bsd.P07P13Sig.GridReindexService C Γ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X I Λ g
    refine ⟨⟨rfl, rfl⟩, X.iso_id, ?_, ?_⟩
    · intro a
      exact (Arr.comp_id (g.σ a).on.src).trans (Arr.id_comp (g.σ a).on.tgt).symm
    · intro u
      exact (Arr.comp_id (g.B u).on.src).trans (Arr.id_comp (g.B u).on.tgt).symm
  · intro X Y Z I Λ J M K N g h k e b d c f l p q
    refine ⟨p.on.comp q.on, p.iso.comp q.iso (q.on.tgt.trans p.on.src.symm), ?_, ?_⟩
    · intro a
      exact composeSquare (p.σ a) (q.σ (fun j => a (e j)))
    · intro u
      exact composeSquare (p.B (fun w => u (c w.1, fun i => w.2 (d i)))) (q.B u)
  · intro X Y I Λ J M g h e b f p
    obtain ⟨hinv, hiso, right, left⟩ := inverseFacts p.on p.iso
    refine ⟨hinv, hiso, ?_, ?_⟩
    · intro a
      apply inverseSquare right left (g.σ (fun i => a (e.symm i))) (h.σ a)
      simpa only [Equiv.symm_apply_apply] using p.σ (fun i => a (e.symm i))
    · intro u
      let v : GridBase Γ J M → KB := fun w => u (b.symm w.1, fun i => w.2 (e.symm i))
      apply inverseSquare right left (g.B u) (h.B v)
      simpa only [v, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Prod.mk.eta] using p.B v
  · intro X I Λ g h p
    apply Grid.ext
    · intro u
      apply Ob.Hom.ext
      exact (Arr.comp_id (g.B u).on.src).symm.trans
        ((p.B u).trans (Arr.id_comp (h.B u).on.tgt))
    · intro a
      apply Ob.Hom.ext
      exact (Arr.comp_id (g.σ a).on.src).symm.trans
        ((p.σ a).trans (Arr.id_comp (h.σ a).on.tgt))

private theorem post : GridPostExistsLaw := by
  intro C D _ _ Γ _ X Y I Λ g φ
  refine ⟨{ B := φ.comp g.B
            σ := fun a => φ (g.σ a)
            σ_zero := by rw [g.σ_zero, map_one]
            σ_add := fun a b => by rw [g.σ_add, map_mul]
            σ_mul_B := ?_ }, fun _ => rfl, fun _ => rfl⟩
  intro a u
  simpa only [AlgHom.comp_apply, map_mul] using congrArg φ (g.σ_mul_B a u)

private theorem transport : GridTransportExistsLaw := by
  intro C _ Γ _ X Y I Λ J M g e b f hf hi
  obtain ⟨hinv, hiso, right, left⟩ := inverseFacts hf hi
  let F : X.Hom Y := ⟨f, hf⟩
  let G : Y.Hom X := ⟨f.inv, hinv⟩
  have fg : F.comp G = 1 := Ob.Hom.ext right
  have gf : G.comp F = 1 := Ob.Hom.ext left
  let φ : X.End →ₐ[KB] Y.End :=
    { toFun := fun x => (F.comp x).comp G
      map_one' := by rw [Ob.Hom.comp_one, fg]
      map_zero' := by rw [Ob.Hom.comp_zero, Ob.Hom.zero_comp]
      map_add' := fun x y => by rw [Ob.Hom.comp_add, Ob.Hom.add_comp]
      map_mul' := fun x y => by
        change (F.comp (x.comp y)).comp G =
          ((F.comp x).comp G).comp ((F.comp y).comp G)
        simp only [Ob.Hom.comp_assoc]
        rw [← Ob.Hom.comp_assoc G F, gf, Ob.Hom.one_comp]
      commutes' := fun r => by
        have nat : F.comp (algebraMap KB X.End r) = (algebraMap KB Y.End r).comp F :=
          Ob.Hom.ext ((C.scalar KB r).natural_on hf)
        rw [nat, Ob.Hom.comp_assoc, fg, Ob.Hom.comp_one] }
  have square (x : X.End) : x.arr.comp f.inv = f.inv.comp (φ x).arr := by
    have t : x.comp G = G.comp ((F.comp x).comp G) := by
      rw [Ob.Hom.comp_assoc F x G, ← Ob.Hom.comp_assoc G F, gf, Ob.Hom.one_comp]
    exact congrArg Ob.Hom.arr t
  let pull : (GridBase Γ J M → KB) →ₐ[KB] (GridBase Γ I Λ → KB) :=
    AlgHom.pi fun w : GridBase Γ I Λ =>
      Pi.evalAlgHom KB (fun _ : GridBase Γ J M => KB) (b w.1, fun j => w.2 (e j))
  let q : Grid X J M Γ :=
    { B := g.B.comp pull
      σ := fun a => g.σ (fun i => a (e.symm i))
      σ_zero := g.σ_zero
      σ_add := fun a d => g.σ_add (fun i => a (e.symm i)) (fun i => d (e.symm i))
      σ_mul_B := fun a u => by
        change g.σ (fun i => a (e.symm i)) *
            g.B (fun w => u (b w.1, fun j => w.2 (e j))) =
          g.B (fun w => u (b w.1, (fun j => w.2 (e j)) - a)) * g.σ (fun i => a (e.symm i))
        rw [g.σ_mul_B]
        simp only [Pi.sub_apply, Equiv.symm_apply_apply] <;> rfl }
  obtain ⟨h, hB, hσ⟩ := post C C q φ
  refine ⟨h, hinv, hiso, ?_, ?_⟩
  · intro a
    rw [hσ]
    have t : q.σ (fun j => a (e j)) = g.σ a := by
      change g.σ (fun i => a (e (e.symm i))) = g.σ a
      simp only [Equiv.apply_symm_apply]
    rw [t]
    exact square _
  · intro u
    rw [hB]
    exact square (q.B u)

end WavecGridProof

open WavecGridProof

theorem Conjectures.Bsd.WavecWordgridReindexTransport : (Conjectures.Bsd.LowerWaveCV1.WordGridReindexTransportTheory) := by
  refine ⟨service, ?_, ?_, transport, post, ?_⟩
  · intro C _ _ Γ _ X X' Y Z I I' Λ Λ' J M K N g g' h k e b d c f l p q
    refine ⟨p.on.comp q.on, p.iso.comp q.iso (q.on.tgt.trans p.on.src.symm), ?_, ?_⟩
    · intro a
      exact composeSquare (p.σ a) (q.σ (fun i => a (d i)))
    · intro u v
      exact composeSquare (p.B (fun w =>
        u ((b w.1).1, fun j => w.2 (e (.inl j))) *
        v ((b w.1).2, fun j => w.2 (e (.inr j))))) (q.B u v)
  · intro C _ _ Γ _ X Y Y' Z Z' I Λ J J' M M' K K' N N' g h h' k k' e b d c d₂ c₂ f l l₂ p q r
    have on : (l * l₂).On (Y' * Z') (Y * Z) :=
      ⟨by rw [Arr.src_mul, q.on.src, r.on.src], by rw [Arr.tgt_mul, q.on.tgt, r.on.tgt]⟩
    refine ⟨p.on.comp on, p.iso.comp (q.iso.mul r.iso) (on.tgt.trans p.on.src.symm), ?_, ?_⟩
    · intro a
      exact composeSquare (p.σ a) (tensorSquare q.on r.on
        (q.σ (fun j => a (e (.inl j)))) (r.σ (fun j => a (e (.inr j)))))
    · intro u v
      exact composeSquare (p.B (fun w => u (c w.1, fun j => w.2 (d j)))
        (fun w => v (c₂ w.1, fun j => w.2 (d₂ j)))) (tensorSquare q.on r.on (q.B u) (r.B v))
  · intro C _ _ _ Γ _ W α Λ g hg
    exact ⟨hg.rename (Equiv.refl Bool), hg.rename (Equiv.swap false true)⟩
