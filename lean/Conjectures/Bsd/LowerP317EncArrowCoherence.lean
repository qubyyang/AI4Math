import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureLowerWaveDV1

open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.Book2Keep (Book2)
open Conjectures.Bsd.MegaC14C15.Sheet
open Conjectures.Bsd.LowerWaveDV1

namespace LowerP317Proof

private theorem invSpec {C : Sheet} {a : C.Arr} (ha : a.Iso) :
    (Enc.arrInv a).On a.tgt a.src ∧
    Arr.comp (Enc.arrInv a) a = a.src.id ∧ Arr.comp a (Enc.arrInv a) = a.tgt.id := by
  let _ : Nonempty C.Arr := ⟨a⟩
  refine Classical.epsilon_spec (p := fun i : C.Arr =>
    i.On a.tgt a.src ∧ i.comp a = a.src.id ∧ a.comp i = a.tgt.id) ?_
  have ex (x : C.El) := ha.2.surj (a.tgt.id_mem x)
  choose g hg he using ex
  let b : C.El →+ C.El := {
    toFun := g
    map_zero' := by
      apply ha.1.inj (hg _) (Cut.zero_mem _)
      rw [he, map_zero, map_zero]
    map_add' := by
      intro x y
      apply ha.1.inj (hg _) (Cut.add_mem _ (hg _) (hg _))
      rw [he, map_add, map_add, he, he]
  }
  have left (x : C.El) : g (a x) = a.src.id x := by
    apply ha.1.inj (hg _) (a.src.id_mem x)
    rw [he, Ob.id_apply (a.apply_mem x), Arr.apply_id (f := a) rfl]
  have good : b ∈ C.arrows a.tgt a.src := by
    refine C.graph_rule a.tgt a.src b ?_ hg ?_
    · intro x
      change g (a.tgt.id x) = g x
      apply ha.1.inj (hg _) (hg _)
      rw [he, he, Ob.id_apply (a.tgt.id_mem x)]
    · have eq : (C.fiber a.tgt).map
          (C.inl a.tgt a.src + (C.inr a.tgt a.src).comp b) = (a.pair a.src.id).im.sg := by
        ext t
        change (∃ x ∈ a.tgt.full, a.tgt.zip a.src x (g x) = t) ↔ t ∈ (a.pair a.src.id).im
        rw [Arr.mem_im]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨g x, hg x, ?_⟩
          rw [Arr.pair_apply (f := a) (g := a.src.id) rfl, he, Ob.id_apply hx,
            Ob.id_apply (hg x), Ob.tgt_id]
        · rintro ⟨x, hx, rfl⟩
          refine ⟨a x, a.apply_mem x, ?_⟩
          rw [Arr.pair_apply (f := a) (g := a.src.id) rfl, Ob.tgt_id, left]
      rw [eq]
      exact (a.pair a.src.id).im.adm
  let i : C.Arr := ⟨a.tgt, a.src, b, good⟩
  exact ⟨i, ⟨rfl, rfl⟩, Arr.extA _ _ rfl rfl left, Arr.extA _ _ rfl rfl he⟩

private theorem castZip {n m k : ℕ} (h : n + m = k) (x : Wire n) (y : Wire m) :
    Equiv.cast (congrArg Wire h) (Wire.zip rfl (x, y)) = Wire.zip h (x, y) := by
  cases h
  rfl

variable {W : Coh} [W.Metric]

private theorem permSame (B : Book2 W) {n : ℕ} (g : Equiv.Perm (Wire n)) :
    Enc.perm B g = B.perm g := by
  simp only [Enc.perm, Equiv.cast_refl, Equiv.trans_refl]

private theorem permOn (B : Book2 W) {n m : ℕ} (g : Wire n ≃ Wire m) :
    (Enc.perm B g).On (B.bit ^ n) (B.bit ^ m) := by
  obtain rfl := wire_eq g
  rw [permSame]
  exact B.perm_on g

private theorem permTrans (B : Book2 W) {n m k : ℕ}
    (g : Wire n ≃ Wire m) (f : Wire m ≃ Wire k) :
    Enc.perm B (g.trans f) = Arr.comp (Enc.perm B f) (Enc.perm B g) := by
  obtain rfl := wire_eq g
  obtain rfl := wire_eq f
  rw [permSame, permSame, permSame, B.perm_trans]

private theorem permPar (B : Book2 W) {n m n' m' : ℕ}
    (a : Wire (n + m) ≃ Wire (n' + m')) (g : Wire n ≃ Wire n') (f : Wire m ≃ Wire m')
    (h : ∀ x y, a (Wire.zip rfl (x, y)) = Wire.zip rfl (g x, f y)) :
    Enc.perm B a = Enc.perm B g * Enc.perm B f := by
  obtain rfl := wire_eq g
  obtain rfl := wire_eq f
  have eq : a = Wire.par rfl g f := by
    apply Equiv.ext
    intro w
    obtain ⟨⟨x, y⟩, rfl⟩ := (Wire.zip (n := n) (m := m) rfl).surjective w
    rw [h, Wire.par, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [permSame, permSame, permSame, eq, B.perm_par]

private theorem permSwap (B : Book2 W) {n m : ℕ} (g : Wire (n + m) ≃ Wire (m + n))
    (h : ∀ x y, g (Wire.zip rfl (x, y)) = Wire.zip rfl (y, x)) :
    Enc.perm B g = (B.bit ^ n).swap (B.bit ^ m) := by
  have eq : g.trans (Equiv.cast (congrArg Wire (Nat.add_comm m n))) =
      Wire.swap (n := n) (m := m) rfl (Nat.add_comm m n) := by
    apply Equiv.ext
    intro w
    obtain ⟨⟨x, y⟩, rfl⟩ := (Wire.zip (n := n) (m := m) rfl).surjective w
    rw [Equiv.trans_apply, h, castZip, Wire.swap, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  exact (congrArg (fun p : Equiv.Perm (Wire (n + m)) => B.perm p) eq).trans
    (B.perm_swap (n := n) (m := m) rfl (Nat.add_comm m n))

variable {B : Book2 W} {α β γ : Type}

private noncomputable def forward (e : Enc B α) (f : Enc B β) (g : α ≃ β) : W.C.Arr :=
  Arr.comp (Enc.arrInv f.link) (Arr.comp (Enc.perm B (e.code f g)) e.link)

private theorem forwardOn (e : Enc B α) (f : Enc B β) (g : α ≃ β) :
    (forward e f g).On e.box f.box :=
  ⟨e.on.src, (invSpec f.iso).1.tgt.trans f.on.src⟩

private theorem forwardLink (e : Enc B α) (f : Enc B β) (g : α ≃ β) :
    f.link.comp (forward e f g) = (Enc.perm B (e.code f g)).comp e.link := by
  unfold forward
  rw [← Arr.comp_assoc, (invSpec f.iso).2.2]
  exact Arr.id_comp ((permOn B (e.code f g)).tgt.trans f.on.tgt.symm :
    ((Enc.perm B (e.code f g)).comp e.link).tgt = f.link.tgt)

private theorem forwardEq (e : Enc B α) (f : Enc B β) (g : α ≃ β) (a : W.C.Arr)
    (ht : a.tgt = f.box)
    (he : (Enc.perm B (e.code f g)).comp e.link = f.link.comp a) :
    forward e f g = a :=
  f.iso.1.cancel ((forwardOn e f g).tgt.trans f.on.src.symm) (ht.trans f.on.src.symm)
    ((forwardLink e f g).trans he)

private theorem forwardTrans (e : Enc B α) (f : Enc B β) (d : Enc B γ)
    (g : α ≃ β) (k : β ≃ γ) :
    forward e d (g.trans k) = (forward f d k).comp (forward e f g) := by
  have code : e.code d (g.trans k) = (e.code f g).trans (f.code d k) := by
    apply Equiv.ext
    intro x
    simp only [Enc.code, Equiv.trans_apply, Equiv.symm_apply_apply]
  refine forwardEq e d (g.trans k) ((forward f d k).comp (forward e f g))
    (forwardOn f d k).tgt ?_
  rw [code, permTrans, Arr.comp_assoc, ← Arr.comp_assoc d.link, forwardLink,
    Arr.comp_assoc (Enc.perm B (f.code d k)) f.link, forwardLink]

variable [BackAPI]

private theorem arrowOn (e : Enc B α) (f : Enc B β) (g : α ≃ β) :
    (e.arrow f g).On (obBack f.box) (obBack e.box) := by
  have h := forwardOn e f g
  have p := (BackAPI.laws W.C).arr_on (forward e f g)
  rw [h.tgt, h.src] at p
  exact p

private theorem arrowRefl (e : Enc B α) :
    e.arrow e (Equiv.refl α) = (obBack e.box).id := by
  have eq : forward e e (Equiv.refl α) = e.box.id := by
    apply forwardEq e e _ _ rfl
    have code : e.code e (Equiv.refl α) = Equiv.refl (Wire e.n) := by
      simp only [Enc.code, Equiv.refl_trans, Equiv.symm_trans_self]
    rw [code, permSame, B.perm_refl, Arr.id_comp e.on.tgt, Arr.comp_id e.on.src]
  exact (congrArg (fun a : W.C.Arr => arrBack a) eq).trans ((BackAPI.laws W.C).arr_id _)

private theorem arrowTrans (e : Enc B α) (f : Enc B β) (d : Enc B γ)
    (g : α ≃ β) (k : β ≃ γ) :
    e.arrow d (g.trans k) = (e.arrow f g).comp (f.arrow d k) := by
  change arrBack (forward e d (g.trans k)) = _
  rw [forwardTrans e f d g k]
  exact (BackAPI.laws W.C).arr_comp
    ((forwardOn e f g).tgt.trans (forwardOn f d k).src.symm)

private theorem arrowLeft (e : Enc B α) (f : Enc B β) (g : α ≃ β) :
    (f.arrow e g.symm).comp (e.arrow f g) = (e.arrow f g).src.id := by
  rw [← arrowTrans, Equiv.symm_trans_self, arrowRefl, (arrowOn e f g).src]

private theorem arrowIso (e : Enc B α) (f : Enc B β) (g : α ≃ β) :
    (e.arrow f g).Iso := by
  refine ⟨Arr.mono_of_left_inv (arrowLeft e f g), Arr.epi_of_right_inv (g := f.arrow e g.symm) ?_⟩
  rw [← arrowTrans, Equiv.self_trans_symm, arrowRefl, (arrowOn e f g).tgt]

private theorem arrowSymm (e : Enc B α) (f : Enc B β) (g : α ≃ β) :
    f.arrow e g.symm = Enc.arrInv (e.arrow f g) := by
  have i := arrowIso e f g
  have s := invSpec i
  exact i.2.cancel ((arrowOn e f g).tgt.trans (arrowOn f e g.symm).src.symm)
    s.1.src.symm ((arrowLeft e f g).trans s.2.1.symm)

private theorem arrowProd {α' β' : Type} (e : Enc B α) (f : Enc B β)
    (e' : Enc B α') (f' : Enc B β') (hp : (e.link * f.link).Iso)
    (hp' : (e'.link * f'.link).Iso) (g : α ≃ α') (k : β ≃ β') :
    (e.prod f hp).arrow (e'.prod f' hp') (g.prodCongr k) = e.arrow e' g * f.arrow f' k := by
  have p := permPar B (n := e.n) (m := f.n) (n' := e'.n) (m' := f'.n)
    ((e.prod f hp).code (e'.prod f' hp') (g.prodCongr k))
    (e.code e' g) (f.code f' k) (by
      intro x y
      simp only [Enc.code, Enc.prod, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.symm_apply_apply] <;> rfl)
  have eq : forward (e.prod f hp) (e'.prod f' hp') (g.prodCongr k) =
      forward e e' g * forward f f' k := by
    apply forwardEq
    · rw [Tensor.tgt_mul, (forwardOn e e' g).tgt, (forwardOn f f' k).tgt]
      rfl
    · refine (congrArg (fun a : W.C.Arr => a.comp (e.link * f.link)) p).trans ?_
      have lhs := Tensor.comp_mul_comp
        (e.on.tgt.trans (permOn B (e.code e' g)).src.symm)
        (f.on.tgt.trans (permOn B (f.code f' k)).src.symm)
      have rhs := Tensor.comp_mul_comp
        ((forwardOn e e' g).tgt.trans e'.on.src.symm)
        ((forwardOn f f' k).tgt.trans f'.on.src.symm)
      rw [forwardLink, forwardLink] at rhs
      exact lhs.symm.trans rhs
  exact (congrArg (fun a : W.C.Arr => arrBack a) eq).trans
    ((BackAPI.laws W.C).arr_mul (forward e e' g) (forward f f' k))

private theorem arrowSwap (e : Enc B α) (f : Enc B β)
    (hp : (e.link * f.link).Iso) (hq : (f.link * e.link).Iso) :
    (e.prod f hp).arrow (f.prod e hq) (Equiv.prodComm α β) =
      (obBack f.box).swap (obBack e.box) := by
  have p := permSwap B (n := e.n) (m := f.n)
    ((e.prod f hp).code (f.prod e hq) (Equiv.prodComm α β)) (by
      intro x y
      simp only [Enc.code, Enc.prod, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.symm_apply_apply]
      change Wire.zip (n := f.n) (m := e.n) rfl
        (f.label (f.label.symm y), e.label (e.label.symm x)) = _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have eq : forward (e.prod f hp) (f.prod e hq) (Equiv.prodComm α β) = e.box.swap f.box := by
    apply forwardEq
    · exact (Tensor.braid_on e.box f.box).tgt
    · have nat := Tensor.braid_nat e.link f.link
      rw [e.on.tgt, f.on.tgt, e.on.src, f.on.src] at nat
      exact (congrArg (fun a : W.C.Arr => a.comp (e.link * f.link)) p).trans nat
  exact (congrArg (fun a : W.C.Arr => arrBack a) eq).trans
    ((BackAPI.laws W.C).arr_swap e.box f.box)

private theorem permId (B : Book2 W) {n : ℕ} {g : Equiv.Perm (Wire n)}
    (h : g = Equiv.refl (Wire n)) : Enc.perm B g = (B.bit ^ n).id := by
  rw [h, permSame, B.perm_refl]

private theorem arrowRelabel (e : Enc B α) (g : α ≃ β) :
    e.arrow (e.relabel g) g = (obBack e.box).id := by
  have code : e.code (e.relabel g) g = Equiv.refl (Wire e.n) := by
    apply Equiv.ext
    intro x
    change e.label (g.symm (g (e.label.symm x))) = x
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have eq : forward e (e.relabel g) g = e.box.id := by
    apply forwardEq e (e.relabel g) _ _ rfl
    refine (congrArg (fun a : W.C.Arr => a.comp e.link) (permId B (n := e.n) code)).trans ?_
    exact (Arr.id_comp e.on.tgt).trans (Arr.comp_id e.on.src).symm
  exact (congrArg (fun a : W.C.Arr => arrBack a) eq).trans ((BackAPI.laws W.C).arr_id _)

private theorem arrowMove (e : Enc B α) {A : W.C.Ob} (j : W.C.Arr)
    (hj : j.On A e.box) (hi : (e.link.comp j).Iso) :
    (e.move j hj hi).arrow e (Equiv.refl α) = arrBack j := by
  have code : (e.move j hj hi).code e (Equiv.refl α) = Equiv.refl (Wire e.n) := by
    apply Equiv.ext
    exact e.label.apply_symm_apply
  have eq : forward (e.move j hj hi) e (Equiv.refl α) = j := by
    apply forwardEq _ _ _ _ hj.tgt
    refine (congrArg (fun a : W.C.Arr => a.comp (e.link.comp j))
      (permId B (n := e.n) code)).trans ?_
    exact Arr.id_comp (f := e.link.comp j) e.on.tgt
  exact congrArg (fun a : W.C.Arr => arrBack a) eq

end LowerP317Proof

open LowerP317Proof

theorem Conjectures.Bsd.LowerP317EncArrowCoherence : (Conjectures.Bsd.LowerWaveDV1.EncArrowCoherence) := by
  constructor
  · intro W inst B n m g
    exact permOn B g
  · intro W inst B n m g
    exact B.perm_iso _
  · intro W inst B n m k g f
    exact permTrans B g f
  · intro W inst B n m n' m' a g f h
    exact permPar B a g f h
  · intro W inst B n m g h
    exact permSwap B g h
  · intro W inst api B α β e f g
    exact arrowOn e f g
  · intro W inst api B α β e f g
    exact arrowIso e f g
  · intro W inst api B α e
    exact arrowRefl e
  · intro W inst api B α β γ e f d g k
    exact arrowTrans e f d g k
  · intro W inst api B α β e f g
    exact arrowSymm e f g
  · intro W inst api B α β α' β' e f e' f' hp hp' g k
    exact arrowProd e f e' f' hp hp' g k
  · intro W inst api B α β e f hp hq
    exact arrowSwap e f hp hq
  · intro W inst api B α β e g
    exact arrowRelabel e g
  · intro W inst api B α e A j hj hi
    exact arrowMove e j hj hi
