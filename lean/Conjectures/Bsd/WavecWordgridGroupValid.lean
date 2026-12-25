import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1

noncomputable section

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC10C13b
open Conjectures.Bsd.SeedC10C13c
open Conjectures.Bsd.SeedC10C13c.Word
open Conjectures.Bsd.P07P13Sig
open Conjectures.Bsd.LowerWaveCV1

namespace WordGridProof

variable {C : Sheet} [C.Tensor] {ι κ : Type} {X : ι → C.Ob}
  {l k m s t : List ι} {i : ι} {a b f g : C.Arr}

-- Move the marked letter to the front, retaining the order of the other letters.
private def Mark (X : ι → C.Ob) (i : ι) (l s : List ι) (a : C.Arr) : Prop :=
  ∃ p q, l = p ++ i :: q ∧ s = p ++ q ∧ a = (p.ten X).swap (X i) * (q.ten X).id

private theorem markExists (X : ι → C.Ob) (h : i ∈ l) :
    ∃ s a, Mark X i l s a := by
  obtain ⟨p, q, e⟩ := List.append_of_mem h
  exact ⟨_, _, p, q, e, rfl, rfl⟩

private theorem markOn (h : Mark X i l s a) : a.On (l.ten X) (X i * s.ten X) := by
  obtain ⟨p,q,rfl,rfl,rfl⟩ := h
  constructor <;> simp only [Arr.src_mul, Arr.tgt_mul, src_swap, tgt_swap, src_id,
    tgt_id, List.ten_append, List.ten_cons, mul_assoc]

private theorem splitUnique (p q u v : List ι) (d : (p ++ i :: q).Nodup)
    (e : p ++ i :: q = u ++ i :: v) : p = u ∧ q = v := by
  induction p generalizing u with
  | nil =>
    cases u with
    | nil => simpa using e
    | cons j u =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      exact False.elim ((List.nodup_cons.mp d).1 (by rw [e.2]; simp))
  | cons j p ih =>
    cases u with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      exact False.elim ((List.nodup_cons.mp d).1 (by rw [e.1]; simp))
    | cons z u =>
      simp only [List.cons_append, List.cons.injEq] at e
      have hh := ih u (List.nodup_cons.mp d).2 e.2
      exact ⟨congrArg₂ List.cons e.1 hh.1, hh.2⟩

private theorem markUnique (d : l.Nodup) (h : Mark X i l s a) (j : Mark X i l t b) :
    s = t ∧ a = b := by
  obtain ⟨p,q,rfl,rfl,rfl⟩ := h
  obtain ⟨u,v,e,rfl,rfl⟩ := j
  obtain ⟨rfl,rfl⟩ := splitUnique p q u v d e
  exact ⟨rfl,rfl⟩

private theorem markLeft (h : Mark X i l s a) (k : List ι) :
    Mark X i (l ++ k) (s ++ k) (a * (k.ten X).id) := by
  obtain ⟨p,q,rfl,rfl,rfl⟩ := h
  exact ⟨p,q ++ k, by simp, by simp, by rw [List.ten_append, Tensor.id_mul, mul_assoc]⟩

private theorem markRight (h : Mark X i l s a) (k : List ι) :
    Mark X i (k ++ l) (k ++ s)
      (Arr.comp ((k.ten X).swap (X i) * (s.ten X).id) ((k.ten X).id * a)) := by
  obtain ⟨p,q,rfl,rfl,rfl⟩ := h
  refine ⟨k ++ p, q, by simp, by simp, ?_⟩
  rw [List.ten_append, List.ten_append, Tensor.id_mul, swap_mul_left,
    Arr.comp_mul_id (f := (k.ten X).swap (X i) * (p.ten X).id)
      (g := (k.ten X).id * (p.ten X).swap (X i))
      (by rw [Arr.tgt_mul, Arr.src_mul, tgt_id, tgt_swap, src_swap, src_id, mul_assoc])]
  simp only [mul_assoc]

private def Tracks (X : ι → C.Ob) (i : ι) (l k : List ι) (f : C.Arr) : Prop :=
  ∃ s t a b r, Mark X i l s a ∧ Mark X i k t b ∧ Route X s t r ∧
    Arr.comp b f = Arr.comp ((X i).id * r) a

private theorem tracksComp (d : k.Nodup) (h : Tracks X i l k f)
    (j : Tracks X i k m g) : Tracks X i l m (g.comp f) := by
  obtain ⟨s,t,a,b,r,ha,hb,hr,er⟩ := h
  obtain ⟨u,v,c,e,w,hc,he,hw,ew⟩ := j
  obtain ⟨rfl,rfl⟩ := markUnique d hb hc
  refine ⟨_,_,_,_,_,ha,he,hw.comp hr,?_⟩
  rw [← Arr.comp_assoc, ew, Arr.comp_assoc, er,
    Arr.id_mul_comp (X i) (hr.on.tgt.trans hw.on.src.symm), Arr.comp_assoc]

private theorem tracksSwapLeft (X : ι → C.Ob) (k : List ι) (hi : i ∈ l) :
    Tracks X i (l ++ k) (k ++ l) ((l.ten X).swap (k.ten X)) := by
  obtain ⟨s,a,h⟩ := markExists X hi
  refine ⟨_,_,_,_,_,markLeft h k,markRight h k,Route.swap s k,?_⟩
  have hk : Arr.On (k.ten X).id (k.ten X) (k.ten X) := ⟨rfl,rfl⟩
  rw [Arr.comp_assoc, ← swap_nat_on (markOn h) hk, swap_mul_left,
    ← Arr.comp_assoc, ← Arr.comp_assoc,
    ← Arr.comp_mul_id (f := (k.ten X).swap (X i)) (g := (X i).swap (k.ten X))
      (by rw [tgt_swap, src_swap]), swap_swap, ← Tensor.id_mul,
    Arr.id_comp (f := (X i).id * (s.ten X).swap (k.ten X))
      (X := (X i * k.ten X) * s.ten X)
      (by rw [Arr.tgt_mul, tgt_id, tgt_swap, mul_assoc])]

private theorem tracksSwapRight (X : ι → C.Ob) (k : List ι) (hi : i ∈ l) :
    Tracks X i (k ++ l) (l ++ k) ((k.ten X).swap (l.ten X)) := by
  obtain ⟨s,a,h⟩ := markExists X hi
  refine ⟨_,_,_,_,_,markRight h k,markLeft h k,Route.swap k s,?_⟩
  have hk : Arr.On (k.ten X).id (k.ten X) (k.ten X) := ⟨rfl,rfl⟩
  rw [← swap_nat_on hk (markOn h), swap_mul_right, Arr.comp_assoc]

private theorem tracksLeft (route : Route X l k f) (h : Tracks X i l k f) (j : Route X s t g) :
    Tracks X i (l ++ s) (k ++ t) (f * g) := by
  obtain ⟨u,v,a,b,r,ha,hb,hr,er⟩ := h
  have hf := route.on.tgt.trans (markOn hb).src.symm
  refine ⟨_,_,_,_,_,markLeft ha s,markLeft hb t,hr.mul j,?_⟩
  rw [← Tensor.comp_mul_comp (f := b) (g := f) (h := (t.ten X).id) (k := g)
      hf j.on.tgt, Arr.id_comp j.on.tgt, er, ← mul_assoc (X i).id r g,
    ← Tensor.comp_mul_comp (f := (X i).id * r) (g := a) (h := g) (k := (s.ten X).id)
      (by rw [(markOn ha).tgt, Arr.src_mul, src_id, hr.on.src]) j.on.src.symm,
    Arr.comp_id j.on.src]

private theorem tracks (h : Route X l k f) (d : l.Nodup) (hi : i ∈ l) :
    Tracks X i l k f := by
  induction h with
  | id l =>
    obtain ⟨s,a,ha⟩ := markExists X hi
    refine ⟨_,_,_,_,_,ha,ha,Route.id s,?_⟩
    rw [Arr.comp_id (markOn ha).src, ← Tensor.id_mul, Arr.id_comp (markOn ha).tgt]
  | swap l k =>
    rcases List.mem_append.mp hi with h | h
    · exact tracksSwapLeft X k h
    · exact tracksSwapRight X l h
  | @comp l k m a b r t ihr iht =>
    have dk := t.perm.nodup_iff.mp d
    exact tracksComp dk (iht d hi) (ihr dk (t.perm.mem_iff.mp hi))
  | @mul l k u v a b r t ihr iht =>
    obtain ⟨dl,dk,_⟩ := List.nodup_append'.mp d
    rcases List.mem_append.mp hi with h | h
    · exact tracksLeft r (ihr dl h) t
    · have ds := List.nodup_append_comm.mp d
      have dt := (t.mul r).perm.nodup_iff.mp ds
      have p := tracksComp ds (tracksSwapRight X l h) (tracksLeft t (iht dk h) r)
      have q := tracksComp dt p (tracksSwapLeft X u (t.perm.mem_iff.mp h))
      rw [← Arr.comp_assoc, swap_nat_on t.on r.on, Arr.comp_assoc, swap_swap,
        Arr.comp_id (f := a * b) (X := l.ten X * k.ten X)
          (by rw [Arr.src_mul, r.on.src, t.on.src])] at q
      exact q

private theorem emptyRoute (r : Route X l k f) (e : l = []) : f = 1 := by
  induction r with
  | id l => rw [e, List.ten_nil, Tensor.id_one]
  | swap l k =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e
    rw [List.ten_nil, swap_one_left, Tensor.id_one]
  | mul r t ihr iht =>
    obtain ⟨el,ek⟩ := List.append_eq_nil_iff.mp e
    rw [ihr el, iht ek, one_mul]
  | @comp l k m a b r t ihr iht =>
    have ek : k = [] := List.length_eq_zero_iff.mp (by simpa only [e, List.length_nil] using t.perm.length_eq.symm)
    rw [ihr ek, iht e, Arr.one_comp Arr.tgt_one]

private theorem loopId (r : Route X l l f) (d : l.Nodup) : f = (l.ten X).id := by
  induction l generalizing f with
  | nil => rw [emptyRoute r rfl, List.ten_nil, Tensor.id_one]
  | cons i l ih =>
    have h : Mark X i (i :: l) l ((i :: l).ten X).id :=
      ⟨[],l,rfl,rfl,by rw [List.ten_nil, swap_one_left, ← Tensor.id_mul, List.ten_cons]⟩
    obtain ⟨s,t,a,b,w,ha,hb,hw,eq⟩ := tracks (i := i) r d (by simp)
    obtain ⟨hs,ha'⟩ := markUnique d ha h
    obtain ⟨ht,hb'⟩ := markUnique d hb h
    subst s
    subst t
    subst a
    subst b
    rw [Arr.id_comp r.on.tgt, ih hw (List.nodup_cons.mp d).2, ← Tensor.id_mul,
      ← List.ten_cons, Arr.comp_id (f := ((i :: l).ten X).id) (X := (i :: l).ten X) rfl] at eq
    exact eq

private theorem uniqueRoute (r : Route X l k f) (q : Route X l k g) (d : l.Nodup) :
    f = g := by
  apply q.iso.inv.mono.cancel (r.on.tgt.trans (q.inv.on.src).symm)
    (q.on.tgt.trans (q.inv.on.src).symm)
  rw [loopId (q.inv.comp r) d, q.iso.inv_comp, q.on.src]

private theorem canonical (X : ι → C.Ob) (p : l.Perm k) (d : l.Nodup) :
    Route X l k (weave X l k) := by
  obtain ⟨f,h⟩ := Route.exists_of_perm X p
  unfold weave
  exact Arr.pick_spec (X := l.ten X) (Y := k.ten X) (P := Route X l k)
    ⟨f,⟨h.on,h⟩,fun _ j => uniqueRoute j.2 h d⟩

private theorem mapRoute (W : C.Ob) (e : ι → κ) (h : Route (fun _ : ι => W) l k f) :
    Route (fun _ : κ => W) (l.map e) (k.map e) f := by
  induction h with
  | id l => simpa only [List.ten_map] using (Route.id (X := fun _ : κ => W) (l.map e))
  | swap l k =>
    simpa only [List.map_append,List.ten_map] using
      (Route.swap (X := fun _ : κ => W) (l.map e) (k.map e))
  | mul _ _ ih jh => rw [List.map_append,List.map_append]; exact ih.mul jh
  | comp _ _ ih jh => exact ih.comp jh

private theorem expandRoute (V W : C.Ob) (e : ι → List κ)
    (he : ∀ j, (e j).ten (fun _ => W) = V)
    (h : Route (fun _ : ι => V) l k f) :
    Route (fun _ : κ => W) (l.flatMap e) (k.flatMap e) f := by
  induction h with
  | id l => simpa only [List.ten_flatMap,he] using
      (Route.id (X := fun _ : κ => W) (l.flatMap e))
  | swap l k =>
    simpa only [List.flatMap_append,List.ten_flatMap,he] using
      (Route.swap (X := fun _ : κ => W) (l.flatMap e) (k.flatMap e))
  | mul _ _ ih jh => rw [List.flatMap_append,List.flatMap_append]; exact ih.mul jh
  | comp _ _ ih jh => exact ih.comp jh

private abbrev indices (I : Type) [Fintype I] := (Finset.univ : Finset I).toList

private theorem enumPerm {I J : Type} [Fintype I] (e : J ≃ I) (u : List J)
    (d : u.Nodup) (h : ∀ x, x ∈ u) : (indices I).Perm (u.map e) := by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (d.map e.injective)).mpr
  intro x
  exact iff_of_true (by simp) (List.mem_map.mpr ⟨e.symm x,h _,e.apply_symm_apply _⟩)

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

private theorem renameR (W : C.Ob) (e : J ≃ I) :
    Route (fun _ : I => W) (indices I) ((indices J).map e) (W.wordRename e) :=
  canonical _ (enumPerm e _ (Finset.nodup_toList _) (by simp [indices])) (Finset.nodup_toList _)

private theorem splitR (W : C.Ob) (e : J ⊕ K ≃ I) :
    Route (fun _ : I => W) (indices I)
      ((indices J).map (fun j => e (.inl j)) ++ (indices K).map (fun k => e (.inr k)))
      (W.wordSplit e) := by
  let u : List (J ⊕ K) := (indices J).map Sum.inl ++ (indices K).map Sum.inr
  have d : u.Nodup := by
    refine List.nodup_append'.mpr ⟨(Finset.nodup_toList _).map Sum.inl_injective,
      (Finset.nodup_toList _).map Sum.inr_injective, ?_⟩
    intro x hx hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,_,h⟩ := List.mem_map.mp hy
    cases h
  have p := enumPerm e u d (by intro x; cases x <;> simp [u,indices])
  simp only [u,List.map_append,List.map_map,Function.comp_def] at p
  exact canonical _ p (Finset.nodup_toList _)

private theorem groupR (W : C.Ob) (e : J × K ≃ I) :
    Route (fun _ : I => W) (indices I)
      ((indices J).flatMap fun j => (indices K).map fun k => e (j,k)) (W.wordGroup e) := by
  have p := enumPerm e (indices J ×ˢ indices K)
    ((Finset.nodup_toList _).product (Finset.nodup_toList _))
    (by rintro ⟨j,k⟩; simp [indices])
  change (indices I).Perm (((indices J).flatMap fun j =>
    (indices K).map fun k => (j,k)).map e) at p
  simp only [List.map_flatMap,List.map_map,Function.comp_def] at p
  exact canonical _ p (Finset.nodup_toList _)

private theorem groupAfterRename (W : C.Ob) (e : I × J ≃ K) :
    (W.wordGroup e).inv =
      Arr.comp (W.wordRename e).inv (W.wordGroup (Equiv.refl (I × J))).inv := by
  have r := renameR W e
  have h := groupR W (Equiv.refl (I × J))
  have q := (mapRoute W e h).comp r
  simp only [List.map_flatMap, List.map_map, Function.comp_def, Equiv.refl_apply] at q
  exact (congrArg Arr.inv (uniqueRoute (groupR W e) q (Finset.nodup_toList _))).trans
    (Arr.inv_comp_eq h.iso r.iso ((W.wordRename_on e).tgt.trans
      (W.wordGroup_on (Equiv.refl (I × J))).src.symm))

private theorem renameAfterGroup (W : C.Ob) (e : K ≃ I) (J : Type) [Fintype J] :
    (W.wordGroup (e.prodCongr (Equiv.refl J))).inv =
      Arr.comp (W.wordGroup (Equiv.refl (I × J))).inv ((W.word J).wordRename e).inv := by
  have h := groupR W (Equiv.refl (I × J))
  have r := renameR (W.word J) e
  have q := expandRoute (W.word J) W (fun i : I => (indices J).map fun j => (i,j))
    (by intro i; rw [List.ten_map]; rfl) r
  simp only [List.flatMap_map] at q
  exact (congrArg Arr.inv (uniqueRoute (groupR W (e.prodCongr (Equiv.refl J)))
    (q.comp h) (Finset.nodup_toList _))).trans
    (Arr.inv_comp_eq r.iso h.iso ((W.wordGroup_on (Equiv.refl (I × J))).tgt.trans
      ((W.word J).wordRename_on e).src.symm))

private def distribute (e : K ⊕ L ≃ I) (J : Type) : (K × J) ⊕ (L × J) ≃ I × J :=
  (Equiv.sumProdDistrib K L J).symm.trans (e.prodCongr (Equiv.refl J))

private theorem splitAfterGroup (W : C.Ob) (e : K ⊕ L ≃ I) (J : Type) [Fintype J] :
    Arr.comp (W.wordSplit (distribute e J)).inv
      ((W.wordGroup (Equiv.refl (K × J))).inv * (W.wordGroup (Equiv.refl (L × J))).inv) =
    Arr.comp (W.wordGroup (Equiv.refl (I × J))).inv ((W.word J).wordSplit e).inv := by
  have h := groupR W (Equiv.refl (I × J))
  have r := splitR (W.word J) e
  have q := expandRoute (W.word J) W (fun i : I => (indices J).map fun j => (i,j))
    (by intro i; rw [List.ten_map]; rfl) r
  simp only [List.flatMap_append, List.flatMap_map] at q
  have u := groupR W (Equiv.refl (K × J))
  have v := groupR W (Equiv.refl (L × J))
  have w := splitR W (distribute e J)
  have a := mapRoute W (fun p : K × J => (e (.inl p.1),p.2)) u
  have b := mapRoute W (fun p : L × J => (e (.inr p.1),p.2)) v
  simp only [List.map_flatMap,List.map_map,Function.comp_def,Equiv.refl_apply] at a b
  have eq := uniqueRoute ((a.mul b).comp w) (q.comp h) (Finset.nodup_toList _)
  have mid : (W.wordSplit (distribute e J)).tgt =
      (W.wordGroup (Equiv.refl (K × J)) * W.wordGroup (Equiv.refl (L × J))).src := by
    rw [(W.wordSplit_on _).tgt, Arr.src_mul, (W.wordGroup_on _).src, (W.wordGroup_on _).src]
  rw [← u.iso.inv_mul v.iso, ← Arr.inv_comp_eq (u.iso.mul v.iso) w.iso mid, eq,
    Arr.inv_comp_eq r.iso h.iso ((W.wordGroup_on (Equiv.refl (I × J))).tgt.trans
      ((W.word J).wordSplit_on e).src.symm)]

private theorem unaryGroup (W : C.Ob) (J : Type) [Fintype J] :
    (W.wordGroup (Equiv.uniqueProd J Unit)).inv = (W.word J).id := by
  have h := groupR W (Equiv.uniqueProd J Unit)
  have a : indices Unit = [()] := by
    unfold indices
    rw [Finset.univ_unique,Finset.toList_singleton]
  rw [a,List.flatMap_cons,List.flatMap_nil,List.append_nil] at h
  have b : (indices J).map (fun j => Equiv.uniqueProd J Unit ((),j)) = indices J := by
    exact List.map_id _
  rw [b] at h
  exact loopId h.inv (Finset.nodup_toList _)

variable [C.Linear KB] {Γ : Type} [AddCommGroup Γ]
  {U V W Z : C.Ob} {α Λ M N P Q R S : Type}

private theorem backOn (h : f.On V W) : f.inv.On W V :=
  ⟨(Arr.src_inv f).trans h.tgt,(Arr.tgt_inv f).trans h.src⟩

private def conjugate (h : f.On V W) (hi : f.Iso) : V.End →ₐ[KB] W.End where
  toFun x := ⟨f.comp (x.arr.comp f.inv), h.comp (x.on.comp (backOn h))⟩
  map_zero' := by
    apply Ob.Hom.ext
    change f.comp ((V.zero V).comp f.inv) = W.zero W
    rw [Arr.zero_comp, Arr.comp_zero, h.tgt, (backOn h).src]
  map_one' := by
    apply Ob.Hom.ext
    change f.comp (V.id.comp f.inv) = W.id
    rw [Arr.id_comp (backOn h).tgt, hi.comp_inv, h.tgt]
  map_add' x y := by
    apply Ob.Hom.ext
    change f.comp ((x.arr + y.arr).comp f.inv) =
      f.comp (x.arr.comp f.inv) + f.comp (y.arr.comp f.inv)
    rw [Arr.add_comp (x.par y), Arr.comp_add f
      ((x.on.comp (backOn h)).par (y.on.comp (backOn h)))]
  map_mul' x y := by
    apply Ob.Hom.ext
    change f.comp ((x.arr.comp y.arr).comp f.inv) =
      (f.comp (x.arr.comp f.inv)).comp (f.comp (y.arr.comp f.inv))
    simp only [Arr.comp_assoc]
    rw [← Arr.comp_assoc f.inv f, hi.inv_comp, h.src,
      Arr.id_comp (f := y.arr.comp f.inv) (X := V) y.on.tgt]
  commutes' c := by
    apply Ob.Hom.ext
    change f.comp ((V.sca c).comp f.inv) = W.sca c
    rw [← Arr.comp_assoc, Arr.comp_sca c h.src, ← Arr.sca_comp c h.tgt,
      Arr.comp_assoc, hi.comp_inv, h.tgt,
      Arr.comp_id (f := W.sca c) (X := W) (Ob.src_sca W c)]

private theorem conjugateArr (h : f.On V W) (hi : f.Iso) (x : V.End) :
    x.arr.comp f.inv = f.inv.comp ((conjugate h hi x).arr) := by
  change x.arr.comp f.inv = f.inv.comp (f.comp (x.arr.comp f.inv))
  rw [← Arr.comp_assoc,hi.inv_comp,h.src,Arr.id_comp (f := x.arr.comp f.inv) (X := V) x.on.tgt]

private def relabel (g : Grid V α Λ Γ) (e : M ≃ α) (c : Λ ≃ N)
    (h : f.On V W) (hi : f.Iso) : Grid W M N Γ where
  B := (conjugate h hi).comp (g.B.comp (AlgHom.pi fun w : GridBase Γ α Λ =>
    Pi.evalAlgHom KB (fun _ : GridBase Γ M N => KB) (c w.1, fun i => w.2 (e i))))
  σ a := conjugate h hi (g.σ (fun i => a (e.symm i)))
  σ_zero := by
    change conjugate h hi (g.σ 0) = 1
    rw [g.σ_zero, map_one]
  σ_add a b := by
    change conjugate h hi (g.σ ((fun i => a (e.symm i)) + (fun i => b (e.symm i)))) = _
    rw [g.σ_add,map_mul]
  σ_mul_B a u := by
    change conjugate h hi (g.σ (fun i => a (e.symm i))) *
      conjugate h hi (g.B (fun w => u (c w.1, fun i => w.2 (e i)))) =
      conjugate h hi (g.B (fun w => u (c w.1, (fun i => w.2 (e i)) - a))) *
        conjugate h hi (g.σ (fun i => a (e.symm i)))
    rw [← map_mul,g.σ_mul_B,map_mul]
    have shift (v : α → Γ) :
        (fun i => (v - (fun j => a (e.symm j))) (e i)) = (fun i => v (e i)) - a := by
      funext i
      simp only [Pi.sub_apply, Equiv.symm_apply_apply]
    simp only [shift]

private theorem relabelSpec (g : Grid V α Λ Γ) (e : M ≃ α) (c : Λ ≃ N)
    (h : f.On V W) (hi : f.Iso) :
    g.Reindex (relabel g e c h hi) e c f.inv := by
  refine ⟨backOn h,hi.inv,?_,fun u => conjugateArr h hi _⟩
  intro a
  change (g.σ a).arr.comp f.inv =
    f.inv.comp (conjugate h hi (g.σ (fun j => a (e (e.symm j))))).arr
  simp only [Equiv.apply_symm_apply]
  exact conjugateArr h hi _

private theorem chainGrid {x : Grid U α Λ Γ} {y : Grid V M N Γ} {z : Grid W P Q Γ}
    {e : M ≃ α} {c : Λ ≃ N} {d : P ≃ M} {b : N ≃ Q}
    (p : x.Reindex y e c f) (q : y.Reindex z d b g) :
    x.Reindex z (d.trans e) (c.trans b) (f.comp g) := by
  refine ⟨p.on.comp q.on,p.iso.comp q.iso (q.on.tgt.trans p.on.src.symm),?_,?_⟩
  · intro a
    rw [← Arr.comp_assoc,p.σ,Arr.comp_assoc,q.σ,Arr.comp_assoc]
    <;> rfl
  · intro u
    have h := p.B (fun w => u (b w.1,fun i => w.2 (d i)))
    exact (congrArg (fun t : C.Arr => t.comp g) h).trans
      (congrArg (fun t : C.Arr => f.comp t) (q.B u))

private theorem cancelGrid {x : Grid U α Λ Γ} {y : Grid V M N Γ} {z : Grid W P Q Γ}
    {e : M ≃ α} {c : Λ ≃ N} {d : P ≃ M} {b : N ≃ Q}
    (p : x.Reindex y e c f) (h : g.On W V) (hi : g.Iso)
    (q : x.Reindex z (d.trans e) (c.trans b) (f.comp g)) :
    y.Reindex z d b g := by
  refine ⟨h,hi,?_,?_⟩
  · intro a
    have t := p.σ (fun j => a (e.symm j))
    have u := q.σ (fun j => a (e.symm j))
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply] at t u
    refine p.iso.mono.cancel ?_ ?_ ?_
    · rw [Arr.tgt_comp, Ob.Hom.tgt_arr, p.on.src]
    · rw [Arr.tgt_comp, h.tgt, p.on.src]
    rw [← Arr.comp_assoc, ← t]
    exact u
  · intro u
    have t := p.B (fun w => u (b w.1,fun i => w.2 (d i)))
    refine p.iso.mono.cancel ?_ ?_ ?_
    · rw [Arr.tgt_comp, Ob.Hom.tgt_arr, p.on.src]
    · rw [Arr.tgt_comp, h.tgt, p.on.src]
    exact (congrArg (fun t : C.Arr => t.comp g) t.symm).trans (q.B u)

private theorem tensorMove (q : a.On Z V) (r : f.On U W)
    {x : V.End} {y : W.End} {z : Z.End} {w : U.End}
    (s : x.arr.comp a = a.comp z.arr) (t : y.arr.comp f = f.comp w.arr) :
    Arr.comp (x.arr * y.arr) (a * f) = Arr.comp (a * f) (z.arr * w.arr) := by
  rw [← Tensor.comp_mul_comp (f := x.arr) (g := a) (h := y.arr) (k := f)
        (q.tgt.trans x.on.src.symm) (r.tgt.trans y.on.src.symm), s, t,
      Tensor.comp_mul_comp (f := a) (g := z.arr) (h := f) (k := w.arr)
        (z.on.tgt.trans q.src.symm) (w.on.tgt.trans r.src.symm)]

private theorem extendProd {x : Grid U α Λ Γ} {y : Grid V M N Γ} {z : Grid W P Q Γ}
    {y' : Grid Z R S Γ} {T : C.Ob} {A B : Type} {z' : Grid T A B Γ}
    {e : M ⊕ P ≃ α} {c : Λ ≃ N × Q} {d : R ≃ M} {b : N ≃ S}
    {d' : A ≃ P} {b' : Q ≃ B}
    (p : x.IsProd y z e c f) (q : y.Reindex y' d b a) {w : C.Arr}
    (r : z.Reindex z' d' b' w) :
    x.IsProd y' z' ((d.sumCongr d').trans e) (c.trans (b.prodCongr b')) (f.comp (a * w)) := by
  have h : (a * w).On (Z * T) (V * W) :=
    ⟨by rw [Arr.src_mul,q.on.src,r.on.src],by rw [Arr.tgt_mul,q.on.tgt,r.on.tgt]⟩
  refine ⟨p.on.comp h,p.iso.comp (q.iso.mul r.iso) (h.tgt.trans p.on.src.symm),?_,?_⟩
  · intro u
    have step := p.σ u
    exact (congrArg (fun t : C.Arr => t.comp (a * w)) step).trans
      (congrArg (fun t : C.Arr => f.comp t) (tensorMove q.on r.on
        (q.σ (fun i => u (e (.inl i)))) (r.σ (fun j => u (e (.inr j))))))
  · intro u v
    have step := p.B (fun x => u (b x.1,fun j => x.2 (d j)))
      (fun x => v (b' x.1,fun j => x.2 (d' j)))
    exact (congrArg (fun t : C.Arr => t.comp (a * w)) step).trans
      (congrArg (fun t : C.Arr => f.comp t) (tensorMove q.on r.on (q.B u) (r.B v)))

private theorem cancelProd {x : Grid U α Λ Γ} {y : Grid V M N Γ}
    {z : Grid W P Q Γ} {w : Grid Z R S Γ}
    {e : M ≃ α} {c : Λ ≃ N} {d : P ⊕ R ≃ M} {b : N ≃ Q × S}
    (p : x.Reindex y e c f) (h : g.On (W * Z) V) (hi : g.Iso)
    (q : x.IsProd z w (d.trans e) (c.trans b) (f.comp g)) :
    y.IsProd z w d b g := by
  refine ⟨h,hi,?_,?_⟩
  · intro a
    have t := p.σ (fun j => a (e.symm j))
    have u := q.σ (fun j => a (e.symm j))
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply] at t u
    refine p.iso.mono.cancel ?_ ?_ ?_
    · rw [Arr.tgt_comp, Ob.Hom.tgt_arr, p.on.src]
    · rw [Arr.tgt_comp, h.tgt, p.on.src]
    rw [← Arr.comp_assoc, ← t]
    exact u
  · intro u v
    have t := p.B (fun w => u ((b w.1).1,fun i => w.2 (d (.inl i))) *
      v ((b w.1).2,fun i => w.2 (d (.inr i))))
    refine p.iso.mono.cancel ?_ ?_ ?_
    · rw [Arr.tgt_comp, Ob.Hom.tgt_arr, p.on.src]
    · rw [Arr.tgt_comp, h.tgt, p.on.src]
    exact (congrArg (fun t : C.Arr => t.comp g) t.symm).trans (q.B u v)

private theorem pairAppend (C : Sheet) [C.Linear KB] [C.Tensor] (Γ : Type) [AddCommGroup Γ] :
    ValidPairAppendService C Γ := by
  constructor
  · intro W α Λ x hx I _ _ _ e
    have p := hx.split e
    have h := extendProd p hx.unary hx.unary
    have hs : (W.wordSplit e).inv.src = W * W := by rw [p.on.src,W.word_unary]
    rw [← Tensor.id_mul, Arr.comp_id hs] at h
    exact h
  · intro W α Λ x hx I J _ _ _ _ _ _ e
    have p := hx.split e
    have r : (x.word J).Reindex (x.word J) (Equiv.refl _) (Equiv.refl _) (W.word J).id :=
      ⟨⟨rfl,rfl⟩,Arr.iso_one _,fun a => by
        rw [Ob.Hom.arr_comp_id,Ob.Hom.id_comp_arr] <;> rfl,
        fun u => by rw [Ob.Hom.arr_comp_id,Ob.Hom.id_comp_arr] <;> rfl⟩
    have h := extendProd p r hx.unary
    have hs : (W.wordSplit e).inv.src = W.word J * W := by rw [p.on.src,W.word_unary]
    rw [← Tensor.id_mul, Arr.comp_id hs] at h
    exact h

private def grouped (x : WordGrid W α Λ Γ) (J : Type) [Fintype J] [DecidableEq J]
    [Nonempty J] : WordGrid (W.word J) (J × α) (J → Λ) Γ where
  letter := x.word J
  word := @fun I _ _ _ => relabel (x.word (I × J)) (groupCoord (Equiv.refl (I × J)) α)
    (groupLabel (Equiv.refl (I × J)) Λ) (W.wordGroup_on (Equiv.refl (I × J)))
      (groupR W (Equiv.refl (I × J))).iso

private theorem groupedSpec (x : WordGrid W α Λ Γ) (J I : Type)
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype I] [DecidableEq I] [Nonempty I] :
    (x.word (I × J)).Reindex ((grouped x J).word I) (groupCoord (Equiv.refl (I × J)) α)
      (groupLabel (Equiv.refl (I × J)) Λ) (W.wordGroup (Equiv.refl (I × J))).inv :=
  relabelSpec (x.word (I × J)) (groupCoord (Equiv.refl (I × J)) α)
    (groupLabel (Equiv.refl (I × J)) Λ) (W.wordGroup_on (Equiv.refl (I × J)))
    (groupR W (Equiv.refl (I × J))).iso

private theorem groupedEquiv {x : WordGrid W α Λ Γ} (hx : x.Valid)
    {J I K : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype K] [DecidableEq K] [Nonempty K]
    (e : I × J ≃ K) :
    (x.word K).Reindex ((grouped x J).word I)
      (groupCoord e α) (groupLabel e Λ) (W.wordGroup e).inv := by
  rw [groupAfterRename]
  have h := chainGrid (hx.rename e) (groupedSpec x J I)
  rw [show (groupCoord (Equiv.refl (I × J)) α).trans (renameCoord e α) = groupCoord e α
        from Equiv.ext fun _ => rfl,
      show (renameLabel e Λ).trans (groupLabel (Equiv.refl (I × J)) Λ) = groupLabel e Λ
        from Equiv.ext fun _ => rfl] at h
  exact h

private theorem groupedUnary {x : WordGrid W α Λ Γ} (hx : x.Valid)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    ((grouped x J).word Unit).Reindex (grouped x J).letter
      (unaryCoord (J × α)) (unaryLabel (J → Λ)) (W.word J).id := by
  have p := groupedEquiv hx (Equiv.uniqueProd J Unit)
  rw [unaryGroup] at p
  have h : Arr.On (W.word J).id (W.word J) ((W.word J).word Unit) :=
    ⟨rfl,(W.word J).word_unary.symm⟩
  refine cancelGrid p h (Arr.iso_one _) ?_
  rw [Arr.comp_id (f := (W.word J).id) (X := W.word J) rfl]
  change (x.word J).Reindex (x.word J) _ _ _
  refine ⟨⟨rfl,rfl⟩,Arr.iso_one _,?_,?_⟩
  · intro a
    rw [Ob.Hom.arr_comp_id,Ob.Hom.id_comp_arr] <;> rfl
  · intro u
    rw [Ob.Hom.arr_comp_id,Ob.Hom.id_comp_arr] <;> rfl

private theorem groupedRename {x : WordGrid W α Λ Γ} (hx : x.Valid)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype K] [DecidableEq K] [Nonempty K] (e : K ≃ I) :
    ((grouped x J).word I).Reindex ((grouped x J).word K)
      (renameCoord e (J × α)) (renameLabel e (J → Λ)) ((W.word J).wordRename e).inv := by
  refine cancelGrid (groupedSpec x J I) (backOn ((W.word J).wordRename_on e))
    (renameR (W.word J) e).iso.inv ?_
  have q := groupedEquiv hx (e.prodCongr (Equiv.refl J))
  rw [renameAfterGroup] at q
  rw [show (renameCoord e (J × α)).trans (groupCoord (Equiv.refl (I × J)) α) =
        groupCoord (e.prodCongr (Equiv.refl J)) α from Equiv.ext fun _ => rfl,
      show (groupLabel (Equiv.refl (I × J)) Λ).trans (renameLabel e (J → Λ)) =
        groupLabel (e.prodCongr (Equiv.refl J)) Λ from Equiv.ext fun _ => rfl]
  exact q

private theorem groupedSplit {x : WordGrid W α Λ Γ} (hx : x.Valid)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    {I K L : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype K] [DecidableEq K] [Nonempty K] [Fintype L] [DecidableEq L] [Nonempty L]
    (e : K ⊕ L ≃ I) :
    ((grouped x J).word I).IsProd ((grouped x J).word K) ((grouped x J).word L)
      (splitCoord e (J × α)) (splitLabel e (J → Λ)) ((W.word J).wordSplit e).inv := by
  refine cancelProd (groupedSpec x J I) (backOn ((W.word J).wordSplit_on e))
    (splitR (W.word J) e).iso.inv ?_
  have p := extendProd (hx.split (distribute e J)) (groupedSpec x J K) (groupedSpec x J L)
  have hc : ((groupCoord (Equiv.refl (K × J)) α).sumCongr
      (groupCoord (Equiv.refl (L × J)) α)).trans (splitCoord (distribute e J) α) =
      (splitCoord e (J × α)).trans (groupCoord (Equiv.refl (I × J)) α) := by
    apply Equiv.ext
    intro t
    cases t <;> rfl
  have hl : (splitLabel (distribute e J) Λ).trans
      ((groupLabel (Equiv.refl (K × J)) Λ).prodCongr (groupLabel (Equiv.refl (L × J)) Λ)) =
      (groupLabel (Equiv.refl (I × J)) Λ).trans (splitLabel e (J → Λ)) :=
    Equiv.ext fun _ => rfl
  rw [hc,hl,splitAfterGroup] at p
  exact p

private theorem groupedValid (x : WordGrid W α Λ Γ) (J : Type)
    [Fintype J] [DecidableEq J] [Nonempty J] (hx : x.Valid) : (grouped x J).Valid where
  unary := groupedUnary hx J
  rename := by
    intro I K _ _ _ _ _ _ e
    exact groupedRename hx J e
  split := by
    intro I K L _ _ _ _ _ _ _ _ _ e
    exact groupedSplit hx J e

private def lawful (C : Sheet) [C.Linear KB] [C.Tensor] (Γ : Type) [AddCommGroup Γ] :
    WordGridGroupLawful C Γ where
  group := @fun _ _ _ x J _ _ _ => grouped x J
  group_letter := by intros; rfl
  reindex_group := @fun _ _ _ x J I _ _ _ _ _ _ => groupedSpec x J I
  reindex_group_equiv := by
    intro W α Λ x hx J I K _ _ _ _ _ _ _ _ _ e
    exact groupedEquiv hx e
  valid_group := @fun _ _ _ x J _ _ _ => groupedValid x J

end WordGridProof

theorem Conjectures.Bsd.WavecWordgridGroupValid : (Conjectures.Bsd.LowerWaveCV1.WordGridGroupValidTheory) := by
  refine ⟨fun C _ _ Γ _ => ⟨WordGridProof.lawful C Γ⟩, fun C _ _ Γ _ => WordGridProof.pairAppend C Γ, ?_⟩
  intro C _ _ Γ _
  let s := WordGridProof.lawful C Γ
  exact ⟨⟨@s.group, @s.group_letter, @s.valid_group⟩⟩
