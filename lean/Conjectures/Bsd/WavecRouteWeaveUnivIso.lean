import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.LowerWaveCV1
open Finset

namespace WavecRouteProof

variable {C : Sheet} [C.Tensor] {ι : Type}

private theorem tensorComp (f g h k : C.Arr) (p : h.tgt = f.src) (q : k.tgt = g.src) :
    Arr.comp (f * g) (h * k) = Arr.comp f h * Arr.comp g k :=
  ((inferInstance : C.Tensor).comp_mul_comp p q).symm

private theorem fuse (f g : C.Arr) :
    Arr.comp (f * g.tgt.id) (f.src.id * g) = f * g := by
  rw [tensorComp _ _ _ _ (Ob.tgt_id f.src) (Ob.src_id g.tgt).symm,
    Arr.comp_id (f := f) (X := f.src) rfl, Arr.id_comp (f := g) (X := g.tgt) rfl]

private theorem fuse' (f g : C.Arr) :
    Arr.comp (f.tgt.id * g) (f * g.src.id) = f * g := by
  rw [tensorComp _ _ _ _ (Ob.src_id f.tgt).symm (Ob.tgt_id g.src),
    Arr.id_comp (f := f) (X := f.tgt) rfl, Arr.comp_id (f := g) (X := g.src) rfl]

private theorem inside (a d : C.Ob) (u v : C.Arr) (h : v.tgt = u.src) :
    a.id * Arr.comp u v * d.id = Arr.comp (a.id * u * d.id) (a.id * v * d.id) := by
  rw [Arr.id_mul_comp a h, Arr.comp_mul_id (f := a.id * u) (g := a.id * v)
    (by rw [Arr.tgt_mul, Arr.src_mul, Ob.tgt_id, Ob.src_id, h])]

private theorem threeRows (a b c d e f : C.Ob) :
    Arr.comp (interchange (a * c) (b * d) e f) (interchange a b c d * (e * f).id) =
      Arr.comp (interchange a b (c * e) (d * f)) ((a * b).id * interchange c d e f) := by
  have left : interchange (a * c) (b * d) e f =
      Arr.comp (interchange (a * c) b e (d * f)) (interchange ((a * c) * b) d e f) := by
    unfold interchange
    rw [swap_mul_left, inside _ _ (b.swap e * d.id) (b.id * d.swap e)
      (by rw [Arr.tgt_mul, Arr.src_mul, Ob.tgt_id, Ob.src_id, tgt_swap, src_swap, mul_assoc])]
    simp only [(inferInstance : C.Tensor).id_mul, mul_assoc]
  have right : interchange a b (c * e) (d * f) =
      Arr.comp (interchange (a * c) b e (d * f)) (interchange a b c (e * (d * f))) := by
    unfold interchange
    rw [swap_mul_right, inside _ _ (c.id * b.swap e) (b.swap c * e.id)
      (by rw [Arr.tgt_mul, Arr.src_mul, Ob.tgt_id, Ob.src_id, tgt_swap, src_swap, mul_assoc])]
    simp only [(inferInstance : C.Tensor).id_mul, mul_assoc]
  rw [left, right, Arr.comp_assoc, Arr.comp_assoc]
  apply congrArg (Arr.comp (interchange (a * c) b e (d * f)))
  have h := (fuse' (a.id * b.swap c) (d.swap e * f.id)).trans
    (fuse (a.id * b.swap c) (d.swap e * f.id)).symm
  simpa only [interchange, Arr.src_mul, Arr.tgt_mul, Ob.src_id, Ob.tgt_id,
    src_swap, tgt_swap, (inferInstance : C.Tensor).id_mul, mul_assoc] using h

private theorem swapRows (a b c d : C.Ob) :
    Arr.comp (interchange c d a b) ((a * b).swap (c * d)) =
      Arr.comp (a.swap c * b.swap d) (interchange a b c d) := by
  have mid := fuse (a.swap c) (b.swap d)
  rw [src_swap, tgt_swap] at mid
  have block : (a * b).swap (c * d) =
      Arr.comp (interchange c a d b) (Arr.comp (a.swap c * b.swap d) (interchange a b c d)) := by
    rw [swap_mul_left, swap_mul_right a, swap_mul_right b,
      Arr.comp_mul_id (f := c.id * a.swap d) (g := a.swap c * d.id)
        (by rw [Arr.tgt_mul, Arr.src_mul, tgt_swap, src_swap, Ob.tgt_id, Ob.src_id, mul_assoc]),
      Arr.id_mul_comp a (f := c.id * b.swap d) (g := b.swap c * d.id)
        (by rw [Arr.tgt_mul, Arr.src_mul, tgt_swap, src_swap, Ob.tgt_id, Ob.src_id, mul_assoc]),
      ← mid]
    simp only [interchange, (inferInstance : C.Tensor).id_mul, mul_assoc, Arr.comp_assoc]
  rw [block, ← Arr.comp_assoc, interchange_interchange]
  exact Arr.id_comp (by rw [Arr.tgt_comp, Arr.tgt_mul, tgt_swap, tgt_swap])

private theorem natural (f g h k : C.Arr) :
    Arr.comp (interchange f.tgt g.tgt h.tgt k.tgt) ((f * g) * (h * k)) =
      Arr.comp ((f * h) * (g * k)) (interchange f.src g.src h.src k.src) := by
  have regroup (p q r s : C.Arr) : (p * q) * (r * s) = p * (q * r) * s := by
    simp only [mul_assoc]
  unfold interchange
  rw [regroup f g h k, regroup f h g k,
    tensorComp (f.tgt.id * g.tgt.swap h.tgt) k.tgt.id (f * (g * h)) k
      (by rw [Arr.tgt_mul, Arr.tgt_mul, Arr.src_mul, Ob.src_id, src_swap]) rfl,
    tensorComp f.tgt.id (g.tgt.swap h.tgt) f (g * h) rfl (by rw [Arr.tgt_mul, src_swap]),
    tensorComp (f * (h * g)) k (f.src.id * g.src.swap h.src) k.src.id
      (by rw [Arr.tgt_mul, Arr.src_mul, Arr.src_mul, Ob.tgt_id, tgt_swap]) rfl,
    tensorComp f (h * g) f.src.id (g.src.swap h.src) rfl (by rw [tgt_swap, Arr.src_mul]),
    Arr.id_comp (f := f) (X := f.tgt) rfl, Arr.id_comp (f := k) (X := k.tgt) rfl,
    Arr.comp_id (f := f) (X := f.src) rfl, Arr.comp_id (f := k) (X := k.src) rfl,
    swap_nat]

private theorem spread (u v w : C.Arr) (h : v.tgt = u.src) :
    Arr.comp u v * w = Arr.comp (u * w.tgt.id) (v * w) := by
  rw [tensorComp u w.tgt.id v w h rfl, Arr.id_comp (f := w) (X := w.tgt) rfl]

private theorem appendUnzip (l k : List ι) (X Y : ι → C.Ob) :
    unzipWord (l ++ k) X Y =
      Arr.comp (interchange (l.ten X) (l.ten Y) (k.ten X) (k.ten Y))
        (unzipWord l X Y * unzipWord k X Y) := by
  induction l with
  | nil =>
    rw [List.nil_append, List.ten_nil, List.ten_nil, unzipWord_nil, one_mul,
      interchange_one_left, one_mul]
    exact (Arr.id_comp (tgt_unzipWord k X Y)).symm
  | cons i l ih =>
    simp only [List.cons_append, unzipWord_cons, ih, List.ten_cons, List.ten_append]
    rw [Arr.id_mul_comp (X i * Y i)
        (f := interchange (l.ten X) (l.ten Y) (k.ten X) (k.ten Y))
        (g := unzipWord l X Y * unzipWord k X Y)
        (by rw [Arr.tgt_mul, tgt_unzipWord, tgt_unzipWord, src_interchange]),
      spread (interchange (X i) (Y i) (l.ten X) (l.ten Y))
        ((X i * Y i).id * unzipWord l X Y) (unzipWord k X Y)
        (by rw [Arr.tgt_mul, Ob.tgt_id, tgt_unzipWord, src_interchange]),
      tgt_unzipWord, ← Arr.comp_assoc, ← Arr.comp_assoc, threeRows, mul_assoc (X i * Y i).id]

private theorem unzipRoute {X Y : ι → C.Ob} {l k : List ι} {f : C.Arr}
    (r : Route (fun i => X i * Y i) l k f) :
    ∃ a b, Route X l k a ∧ Route Y l k b ∧
      Arr.comp (unzipWord k X Y) f = Arr.comp (a * b) (unzipWord l X Y) := by
  induction r with
  | id l =>
    refine ⟨_, _, Route.id l, Route.id l, ?_⟩
    rw [← (inferInstance : C.Tensor).id_mul, Arr.comp_id (src_unzipWord l X Y),
      Arr.id_comp (tgt_unzipWord l X Y)]
  | swap l k =>
    refine ⟨_, _, Route.swap l k, Route.swap l k, ?_⟩
    rw [appendUnzip, appendUnzip, Arr.comp_assoc,
      ← swap_nat_on (unzipWord_on l X Y) (unzipWord_on k X Y),
      ← Arr.comp_assoc, swapRows, Arr.comp_assoc]
  | @mul l k m n f g r s ih jh =>
    obtain ⟨a, b, ra, rb, ha⟩ := ih
    obtain ⟨c, d, rc, rd, hc⟩ := jh
    refine ⟨_, _, ra.mul rc, rb.mul rd, ?_⟩
    have hn := natural a b c d
    rw [ra.on.src, rb.on.src, rc.on.src, rd.on.src,
      ra.on.tgt, rb.on.tgt, rc.on.tgt, rd.on.tgt] at hn
    rw [appendUnzip, appendUnzip, Arr.comp_assoc,
      tensorComp (unzipWord m X Y) (unzipWord n X Y) f g
        (r.on.tgt.trans (src_unzipWord m X Y).symm)
        (s.on.tgt.trans (src_unzipWord n X Y).symm),
      ha, hc, ← tensorComp (a * b) (c * d) (unzipWord l X Y) (unzipWord k X Y)
        (by rw [tgt_unzipWord, Arr.src_mul, ra.on.src, rb.on.src])
        (by rw [tgt_unzipWord, Arr.src_mul, rc.on.src, rd.on.src]),
      ← Arr.comp_assoc, hn, Arr.comp_assoc]
  | comp r s ih jh =>
    obtain ⟨a, b, ra, rb, ha⟩ := ih
    obtain ⟨c, d, rc, rd, hc⟩ := jh
    refine ⟨_, _, ra.comp rc, rb.comp rd, ?_⟩
    rw [← Arr.comp_assoc, ha, Arr.comp_assoc, hc, ← Arr.comp_assoc,
      tensorComp a b c d (rc.on.tgt.trans ra.on.src.symm) (rd.on.tgt.trans rb.on.src.symm)]

private theorem allUnit {X : ι → C.Ob} {l : List ι} (h : ∀ i ∈ l, X i = 1) :
    l.ten X = 1 :=
  (List.ten_congr (Y := fun _ => (1 : C.Ob)) h).trans (List.ten_one l)

private theorem singleRoute {X : ι → C.Ob} {l k : List ι} {f : C.Arr}
    (r : Route X l k f) (one : ∀ i j, X i ≠ 1 → X j ≠ 1 → i = j) (nd : l.Nodup) :
    f = (l.ten X).id := by
  induction r with
  | id => rfl
  | swap l k =>
    rw [List.ten_append]
    by_cases h : ∀ i ∈ l, X i = 1
    · rw [allUnit h, swap_one_left, one_mul]
    · push Not at h
      obtain ⟨i, hi, hn⟩ := h
      have hk : ∀ j ∈ k, X j = 1 := by
        intro j hj
        by_contra hj'
        exact List.disjoint_of_nodup_append nd hi ((one i j hn hj').symm ▸ hj)
      rw [allUnit hk, swap_one_right, mul_one]
  | mul r s ih jh =>
    rw [ih nd.of_append_left, jh nd.of_append_right, List.ten_append,
      (inferInstance : C.Tensor).id_mul]
  | comp r s ih jh =>
    rw [ih (s.perm.nodup_iff.mp nd), Arr.id_comp s.on.tgt, jh nd]

private theorem uniqueSupported (support : List ι) {l k : List ι} (nd : l.Nodup)
    (X : ι → C.Ob) (outside : ∀ i ∈ l, i ∉ support → X i = 1)
    {f g : C.Arr} (r : Route X l k f) (s : Route X l k g) : f = g := by
  classical
  induction support generalizing X f g with
  | nil =>
    have h : ∀ i ∈ l, X i = (fun _ : ι => (1 : C.Ob)) i :=
      fun i hi => outside i hi (by simp)
    have hu : ∀ _i _j : ι, (1 : C.Ob) ≠ 1 → (1 : C.Ob) ≠ 1 → _i = _j :=
      fun _ _ bad => (bad rfl).elim
    exact (singleRoute (r.congr (Y := fun _ => 1) h) hu nd).trans
      (singleRoute (s.congr (Y := fun _ => 1) h) hu nd).symm
  | cons i t ih =>
    let A : ι → C.Ob := fun j => if j = i then X j else 1
    let B : ι → C.Ob := fun j => if j = i then 1 else X j
    have eq : ∀ j ∈ l, X j = A j * B j := by
      intro j _
      by_cases h : j = i <;> simp [A, B, h]
    have ha : ∀ j m, A j ≠ 1 → A m ≠ 1 → j = m := by
      intro j m hj hm
      have hj' : j = i := by
        by_contra h
        exact hj (if_neg h)
      have hm' : m = i := by
        by_contra h
        exact hm (if_neg h)
      exact hj'.trans hm'.symm
    have hb : ∀ j ∈ l, j ∉ t → B j = 1 := by
      intro j hj ht
      by_cases h : j = i
      · exact if_pos h
      · exact (if_neg h).trans (outside j hj (by simp [h, ht]))
    obtain ⟨a, b, ra, rb, he⟩ := unzipRoute (X := A) (Y := B)
      (r.congr (Y := fun j => A j * B j) eq)
    obtain ⟨c, d, rc, rd, hf⟩ := unzipRoute (X := A) (Y := B)
      (s.congr (Y := fun j => A j * B j) eq)
    apply (unzipWord_iso k A B).mono.cancel
    · rw [r.on.tgt, src_unzipWord]
      exact List.ten_congr (fun j hj => eq j (r.perm.mem_iff.mpr hj))
    · rw [s.on.tgt, src_unzipWord]
      exact List.ten_congr (fun j hj => eq j (s.perm.mem_iff.mpr hj))
    · rw [he, hf, singleRoute ra ha nd, singleRoute rc ha nd, ih B hb rb rd]

private theorem uniqueRoute {X : ι → C.Ob} {l k : List ι} {f g : C.Arr}
    (r : Route X l k f) (s : Route X l k g) (nd : l.Nodup) : f = g :=
  uniqueSupported l nd X (fun _ hi hn => (hn hi).elim) r s

private theorem weaveRoute (X : ι → C.Ob) {l k : List ι} (p : l.Perm k) (nd : l.Nodup) :
    Route X l k (weave X l k) := by
  obtain ⟨f, r⟩ := Route.exists_of_perm X p
  unfold weave
  exact Arr.pick_spec ⟨f, ⟨r.on, r⟩, fun _ h => uniqueRoute h.2 r nd⟩

private theorem mapRoute {J : Type} (X : ι → C.Ob) (e : J → ι) {l k : List J} {f : C.Arr}
    (r : Route (fun j => X (e j)) l k f) : Route X (l.map e) (k.map e) f := by
  induction r with
  | id l => simpa only [List.ten_map] using (Route.id (X := X) (l.map e))
  | swap l k =>
    simpa only [List.map_append, List.ten_map] using (Route.swap (X := X) (l.map e) (k.map e))
  | mul r s ih jh =>
    rw [List.map_append, List.map_append]
    exact ih.mul jh
  | comp r s ih jh => exact ih.comp jh

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

private theorem fullPerm (l : List I) (nd : l.Nodup) (all : ∀ i, i ∈ l) :
    (univ : Finset I).toList.Perm l := by
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) nd).mpr
  intro i
  simp [all i]

private theorem renameRoute (X : I → C.Ob) (e : J ≃ I) :
    Route X univ.toList (univ.toList.map e) (reTen X e) := by
  apply weaveRoute X _ (nodup_toList _)
  apply fullPerm _ ((nodup_toList _).map e.injective)
  intro i
  exact List.mem_map.mpr ⟨e.symm i, by simp, e.apply_symm_apply i⟩

private theorem universalIso : UnivTenIsoLaw := by
  intro C inst I J K fi fj fk X
  refine ⟨fun e => (renameRoute X e).iso, ?_, ?_⟩
  · intro e
    unfold splitTen
    refine (weaveRoute X (fullPerm _ ?_ ?_) (nodup_toList _)).iso
    · apply List.Nodup.append
      · apply (nodup_toList _).map
        intro i j h
        exact Sum.inl.inj (e.injective h)
      · apply (nodup_toList _).map
        intro i j h
        exact Sum.inr.inj (e.injective h)
      · intro x hx hy
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j, _, h⟩ := List.mem_map.mp hy
        cases e.injective h
    · intro x
      obtain ⟨i | j, rfl⟩ := e.surjective x
      · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, by simp, rfl⟩))
      · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j, by simp, rfl⟩))
  · intro e
    unfold groupTen
    refine (weaveRoute X (fullPerm _ ?_ ?_) (nodup_toList _)).iso
    · refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro i _
        apply (nodup_toList _).map
        intro j k h
        exact congrArg Prod.snd (e.injective h)
      · apply (nodup_toList (univ : Finset J)).imp
        intro i j hij x hx hy
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, _, h⟩ := List.mem_map.mp hy
        exact hij (congrArg Prod.fst (e.injective h.symm))
    · intro x
      obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective x
      exact List.mem_flatMap.mpr ⟨i, by simp, List.mem_map.mpr ⟨j, by simp, rfl⟩⟩

private theorem renameComp (X : I → C.Ob) (e : J ≃ I) (a : K ≃ J) :
    Arr.comp (reTen (fun j => X (e j)) a) (reTen X e) = reTen X (a.trans e) := by
  have r := mapRoute X e (renameRoute (fun j => X (e j)) a)
  rw [List.map_map] at r
  exact uniqueRoute (r.comp (renameRoute X e)) (renameRoute X (a.trans e)) (nodup_toList _)

private theorem renameRefl (X : I → C.Ob) :
    reTen X (Equiv.refl I) = (univ.ten X).id := by
  have h := renameRoute X (Equiv.refl I)
  rw [show (univ : Finset I).toList.map (Equiv.refl I) = univ.toList by simp] at h
  exact uniqueRoute h (Route.id _) (nodup_toList _)

private theorem coherence : ReTenCoherenceLaw := by
  intro C inst I J K fi fj fk X
  refine ⟨renameRefl X, fun e a => renameComp X e a, ?_⟩
  intro e
  apply (renameRoute X e).iso.inv_eq_of_left
  · rw [tgt_reTen, src_reTen]
  · rw [renameComp, src_reTen,
      show e.symm.trans e = Equiv.refl I by ext i; exact e.apply_symm_apply i,
      renameRefl]

end WavecRouteProof

open WavecRouteProof

theorem Conjectures.Bsd.WavecRouteWeaveUnivIso : (Conjectures.Bsd.LowerWaveCV1.RouteWeaveUnivIsoTheory) := by
  refine ⟨?_, ?_, ?_, ?_, universalIso, coherence, ?_⟩
  · intro C inst ι X Y l k f r
    exact unzipRoute (X := X) (Y := Y) r
  · intro C inst ι X l k f g r s nd
    exact uniqueRoute r s nd
  · intro C inst ι X l k p nd
    exact weaveRoute X p nd
  · intro C inst ι X l k p nd
    exact (weaveRoute X p nd).iso
  · intro C inst W I J K fi fj fk
    exact universalIso C (I := I) (J := J) (K := K) (fun _ => W)
