import Conjectures.Bsd.ClosureLowerWaveCV1

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.LowerWaveCV1

namespace WavecUnzip

variable {C : Sheet} [C.Tensor]

private theorem tensorComp (f g h k : C.Arr) (p : h.tgt = f.src) (q : k.tgt = g.src) :
    Arr.comp (f * g) (h * k) = Arr.comp f h * Arr.comp g k :=
  ((inferInstance : C.Tensor).comp_mul_comp (f := f) (g := h) (h := g) (k := k) p q).symm

private theorem leftAfterRight (f g : C.Arr) {X Y : C.Ob}
    (p : f.src = X) (q : g.tgt = Y) :
    Arr.comp (f * Y.id) (X.id * g) = f * g := by
  rw [tensorComp f Y.id X.id g p.symm q, Arr.comp_id p, Arr.id_comp q]

private theorem rightAfterLeft (f g : C.Arr) {X Y : C.Ob}
    (p : f.tgt = X) (q : g.src = Y) :
    Arr.comp (X.id * g) (f * Y.id) = f * g := by
  rw [tensorComp X.id g f Y.id p q.symm, Arr.id_comp p, Arr.comp_id q]

private theorem swapCols : InterchangeSwapCols := by
  intro C T a b c d
  have split : (a * c).swap (b * d) =
      Arr.comp (interchange b a d c)
        (Arr.comp (a.swap b * c.swap d) (interchange a c b d)) := by
    rw [swap_mul_left a c (b * d), swap_mul_right a b d, swap_mul_right c b d,
      Arr.comp_mul_id (f := b.id * a.swap d) (g := a.swap b * d.id)
        (by simp only [Arr.tgt_mul, Arr.src_mul, tgt_swap, src_swap, tgt_id, src_id, mul_assoc]) c,
      Arr.id_mul_comp a (f := b.id * c.swap d) (g := c.swap b * d.id)
        (by simp only [Arr.tgt_mul, Arr.src_mul, tgt_swap, src_swap, tgt_id, src_id, mul_assoc]),
      ← leftAfterRight (a.swap b) (c.swap d) (src_swap a b) (tgt_swap c d)]
    simp only [interchange, T.id_mul, mul_assoc, Arr.comp_assoc]
  rw [split, Arr.comp_assoc, Arr.comp_assoc, interchange_interchange,
    Arr.comp_id (f := a.swap b * c.swap d) (X := (a * b) * (c * d))
      (by rw [Arr.src_mul, src_swap, src_swap])]

private theorem wrapComp (x y : C.Ob) (f g : C.Arr) (p : g.tgt = f.src) :
    x.id * Arr.comp f g * y.id = Arr.comp (x.id * f * y.id) (x.id * g * y.id) := by
  rw [Arr.id_mul_comp x p, Arr.comp_mul_id (f := x.id * f) (g := x.id * g)
    (by rw [Arr.tgt_mul, Arr.src_mul, tgt_id, src_id, p]) y]

private theorem threeRows : InterchangeThreeRows := by
  intro C T a b c d e f
  have mid :
      Arr.comp (((a * c) * b).id * (d.swap e * f.id))
        ((a.id * b.swap c) * ((d * e) * f).id) =
      Arr.comp ((a.id * b.swap c) * ((e * d) * f).id)
        (((a * b) * c).id * (d.swap e * f.id)) := by
    rw [rightAfterLeft (a.id * b.swap c) (d.swap e * f.id)
          (X := (a * c) * b) (Y := (d * e) * f)
          (by rw [Arr.tgt_mul, tgt_id, tgt_swap, mul_assoc])
          (by rw [Arr.src_mul, src_swap, src_id]),
        leftAfterRight (a.id * b.swap c) (d.swap e * f.id)
          (X := (a * b) * c) (Y := (e * d) * f)
          (by rw [Arr.src_mul, src_id, src_swap, mul_assoc])
          (by rw [Arr.tgt_mul, tgt_swap, tgt_id])]
  unfold interchange
  rw [swap_mul_left b d e, swap_mul_right b c e,
    wrapComp (a * c) f (b.swap e * d.id) (b.id * d.swap e)
      (by simp only [Arr.tgt_mul, Arr.src_mul, tgt_swap, src_swap, tgt_id, src_id, mul_assoc]),
    wrapComp a (d * f) (c.id * b.swap e) (b.swap c * e.id)
      (by simp only [Arr.tgt_mul, Arr.src_mul, tgt_swap, src_swap, tgt_id, src_id, mul_assoc])]
  simpa only [interchange, T.id_mul, mul_assoc, Arr.comp_assoc] using
    congrArg (fun t => Arr.comp (interchange (a * c) b e (d * f)) t) mid

private theorem invId (x : C.Ob) : x.id.inv = x.id := by
  exact (Arr.iso_one x).inv_eq_of_right rfl (Arr.id_comp (f := x.id) (X := x) rfl)

private theorem threeCols : InterchangeThreeCols := by
  intro C T a b c d e f
  have h := congrArg Arr.inv (threeRows C a d b e c f)
  rw [Arr.inv_comp_eq (iso_interchange (a * b) (d * e) c f)
        ((iso_interchange a d b e).mul (Arr.iso_one (c * f)))
        (by rw [Arr.tgt_mul, tgt_interchange, tgt_id, src_interchange]),
      Arr.inv_comp_eq (iso_interchange a d (b * c) (e * f))
        ((Arr.iso_one (a * d)).mul (iso_interchange b e c f))
        (by rw [Arr.tgt_mul, tgt_id, tgt_interchange, src_interchange]),
      (iso_interchange a d b e).inv_mul (Arr.iso_one (c * f)),
      (Arr.iso_one (a * d)).inv_mul (iso_interchange b e c f)] at h
  simpa only [inv_interchange, invId] using h

private theorem naturality : InterchangeNat := by
  intro C T f g h k
  unfold interchange
  rw [show (f * g) * (h * k) = (f * (g * h)) * k by simp only [mul_assoc],
      show (f * h) * (g * k) = (f * (h * g)) * k by simp only [mul_assoc],
      tensorComp (f.tgt.id * g.tgt.swap h.tgt) k.tgt.id (f * (g * h)) k
        (by rw [Arr.tgt_mul, Arr.tgt_mul, Arr.src_mul, src_id, src_swap]) rfl,
      tensorComp (f * (h * g)) k (f.src.id * g.src.swap h.src) k.src.id
        (by rw [Arr.tgt_mul, tgt_id, tgt_swap, Arr.src_mul, Arr.src_mul]) rfl,
      tensorComp f.tgt.id (g.tgt.swap h.tgt) f (g * h) rfl
        (by rw [Arr.tgt_mul, src_swap]),
      tensorComp f (h * g) f.src.id (g.src.swap h.src) rfl
        (by rw [tgt_swap, Arr.src_mul]),
      Arr.id_comp (f := f) rfl, Arr.comp_id (f := f) rfl,
      Arr.id_comp (f := k) rfl, Arr.comp_id (f := k) rfl, swap_nat g h]

private theorem appendLaw : UnzipWordAppend := by
  intro C T ι l k X Y
  induction l with
  | nil =>
    rw [List.nil_append, List.ten_nil, List.ten_nil, unzipWord_nil, one_mul,
      interchange_one_left, one_mul, Arr.id_comp (tgt_unzipWord k X Y)]
  | cons i l ih =>
    simp only [List.cons_append, unzipWord_cons, List.ten_cons, List.ten_append, ih]
    have split :
        Arr.comp (interchange (X i) (Y i) (l.ten X) (l.ten Y) * (k.ten X * k.ten Y).id)
          (((X i * Y i).id * unzipWord l X Y) * unzipWord k X Y) =
        Arr.comp (interchange (X i) (Y i) (l.ten X) (l.ten Y))
          ((X i * Y i).id * unzipWord l X Y) * unzipWord k X Y := by
      rw [tensorComp (interchange (X i) (Y i) (l.ten X) (l.ten Y)) (k.ten X * k.ten Y).id
            ((X i * Y i).id * unzipWord l X Y) (unzipWord k X Y)
            (by rw [Arr.tgt_mul, tgt_id, tgt_unzipWord, src_interchange])
            (tgt_unzipWord k X Y),
          Arr.id_comp (tgt_unzipWord k X Y)]
    rw [Arr.id_mul_comp (X i * Y i)
          (f := interchange (l.ten X) (l.ten Y) (k.ten X) (k.ten Y))
          (g := unzipWord l X Y * unzipWord k X Y)
          (by rw [Arr.tgt_mul, tgt_unzipWord, tgt_unzipWord, src_interchange]),
        ← split]
    simpa only [Arr.comp_assoc, mul_assoc] using
      congrArg (fun t => Arr.comp t (((X i * Y i).id * unzipWord l X Y) * unzipWord k X Y))
        (threeRows C (X i) (Y i) (l.ten X) (l.ten Y) (k.ten X) (k.ten Y)).symm

private theorem swapLaw : UnzipWordSwap := by
  intro C T ι l X Y
  induction l with
  | nil => simp only [List.ten_nil, unzipWord_nil, swap_one_left, T.id_one]
  | cons i l ih =>
    simp only [List.ten_cons, unzipWord_cons]
    rw [← Arr.comp_assoc, swapCols C (X i) (Y i) (l.ten X) (l.ten Y),
      Arr.comp_assoc,
      tensorComp ((X i).swap (Y i)) ((l.ten X).swap (l.ten Y))
        (X i * Y i).id (unzipWord l X Y) (src_swap _ _).symm
        (by rw [tgt_unzipWord, src_swap]),
      Arr.comp_id (src_swap (X i) (Y i)), ih,
      Arr.comp_assoc (interchange (Y i) (X i) (l.ten Y) (l.ten X)),
      tensorComp (Y i * X i).id (unzipWord l Y X)
        ((X i).swap (Y i)) (l.ten (fun j => (X j).swap (Y j))) (tgt_swap _ _)
        (by
          rw [src_unzipWord]
          clear ih
          induction l with
          | nil => rw [List.ten_nil, List.ten_nil, Arr.tgt_one]
          | cons j l h => rw [List.ten_cons, List.ten_cons, Arr.tgt_mul, tgt_swap, h]),
      Arr.id_comp (tgt_swap (X i) (Y i))]

private theorem tenTgt {ι : Type} (l : List ι) (f : ι → C.Arr) :
    (l.ten f).tgt = l.ten (fun i => (f i).tgt) := by
  induction l with
  | nil => rw [List.ten_nil, List.ten_nil, Arr.tgt_one]
  | cons i l ih => rw [List.ten_cons, List.ten_cons, Arr.tgt_mul, ih]

private theorem tenSrc {ι : Type} (l : List ι) (f : ι → C.Arr) :
    (l.ten f).src = l.ten (fun i => (f i).src) := by
  induction l with
  | nil => rw [List.ten_nil, List.ten_nil, Arr.src_one]
  | cons i l ih => rw [List.ten_cons, List.ten_cons, Arr.src_mul, ih]

private theorem natLaw : UnzipWordNat := by
  intro C T ι l f g
  let X := fun i => (f i).src
  let Y := fun i => (g i).src
  let U := fun i => (f i).tgt
  let V := fun i => (g i).tgt
  change Arr.comp (unzipWord l U V) (l.ten (fun i => f i * g i)) =
    Arr.comp (l.ten f * l.ten g) (unzipWord l X Y)
  induction l with
  | nil => simp only [List.ten_nil, unzipWord_nil, one_mul]
  | cons i l ih =>
    have step :
        Arr.comp ((U i * V i).id * unzipWord l U V)
          ((f i * g i) * l.ten (fun j => f j * g j)) =
        Arr.comp ((f i * g i) * (l.ten f * l.ten g)) ((X i * Y i).id * unzipWord l X Y) := by
      have p : (f i * g i).tgt = U i * V i := Arr.tgt_mul _ _
      have q : (f i * g i).src = X i * Y i := Arr.src_mul _ _
      rw [tensorComp (U i * V i).id (unzipWord l U V) (f i * g i)
            (l.ten (fun j => f j * g j)) p
            (by simp only [tenTgt, Arr.tgt_mul, src_unzipWord, U, V]),
          tensorComp (f i * g i) (l.ten f * l.ten g) (X i * Y i).id (unzipWord l X Y)
            q.symm (by simp only [tgt_unzipWord, Arr.src_mul, tenSrc, X, Y]),
          Arr.id_comp p, Arr.comp_id q, ih]
    have h := naturality C (f i) (g i) (l.ten f) (l.ten g)
    rw [tenTgt, tenTgt, tenSrc, tenSrc] at h
    simp only [unzipWord_cons, List.ten_cons]
    rw [Arr.comp_assoc, step, ← Arr.comp_assoc, h, Arr.comp_assoc]

end WavecUnzip

theorem Conjectures.Bsd.WavecInterchangeUnzipLaws : (Conjectures.Bsd.LowerWaveCV1.InterchangeUnzipTheory) := by
  exact ⟨WavecUnzip.swapCols, WavecUnzip.threeRows, WavecUnzip.threeCols,
    WavecUnzip.naturality, WavecUnzip.appendLaw, WavecUnzip.swapLaw, WavecUnzip.natLaw⟩
