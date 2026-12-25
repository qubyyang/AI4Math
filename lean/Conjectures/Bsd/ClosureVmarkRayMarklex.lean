import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd.SeedC03 (Sheet HMat QRow)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (Wall WallDom WallRep RatReal)

namespace VmarkLine

variable {C : Sheet} [C.Length] [C.Ranked] {J : Type}
  {W : WallRep C J} {D : WallDom} {A H : HMat ℕ}
  {f g : HMat ℕ → C.Arr}

private structure Pencil (W : WallRep C J) (D : WallDom) (H : HMat ℕ)
    (f g : HMat ℕ → C.Arr) : Prop where
  step {B} : D.Valid B → D.Valid (B + H)
  left {B} : D.Valid B → (f B).On (W.X B) (W.X (B + H))
  right {B} : D.Valid B → (g B).On (W.X B) (W.X (B + H))
  square {B} : D.Valid B → (g (B + H)).comp (f B) = (f (B + H)).comp (g B)
  cover {B} : D.Valid B → (W.X B).full ≠ ⊥ →
    (g (B + H)).im ⊔ (f (B + H)).im = (W.X (B + H + H)).full
  moveF {B} {p : Wall J} : D.Valid B → D.Step p →
    (f (B + p.wt)).comp (W.d p B) = (W.d p (B + H)).comp (f B)
  moveG {B} {p : Wall J} : D.Valid B → D.Step p →
    (g (B + p.wt)).comp (W.d p B) = (W.d p (B + H)).comp (g B)

private theorem coeval {u w : C.Arr} (h : u.tgt = w.tgt) (z : C.El) :
    u.copair w z = u (u.src.fst w.src z) + w (u.src.snd w.src z) := by
  exact Arr.add_apply (f := u.comp (u.src.fst w.src))
    (g := w.comp (u.src.snd w.src)) ⟨rfl, h⟩ z

private theorem coimage {u w : C.Arr} (h : u.tgt = w.tgt) :
    u.im ⊔ w.im ≤ (u.copair w).im := by
  apply sup_le
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Arr.mem_im.mp hz
    refine Arr.mem_im.mpr ⟨_, Ob.zip_mem (X := u.src) (Y := w.src) x 0, ?_⟩
    rw [coeval h, Ob.fst_zip, Ob.snd_zip, Ob.id_apply hx, map_zero, map_zero, add_zero]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Arr.mem_im.mp hz
    refine Arr.mem_im.mpr ⟨_, Ob.zip_mem (X := u.src) (Y := w.src) 0 x, ?_⟩
    rw [coeval h, Ob.fst_zip, Ob.snd_zip, Ob.id_apply hx, map_zero, map_zero, zero_add]

private theorem finish {X Y Z : C.Ob} {a b u w : C.Arr}
    (ha : a.On X Y) (hb : b.On X Y) (hu : u.On Y Z) (hw : w.On Y Z)
    (sq : u.comp a = w.comp b) (hm : (a.pair b).Mono)
    (hs : Y.rk + Y.rk ≤ X.rk + len (u.im ⊔ w.im)) :
    Exact (a.pair b) ((-u).copair w) := by
  have mid : (a.pair b).tgt = ((-u).copair w).src := by
    change a.tgt.plus b.tgt = u.src.plus w.src
    rw [ha.tgt, hb.tgt, hu.src, hw.src]
  have ht : (-u).tgt = w.tgt := hu.tgt.trans hw.tgt.symm
  refine ⟨mid, eq_of_len ?_ ?_⟩
  · intro z hz
    obtain ⟨x, _, rfl⟩ := Arr.mem_im.mp hz
    refine Arr.mem_ker.mpr ⟨mid ▸ (a.pair b).apply_mem x, ?_⟩
    rw [coeval ht, Arr.pair_apply (ha.src.trans hb.src.symm), Arr.src_neg,
      ha.tgt, hb.tgt, hu.src, hw.src, Ob.fst_zip, Ob.snd_zip,
      Ob.id_apply (ha.apply_mem x), Ob.id_apply (hb.apply_mem x), Arr.neg_apply]
    change -(u.comp a x) + w.comp b x = 0
    rw [sq, neg_add_cancel]
  · have hr := ((-u).copair w).len_add_ker
    rw [← mid, Arr.tgt_pair, ha.tgt, hb.tgt, Ob.rk_plus] at hr
    have hl := len_mono (coimage ht)
    rw [Arr.im_neg, Arr.len_im ((-u).copair w)] at hl
    rw [Arr.len_im, hm.len_eq, Arr.src_pair, ha.src]
    linarith only [hr, hl, hs]

private theorem flatMono (L : Pencil W D H f g) (Q : HMat ℕ → Prop)
    (start : Q A) (valid : ∀ B, Q B → D.Valid B)
    (prev : ∀ B, Q B → Q (B - H))
    (nz : ∀ B, Q B → (W.X B).full ≠ ⊥)
    (same : (W.X A).rk = (W.X (A + H)).rk) :
    ((f A).pair (g A)).Mono := by
  let F : ℕ → HMat ℕ → C.Cut := Nat.rec (motive := fun _ => HMat ℕ → C.Cut)
    (fun B => (W.X B).full) (fun _ U B => (f (B - H)).map (U (B - H)))
  have nextF (n : ℕ) (B : HMat ℕ) : F (n+1) (B+H) = (f B).map (F n B) := by
    change (f (B + H - H)).map (F n (B + H - H)) = _
    rw [add_sub_cancel_right]
  have sub (n : ℕ) (B : HMat ℕ) (h : Q B) : F n B ≤ (W.X B).full := by
    cases n with
    | zero => exact le_rfl
    | succ n =>
      have t := (L.left (valid _ (prev B h))).tgt
      rw [sub_add_cancel] at t
      rw [← t]
      exact Arr.map_le_full _ _
  have down (n : ℕ) (B : HMat ℕ) (h : Q B) : F (n+1) B ≤ F n B := by
    induction n generalizing B with
    | zero => exact sub 1 B h
    | succ n ih => exact (f (B-H)).map_mono (ih (B-H) (prev B h))
  have spanF (n : ℕ) (B : HMat ℕ) (h : Q B) :
      (g B).map (F n B) ⊔ (f B).map (F n B) = F n (B+H) := by
    induction n generalizing B with
    | zero =>
      change (g B).map (W.X B).full ⊔ (f B).map (W.X B).full = (W.X (B+H)).full
      rw [Arr.map_full (L.right (valid B h)).src, Arr.map_full (L.left (valid B h)).src]
      have hc := L.cover (valid _ (prev B h)) (nz _ (prev B h))
      rwa [sub_add_cancel] at hc
    | succ n ih =>
      have he := ih (B-H) (prev B h)
      rw [sub_add_cancel] at he
      have hc := L.square (valid _ (prev B h))
      rw [sub_add_cancel] at hc
      rw [nextF]
      change (g B).map ((f (B-H)).map (F n (B-H))) ⊔
        (f B).map ((f (B-H)).map (F n (B-H))) = (f B).map (F n B)
      rw [← Arr.map_comp, hc, Arr.map_comp, ← Arr.map_sup, he]
  have hA := valid A start
  let K := (f A).ker ⊓ (g A).ker
  have bound (n : ℕ) : len (F n A ⊔ K) ≤ len (F n (A+H)) := by
    induction n with
    | zero =>
      have hk : K ≤ (W.X A).full :=
        le_trans inf_le_left (by rw [← (L.left hA).src]; exact Arr.ker_le_full _)
      change len ((W.X A).full ⊔ K) ≤ len (W.X (A+H)).full
      rw [sup_eq_left.mpr hk]
      exact same.le
    | succ n ih =>
      have hg : F n A ≤ (g A).src.full := by rw [(L.right hA).src]; exact sub n A start
      have hv : (g A).map (F (n+1) A) ≤ F (n+1) (A+H) :=
        (le_sup_left.trans (spanF (n+1) A start).le)
      have hh : F (n+1) A ⊔ K ≤ (g A).comap (F (n+1) (A+H)) :=
        sup_le ((Arr.map_le_iff_le_comap ((down n A start).trans hg)).mp hv)
          (le_trans inf_le_right ((g A).ker_le_comap _))
      have e : F n (A+H) = (g A).map (F n A) ⊔ F (n+1) (A+H) := by
        rw [nextF, spanF n A start]
      have b := gap_anti_right (F n A) hh
      rw [← (g A).gap_map hg, gap_eq_sup, ← e, gap_eq_sup,
        ← sup_assoc, sup_eq_left.mpr (down n A start)] at b
      linarith only [ih, b]
  have drop (n : ℕ) : len (F (n+1) (A+H)) + len K ≤ len (F n (A+H)) := by
    have hu : F n A ≤ (f A).src.full := by rw [(L.left hA).src]; exact sub n A start
    have hk : len (F n A ⊓ K) ≤ len (F n A ⊓ (f A).ker) :=
      len_mono (inf_le_inf_left _ inf_le_left)
    rw [nextF, Arr.len_map hu, gap_eq]
    linarith only [hk, bound n, len_val (F n A) K]
  rw [Arr.Mono, Arr.ker_pair ((L.left hA).src.trans (L.right hA).src.symm)]
  change K = ⊥
  apply Cut.len_eq_zero.mp
  by_contra hne
  have hk := lt_of_le_of_ne K.len_nonneg (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (len (F 0 (A+H)) / len K)
  have many (i : ℕ) : len (F i (A+H)) + (i : ℝ) * len K ≤ len (F 0 (A+H)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [ih, drop i]
  linarith only [(div_lt_iff₀ hk).mp hn, many n, (F n (A+H)).len_nonneg]

private theorem flatCase (L : Pencil W D H f g) (Q : HMat ℕ → Prop)
    (start : Q A) (valid : ∀ B, Q B → D.Valid B)
    (prev : ∀ B, Q B → Q (B-H))
    (nextQ : ∀ B, Q B → Q (B+H))
    (same : ∀ B, Q B → (W.X B).rk = (W.X A).rk) :
    ((f A).pair (g A)).Mono ∧
      Exact ((f A).pair (g A)) ((-g (A+H)).copair (f (A+H))) := by
  have ha := valid A start
  have hb := L.step ha
  have h1 := same _ (nextQ _ start)
  have h2 := same _ (nextQ _ (nextQ _ start))
  have hm : ((f A).pair (g A)).Mono := by
    by_cases hz : (W.X A).rk = 0
    · apply Arr.mono_of_le
      rw [Arr.src_pair, (L.left ha).src, hz]
      exact Arr.len_nonneg _
    exact flatMono L Q start valid prev (fun B h he =>
      hz ((same B h).symm.trans (Ob.rk_eq_zero.mpr he))) h1.symm
  refine ⟨hm, finish (L.left ha) (L.right ha) (L.right hb) (L.left hb) (L.square ha) hm ?_⟩
  by_cases hz : (W.X A).full = ⊥
  · rw [h1, Ob.rk_eq_zero.mpr hz, zero_add, zero_add]
    exact Cut.len_nonneg _
  rw [L.cover ha hz, Ob.len_full, h1, h2]

variable {v : QRow ℕ} {a c t : ℝ}

private structure Growth (W : WallRep C J) (D : WallDom) (v : QRow ℕ)
    (A : HMat ℕ) (a c : ℝ) : Prop where
  valid : D.Valid A
  ray : D.Ray v
  pos : 0 < a
  slope : 0 < c
  rank : ∀ s : ℝ, D.Scalar s → 0 < a + s → (W.X (A + s • v.sq)).rk = c * (a + s)

private theorem baseRank (d : D.Closed) (R : Growth W D v A a c) :
    (W.X A).rk = c * a := by
  simpa only [zero_smul, add_zero] using R.rank 0 (d.rat RatReal.zero) (by simpa using R.pos)

private theorem shiftGrowth (d : D.Closed) (R : Growth W D v A a c)
    (ht : D.Scalar t) (hp : 0 < a + t) :
    Growth W D v (A + t • v.sq) (a+t) c := by
  refine ⟨d.step' R.valid R.ray ht, R.ray, hp, R.slope, ?_⟩
  intro s hs h
  rw [add_assoc, ← add_smul, add_assoc a]
  exact R.rank _ (d.add ht hs) (by rwa [← add_assoc])

private theorem closeStep (d : D.Closed) (ha : 0 < a) (hc : 0 < c)
    {k : ℝ} (hk : 0 < k) :
    ∃ s : ℝ, D.Scalar s ∧ 0 < s ∧ s < a ∧ c * (a-s) < k := by
  obtain ⟨q, hq, hqa⟩ := exists_rat_btwn
    (max_lt_iff.mpr ⟨ha, sub_lt_self a (div_pos hk hc)⟩)
  obtain ⟨h0,h1⟩ := max_lt_iff.mp hq
  exact ⟨q, d.rat (RatReal.cast q), h0, hqa, (lt_div_iff₀' hc).mp (by linarith)⟩

private theorem backCover (d : D.Closed) (cover : W.Cover D)
    (R : Growth W D v A a c) {i j : J} (hij : i ≠ j)
    {s : ℝ} (hs : D.Scalar s) (hs0 : 0 < s) (hsa : s < a)
    (ht : D.Scalar t) (ht0 : 0 ≤ t) :
    (W.d ⟨v,j,t⟩ A).im ⊔ (W.d ⟨v,i,s⟩ (A + (-s) • v.sq + t • v.sq)).im =
      (W.X (A + t • v.sq)).full := by
  have B := shiftGrowth d R (d.neg hs) (by linarith)
  have nz : (W.X (A + (-s) • v.sq)).full ≠ ⊥ := by
    intro h
    exact (mul_pos R.slope B.pos).ne' ((baseRank d B).symm.trans (Ob.rk_eq_zero.mpr h))
  have h := cover (p := ⟨v,i,s⟩) (q := ⟨v,j,t⟩) B.valid
    ⟨R.ray, hs, hs0.le⟩ ⟨R.ray, ht, ht0⟩ ⟨rfl,hij⟩ nz
  have e : A + (-s) • v.sq + s • v.sq = A := by rw [neg_smul, add_assoc, neg_add_cancel, add_zero]
  change (W.d ⟨v,j,t⟩ (A + (-s) • v.sq + s • v.sq)).im ⊔
    (W.d ⟨v,i,s⟩ (A + (-s) • v.sq + t • v.sq)).im =
    (W.X (A + (-s) • v.sq + s • v.sq + t • v.sq)).full at h
  rwa [e] at h

private theorem wallMono [Nontrivial J] (d : D.Closed) (laws : W.Laws D)
    (cover : W.Cover D) (R : Growth W D v A a c) (j : J)
    (ht : D.Scalar t) (ht0 : 0 ≤ t) : (W.d ⟨v,j,t⟩ A).Mono := by
  obtain ⟨i, hij⟩ := exists_ne j
  have onj := laws.on (p := ⟨v,j,t⟩) R.valid ⟨R.ray, ht, ht0⟩
  apply Arr.mono_of_le
  rw [onj.src, baseRank d R]
  by_contra! bad
  obtain ⟨s,hs,hs0,hsa,small⟩ := closeStep d R.pos R.slope (sub_pos.mpr bad)
  have hc := backCover d cover R hij hs hs0 hsa ht ht0
  have h := Cut.len_sup_le (W.d ⟨v,j,t⟩ A).im
    (W.d ⟨v,i,s⟩ (A + (-s) • v.sq + t • v.sq)).im
  rw [hc, Ob.len_full, Arr.len_im, Arr.len_im, R.rank t ht (by linarith [R.pos])] at h
  have B := shiftGrowth d R (d.neg hs) (by linarith)
  have b := (W.d ⟨v,i,s⟩ (A + (-s) • v.sq + t • v.sq)).len_le_src
  have onI := laws.on (p := ⟨v,i,s⟩) (d.step' B.valid R.ray ht) ⟨R.ray, hs, hs0.le⟩
  rw [onI.src, B.rank t ht (by linarith)] at b
  linarith only [small, h, b]

private theorem kerStep (L : Pencil W D H f g) (h : D.Valid A)
    (nz : (W.X A).full ≠ ⊥)
    (eq : (W.X (A+H+H)).rk + (W.X A).rk = (W.X (A+H)).rk + (W.X (A+H)).rk) :
    len (f (A+H)).ker ≤ len (f A).ker := by
  have le : (g (A+H)).map (f A).im ≤ (f (A+H)).im := by
    rw [← Arr.im_comp, L.square h]
    exact Arr.im_comp_le_im _ _
  have b := gap_anti_right (g (A+H)).im le
  have hsrc := (L.right (L.step h)).src
  have b' := (g (A+H)).gap_map_le (g (A+H)).src.full (f A).im
  change gap (g (A+H)).im ((g (A+H)).map (f A).im) ≤
    gap (g (A+H)).src.full (f A).im at b'
  have E := b.trans b'
  have hf : (f A).im ≤ (W.X (A+H)).full := by
    rw [← (L.left h).tgt]
    exact Arr.im_le_full _
  rw [gap_eq_sup, L.cover h nz, hsrc, gap_of_ge hf, Ob.len_full, Ob.len_full,
    Arr.len_im, Arr.len_im] at E
  have u := (f A).len_add_ker
  have w := (f (A+H)).len_add_ker
  rw [(L.left h).src] at u
  rw [(L.left (L.step h)).src] at w
  linarith only [u, w, E, eq]

private theorem kerIter (d : D.Closed) (L : Pencil W D (t • v.sq) f g)
    (R : Growth W D v A a c) (ht : D.Scalar t) (ht0 : 0 < t) (n : ℕ) :
    D.Scalar ((n : ℝ)*t) ∧
    len (f (A + ((n : ℝ)*t) • v.sq)).ker ≤ len (f A).ker := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_smul, add_zero]
    exact ⟨d.rat RatReal.zero, le_rfl⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_smul, ← add_assoc]
    have hp : 0 < a + (n : ℝ)*t := add_pos_of_pos_of_nonneg R.pos (by positivity)
    have B := shiftGrowth d R ih.1 hp
    have B' := shiftGrowth d B ht (add_pos hp ht0)
    have nz : (W.X (A + ((n : ℝ)*t) • v.sq)).full ≠ ⊥ := by
      intro e
      exact (mul_pos R.slope hp).ne' ((baseRank d B).symm.trans (Ob.rk_eq_zero.mpr e))
    refine ⟨d.add ih.1 ht, le_trans (kerStep L B.valid nz ?_) ih.2⟩
    rw [B'.rank t ht (by linarith), baseRank d B, baseRank d B']
    ring

private theorem kerMove [Nontrivial J] (d : D.Closed) (laws : W.Laws D)
    (cover : W.Cover D) (L : Pencil W D H f g) (R : Growth W D v A a c)
    (j : J) {s : ℝ} (hs : D.Scalar s) (hs0 : 0 ≤ s) :
    (W.d ⟨v,j,s⟩ A).map (f A).ker ≤ (f (A + s • v.sq)).ker ∧
    len ((W.d ⟨v,j,s⟩ A).map (f A).ker) = len (f A).ker := by
  have h : D.Step (⟨v,j,s⟩ : Wall J) := ⟨R.ray,hs,hs0⟩
  have hw := laws.on R.valid h
  have src : (f A).ker ≤ (W.d ⟨v,j,s⟩ A).src.full := by
    rw [hw.src, ← (L.left R.valid).src]
    exact Arr.ker_le_full _
  refine ⟨?_, (wallMono d laws cover R j hs hs0).len_map src⟩
  apply Arr.map_le_iff.mpr
  intro z hz
  refine Arr.mem_ker.mpr ⟨?_, ?_⟩
  · rw [(L.left (d.step' R.valid R.ray hs)).src]
    exact hw.apply_mem z
  · have e := Arr.congr_apply (L.moveF R.valid h) z
    rw [Arr.comp_apply, Arr.comp_apply, (Arr.mem_ker.mp hz).2, map_zero] at e
    exact e

private theorem kerForward [Nontrivial J] (d : D.Closed) (laws : W.Laws D)
    (cover : W.Cover D) (L : Pencil W D (t • v.sq) f g)
    (R : Growth W D v A a c) (ht : D.Scalar t) (ht0 : 0 < t)
    {s : ℝ} (hs : D.Scalar s) (hs0 : 0 < s) :
    len (f (A + s • v.sq)).ker ≤ len (f A).ker := by
  obtain ⟨n,hn⟩ := exists_nat_gt (s/t)
  have E := kerIter d L R ht ht0 n
  have hu : D.Scalar ((n : ℝ)*t-s) := by
    rw [sub_eq_add_neg]
    exact d.add E.1 (d.neg hs)
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  have K := kerMove d laws cover L (shiftGrowth d R hs (add_pos R.pos hs0))
    j hu (sub_nonneg.mpr ((div_lt_iff₀ ht0).mp hn).le)
  have h := K.2.ge.trans (len_mono K.1)
  rw [add_assoc, ← add_smul, add_comm s, sub_add_cancel] at h
  exact h.trans E.2

private theorem growMono [Nontrivial J] (d : D.Closed) (laws : W.Laws D)
    (cover : W.Cover D) (L : Pencil W D (t • v.sq) f g)
    (R : Growth W D v A a c) (ht : D.Scalar t) (ht0 : 0 < t) :
    (f A).Mono := by
  apply Cut.len_eq_zero.mp
  by_contra hne
  have hk := lt_of_le_of_ne (f A).ker.len_nonneg (Ne.symm hne)
  obtain ⟨s,hs,hs0,hsa,hsmall⟩ := closeStep d R.pos R.slope hk
  obtain ⟨i,j,hij⟩ := exists_pair_ne J
  have b := kerForward d laws cover L R ht ht0 hs hs0
  have inc (u : J) : (f (A + s • v.sq)).ker ≤ (W.d ⟨v,u,s⟩ A).im := by
    have h := kerMove d laws cover L R u hs hs0.le
    exact (eq_of_len h.1 (b.trans h.2.ge)).ge.trans (Arr.map_le_im _ _)
  have k := kerMove d laws cover L R i hs hs0.le
  have hle := k.2.ge.trans ((len_mono k.1).trans (len_mono (le_inf (inc j) (inc i))))
  have hc := backCover d cover R hij hs hs0 hsa hs hs0.le
  have e : A + (-s) • v.sq + s • v.sq = A := by
    rw [neg_smul, add_assoc, neg_add_cancel, add_zero]
  rw [e] at hc
  have r (u : J) : len (W.d ⟨v,u,s⟩ A).im = c * a := by
    rw [Arr.len_im, (wallMono d laws cover R u hs hs0.le).len_eq,
      (laws.on (p := ⟨v,u,s⟩) R.valid ⟨R.ray,hs,hs0.le⟩).src, baseRank d R]
  have vlen := len_val (W.d ⟨v,j,s⟩ A).im (W.d ⟨v,i,s⟩ A).im
  rw [hc, Ob.len_full, R.rank s hs (add_pos R.pos hs0), r j, r i] at vlen
  linarith only [hsmall, hle, vlen]

private theorem rowCost {u w p q : C.Arr} {X : C.Ob}
    (src : u.src = X) (tgt : p.tgt = X)
    (sq : u.comp p = q.comp w) :
    gap u.im (q.map w.im) ≤ X.rk - len p := by
  have h : p.im ≤ X.full := by rw [← tgt]; exact p.im_le_full
  have b := u.gap_map_le u.src.full p.im
  change gap u.im (u.map p.im) ≤ gap u.src.full p.im at b
  rw [← Arr.im_comp, sq, Arr.im_comp, src, gap_of_ge h, Ob.len_full, Arr.len_im] at b
  exact b

private theorem rowRaise [Nontrivial J] (d : D.Closed) (laws : W.Laws D)
    (cover : W.Cover D) (L : Pencil W D H f g)
    (R : Growth W D v (A+H) a c) (ha : D.Valid A)
    {s : ℝ} (hs : D.Scalar s) (hs0 : 0 ≤ s)
    (nz : (W.X (A + s • v.sq)).full ≠ ⊥) :
    (W.X (A + s • v.sq + H + H)).rk - len ((g (A+H)).im ⊔ (f (A+H)).im) ≤
      2 * ((W.X (A + H + s • v.sq)).rk - (W.X (A+H)).rk) := by
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  let p : Wall J := ⟨v,j,s⟩
  have sp : D.Step p := ⟨R.ray, hs, hs0⟩
  have B : D.Valid (A+H+p.wt) := d.step' R.valid R.ray hs
  have hw := laws.on R.valid sp
  have b1 := rowCost (L.right B).src hw.tgt (L.moveG R.valid sp)
  have b2 := rowCost (L.left B).src hw.tgt (L.moveF R.valid sp)
  have b := (gap_sup_le _ _ _ _).trans (add_le_add b1 b2)
  have he : (g (A+H+p.wt)).im ⊔ (f (A+H+p.wt)).im =
      (W.X (A + s • v.sq + H + H)).full := by
    rw [add_right_comm A H p.wt]
    exact L.cover (d.step' ha R.ray hs) nz
  have ep : len (W.d p (A+H)) = (W.X (A+H)).rk :=
    (wallMono d laws cover R j hs hs0).len_eq.trans (congrArg Ob.rk hw.src)
  rw [he, ← Arr.map_sup, ep] at b
  have h := (sub_le_gap _ _).trans b
  rw [Ob.len_full] at h
  have h' := (W.d p (A+H+H)).len_map_le ((g (A+H)).im ⊔ (f (A+H)).im)
  change (W.X (A + s • v.sq + H + H)).rk - len ((g (A+H)).im ⊔ (f (A+H)).im) ≤
      2 * ((W.X (A + H + p.wt)).rk - (W.X (A+H)).rk)
  linarith only [h, h']

private theorem edgeRow [Nontrivial J] (d : D.Closed) (laws : W.Laws D)
    (cover : W.Cover D) (L : Pencil W D (t • v.sq) f g)
    (ha : D.Valid A) (hv : D.Ray v) (ht : D.Scalar t) (ht0 : 0 < t)
    (hc : 0 < c) (ha0 : a ≤ 0) (ha1 : 0 < a+t)
    (rank : ∀ s : ℝ, D.Scalar s → (W.X (A+s • v.sq)).rk = c * max (a+s) 0) :
    (W.X (A + t • v.sq)).rk + (W.X (A + t • v.sq)).rk ≤
      len ((g (A + t • v.sq)).im ⊔ (f (A + t • v.sq)).im) := by
  have B : Growth W D v (A + t • v.sq) (a+t) c := by
    refine ⟨L.step ha, hv, ha1, hc, ?_⟩
    intro s hs hp
    rw [add_assoc, ← add_smul, rank _ (d.add ht hs), ← add_assoc, max_eq_left hp.le]
  rw [baseRank d B]
  by_contra! h
  let k := c * (a+t) + c * (a+t) - len ((g (A + t • v.sq)).im ⊔ (f (A + t • v.sq)).im)
  have hk : 0 < k := sub_pos.mpr h
  obtain ⟨s,hs1,hs2⟩ := exists_rat_btwn (lt_add_of_pos_right (-a) (div_pos hk hc))
  have hs := d.rat (RatReal.cast s)
  have hp : 0 < a + (s : ℝ) := by linarith
  have nz : (W.X (A + (s : ℝ) • v.sq)).full ≠ ⊥ := by
    intro e
    have he := Ob.rk_eq_zero.mpr e
    rw [rank _ hs, max_eq_left hp.le] at he
    exact (mul_pos hc hp).ne' he
  have cost := rowRaise d laws cover L B ha hs (by linarith) nz
  have r2 : (W.X (A + (s : ℝ) • v.sq + t • v.sq + t • v.sq)).rk =
      c * (a + ((s : ℝ) + t + t)) := by
    rw [add_assoc A, ← add_smul, add_assoc A, ← add_smul,
      rank _ (d.add (d.add hs ht) ht), max_eq_left (by linarith)]
  rw [r2, B.rank _ hs (by linarith), baseRank d B] at cost
  have small : c * (a + (s : ℝ)) < k := (lt_div_iff₀' hc).mp (by linarith)
  unfold k at small
  linarith only [cost, small]

private theorem growCase [Nontrivial J] (d : D.Closed) (laws : W.Laws D)
    (cover : W.Cover D) (L : Pencil W D (t • v.sq) f g)
    (ha : D.Valid A) (hv : D.Ray v) (ht : D.Scalar t) (ht0 : 0 < t)
    (hc : 0 ≤ c)
    (rank : ∀ s : ℝ, D.Scalar s → (W.X (A+s • v.sq)).rk = c * max (a+s) 0) :
    ((f A).pair (g A)).Mono ∧ Exact ((f A).pair (g A))
      ((-g (A+t • v.sq)).copair (f (A+t • v.sq))) := by
  have r0 : (W.X A).rk = c * max a 0 := by
    simpa only [zero_smul, add_zero] using rank 0 (d.rat RatReal.zero)
  have hb := L.step ha
  by_cases nz : (W.X A).full = ⊥
  · have hm : ((f A).pair (g A)).Mono := by
      apply Arr.mono_of_le
      rw [Arr.src_pair, (L.left ha).src, Ob.rk_eq_zero.mpr nz]
      exact Arr.len_nonneg _
    refine ⟨hm, finish (L.left ha) (L.right ha) (L.right hb) (L.left hb) (L.square ha) hm ?_⟩
    rw [Ob.rk_eq_zero.mpr nz, zero_add]
    rcases hc.eq_or_lt with h | h
    · rw [rank _ ht, ← h, zero_mul, zero_add]
      exact Cut.len_nonneg _
    rcases le_or_gt (a+t) 0 with h1 | h1
    · rw [rank _ ht, max_eq_right h1, mul_zero, zero_add]
      exact Cut.len_nonneg _
    have h0 : a ≤ 0 := by
      by_contra! hp
      rw [max_eq_left hp.le] at r0
      exact (mul_pos h hp).ne' (r0.symm.trans (Ob.rk_eq_zero.mpr nz))
    exact edgeRow d laws cover L ha hv ht ht0 h h0 h1 rank
  have hn : c * max a 0 ≠ 0 := fun e => nz (Ob.rk_eq_zero.mp (r0.trans e))
  have cp : 0 < c := lt_of_le_of_ne hc (fun e => hn (by rw [← e, zero_mul]))
  have ap : 0 < a := by
    by_contra! h
    exact hn (by rw [max_eq_right h, mul_zero])
  have R : Growth W D v A a c :=
    ⟨ha, hv, ap, cp, fun s hs hp => (rank s hs).trans (by rw [max_eq_left hp.le])⟩
  have hm := (growMono d laws cover L R ht ht0).pair_left (g A)
  refine ⟨hm, finish (L.left ha) (L.right ha) (L.right hb) (L.left hb) (L.square ha) hm ?_⟩
  have B := shiftGrowth d R ht (add_pos ap ht0)
  rw [L.cover ha nz, Ob.len_full, B.rank t ht (by linarith), baseRank d B, baseRank d R]
  linarith

private theorem solveLine [Nontrivial J] (reg : W.Regular D (Length.loc C))
    (d : D.Closed) (laws : W.Laws D) (cover : W.Cover D)
    (L : Pencil W D H f g) (ha : D.Valid A)
    (steps : H ≠ 0 → ∃ v t, D.Ray v ∧ D.Scalar t ∧ 0 < t ∧ H = t • v.sq) :
    ((f A).pair (g A)).Mono ∧ Exact ((f A).pair (g A))
      ((-g (A+H)).copair (f (A+H))) := by
  by_cases hz : H = 0
  · subst H
    exact flatCase L (fun B => B = A) rfl (by rintro _ rfl; exact ha)
      (by intro B h; simpa using h) (by intro B h; simpa using h)
      (by rintro _ rfl; rfl)
  obtain ⟨v,t,hv,ht,hp,rfl⟩ := steps hz
  rcases reg.shape ha hv with ⟨a,c,hc,r⟩ | r
  · exact growCase d laws cover L ha hv ht hp hc r
  · let Q := fun B : HMat ℕ => ∃ s : ℝ, D.Scalar s ∧ B = A + s • v.sq
    refine flatCase L Q ⟨0, d.rat RatReal.zero, by simp⟩ ?_ ?_ ?_ ?_
    · rintro _ ⟨s,hs,rfl⟩
      exact d.step' ha hv hs
    · rintro _ ⟨s,hs,rfl⟩
      exact ⟨s + -t, d.add hs (d.neg ht), by rw [add_smul, neg_smul, sub_eq_add_neg, add_assoc]⟩
    · rintro _ ⟨s,hs,rfl⟩
      exact ⟨s+t, d.add hs ht, by rw [add_smul, add_assoc]⟩
    · rintro _ ⟨s,hs,rfl⟩
      exact r s hs

end VmarkLine

theorem Conjectures.Bsd.ClosureVmarkRayMarklex : (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] [C.Ranked] {J : Type} [Nontrivial J] {W : Conjectures.Bsd.SeedC04.WallRep C J} {D : Conjectures.Bsd.SeedC04.WallDom} {P : Conjectures.Bsd.SeedC03.HMat ℕ → Prop}, W.Regular D (Conjectures.Bsd.SeedC03.Sheet.Length.loc C) → D.Closed → W.Laws D → W.Cover D → D.MarkClosed P → D.MarkSteps P → ∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] {m : Conjectures.Bsd.TowerUnified.MarkMap T C}, Conjectures.Bsd.TowerUnified.MarkLaws W D P m → Conjectures.Bsd.TowerUnified.MarkCover W D P m → ∀ {A H : Conjectures.Bsd.SeedC03.HMat ℕ} {x y : T.A}, D.Valid A → P H → H.Step → Conjectures.Bsd.TowerUnified.towerPencil T H x y → ((m H A x).pair (m H A y)).Mono ∧ Conjectures.Bsd.SeedC03.Sheet.Exact ((m H A x).pair (m H A y)) ((-m H (A + H) y).copair (m H (A + H) x))) := by
  intro C _ _ J _ W D P reg d laws cover mc ms T _ m ml mv A H x y ha ph sh xy
  refine VmarkLine.solveLine (f := fun B => m H B x) (g := fun B => m H B y)
    reg d laws cover ?_ ha (ms ph sh)
  refine ⟨fun h => mc.valid h ph, fun h => ml.on h ph xy.1,
    fun h => ml.on h ph xy.2.1, ?_, fun h => mv h ph sh xy,
    fun h p => ml.comm h ph xy.1 p, fun h p => ml.comm h ph xy.2.1 p⟩
  intro B h
  exact (ml.mul h ph ph xy.1 xy.2.1).symm.trans
    ((congrArg (m (H+H) B) (mul_comm y x)).trans (ml.mul h ph ph xy.2.1 xy.1))
