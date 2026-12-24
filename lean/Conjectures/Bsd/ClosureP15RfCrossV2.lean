import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

open Conjectures.Bsd.SeedC03 (Sheet Coh)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (Box Band GoodSet)
open Conjectures.Bsd.SeedC07 (logPrime)
open Filter

namespace RfCrossV2

section

variable {C D : Sheet} {X Y Z : C.Ob} {f g : C.Arr}

private def HasSection (f : C.Arr) (X Y : C.Ob) : Prop :=
  ∃ i : C.Arr, i.On Y X ∧ f.comp i = Y.id

private theorem sectionEpi (hf : f.On X Y) (s : HasSection f X Y) : f.Epi := by
  obtain ⟨i, _, e⟩ := s
  exact Arr.epi_of_right_inv (g := i) (e.trans (congrArg Ob.id hf.tgt.symm))

private theorem sectionComp (sf : HasSection f X Y) (sg : HasSection g Y Z)
    (_hg : g.On Y Z) : HasSection (g.comp f) X Z := by
  obtain ⟨i, hi, ei⟩ := sf
  obtain ⟨j, hj, ej⟩ := sg
  refine ⟨i.comp j, hi.comp hj, ?_⟩
  rw [Arr.comp_assoc, ← Arr.comp_assoc f, ei, Arr.id_comp hj.tgt, ej]

private theorem sectionMap (F : C.Map D) [F.Total] (hf : f.On X Y)
    (s : HasSection f X Y) : HasSection (F.arr f) (F.ob X) (F.ob Y) := by
  obtain ⟨i, hi, ei⟩ := s
  refine ⟨F.arr i, ⟨by rw [F.src_arr, hi.src], by rw [F.tgt_arr, hi.tgt]⟩, ?_⟩
  rw [← F.arr_compT f i (hi.tgt.trans hf.src.symm), ei, F.arr_idT]

-- The inverse has admissible graph, the image of the pair (f, id).
private theorem isoSection (hf : f.On X Y) (iso : f.Iso) : HasSection f X Y := by
  classical
  have ex (y : C.El) := iso.epi.surj (f.tgt.id_mem y)
  choose a ha ea using ex
  have uniq {x y : C.El} (hx : x ∈ f.src.full) (e : f x = f.tgt.id y) :
      a y = x := iso.mono.inj (ha y) hx ((ea y).trans e.symm)
  let i : C.El →+ C.El :=
    { toFun := a
      map_zero' := uniq f.src.full.zero_mem (by rw [map_zero, map_zero])
      map_add' := fun y z => uniq (f.src.full.add_mem (ha y) (ha z))
        (by rw [map_add, ea, ea, map_add]) }
  have left (x : C.El) : i (f x) = f.src.id x := by
    apply uniq (f.src.id_mem x)
    rw [Arr.apply_id (f := f) rfl, Arr.id_apply_apply (f := f) rfl]
  have right (y : C.El) : f (i y) = f.tgt.id y := ea y
  have good : i ∈ C.arrows f.tgt f.src := by
    apply C.graph_rule
    · intro y
      change a (f.tgt.id y) = a y
      exact uniq (ha y) ((ea y).trans (Ob.id_apply (f.tgt.id_mem y)).symm)
    · exact ha
    · have eq : (C.fiber f.tgt).map
          (C.inl f.tgt f.src + (C.inr f.tgt f.src).comp i) =
          (f.pair f.src.id).im.sg := by
        apply AddSubgroup.ext
        intro z
        change (∃ y ∈ f.tgt.full, f.tgt.zip f.src y (i y) = z) ↔
          z ∈ (f.pair f.src.id).im
        rw [Arr.mem_im]
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨i y, ha y, ?_⟩
          rw [Arr.pair_apply (f := f) (g := f.src.id) rfl, Ob.tgt_id,
            right, Ob.id_apply hy, Ob.id_apply (show i y ∈ f.src.full from ha y)]
        · rintro ⟨x, hx, rfl⟩
          exact ⟨f x, f.apply_mem x, by
            rw [left, Arr.pair_apply (f := f) (g := f.src.id) rfl, Ob.tgt_id]⟩
      rw [eq]
      exact (f.pair f.src.id).im.adm
  let j : C.Arr := ⟨f.tgt, f.src, i, good⟩
  have e : f.comp j = f.tgt.id := Arr.ext rfl rfl right
  exact ⟨j, ⟨hf.tgt, hf.src⟩, e.trans (congrArg Ob.id hf.tgt)⟩

private theorem mapMono (F : C.Map D) [F.Total] (iso : f.Iso) : (F.arr f).Mono := by
  obtain ⟨i, hi, e⟩ := isoSection f.on_self iso
  have ei : i.comp f = f.src.id := by
    refine iso.mono.cancel ?_ ?_ ?_
    · exact hi.tgt
    · rfl
    rw [← Arr.comp_assoc, e, Arr.id_comp (f := f) rfl, Arr.comp_id (f := f) rfl]
  apply Arr.mono_of_left_inv (g := F.arr i)
  rw [← F.arr_compT i f hi.src.symm, ei, F.arr_idT, F.src_arr]

private theorem factorSection (hf : f.On X Y) (hg : g.On X Z) (s : HasSection f X Y)
    (k : f.ker ≤ g.ker) : ∃ m : C.Arr, m.On Y Z ∧ m.comp f = g := by
  obtain ⟨i, hi, e⟩ := s
  refine ⟨g.comp i, hg.comp hi, Arr.ext (hf.src.trans hg.src.symm) rfl ?_⟩
  intro x
  have hi' : i (f x) ∈ f.src.full := by
    rw [hf.src]
    exact hi.apply_mem _
  have hk : i (f x) - f.src.id x ∈ f.ker := by
    refine Arr.mem_ker.mpr ⟨f.src.full.sub_mem hi' (f.src.id_mem x), ?_⟩
    rw [map_sub, ← Arr.comp_apply f i, e, Arr.id_apply_apply hf.tgt,
      Arr.apply_id (f := f) rfl, sub_self]
  have he := (Arr.mem_ker.mp (k hk)).2
  rw [map_sub, Arr.apply_id (f := g) (hg.src.trans hf.src.symm)] at he
  exact sub_eq_zero.mp he

-- Extend the given box to a period by appending bands on the right.
private theorem partition (B : Box) (n : ℕ) (b : ℝ) (hb : B.hi ≤ b)
    (hn : b - B.hi ≤ (n : ℝ) * 0.54) :
    ∃ ι : Type, Finite ι ∧ ∃ U : ι → Box, (∀ i, (U i).h = B.h) ∧
      Band.Partition B.lo b (fun i => (U i).band) ∧ ∃ i, U i = B := by
  induction n generalizing b with
  | zero =>
    have he : b = B.hi := by norm_num at hn; linarith
    subst b
    refine ⟨Unit, inferInstance, fun _ => B, fun _ => rfl, ⟨?_, ?_⟩, (), rfl⟩
    · intro i j hij
      exact (hij (Subsingleton.elim _ _)).elim
    · change (⋃ _ : Unit, B.band.oc) = B.band.oc
      apply Set.ext
      intro t
      constructor
      · intro ht
        obtain ⟨_, hmem⟩ := Set.mem_iUnion.mp ht
        exact hmem
      · intro ht
        exact Set.mem_iUnion.mpr ⟨(), ht⟩
  | succ n ih =>
    by_cases h : b - B.hi ≤ (n : ℝ) * 0.54
    · exact ih b hb h
    push_cast at hn
    let c := max B.hi (b - 0.54)
    have hc : c < b := max_lt (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have cs : b - c ≤ 0.54 := by linarith [show b - 0.54 ≤ c from le_max_right _ _]
    have cn : c - B.hi ≤ (n : ℝ) * 0.54 := by
      apply sub_le_iff_le_add.mpr
      exact max_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    obtain ⟨ι, fi, U, ht, part, j, hj⟩ := ih c (le_max_left _ _) cn
    letI : Finite ι := fi
    let last : Box := ⟨⟨c, b, hc, cs⟩, B.h, B.h_nonneg⟩
    let V : Option ι → Box := fun i => Option.elim i last U
    have top (i : ι) : (U i).hi ≤ c := by
      have hm : (U i).hi ∈ ⋃ k, (U k).band.oc :=
        Set.mem_iUnion.mpr ⟨i, (U i).band.hi_mem_oc⟩
      rw [part.union_oc] at hm
      exact hm.2
    refine ⟨Option ι, inferInstance, V, ?_, ⟨?_, ?_⟩, some j, hj⟩
    · rintro (_ | i)
      · rfl
      · exact ht i
    · rintro (_ | i) (_ | j) hne
      · exact (hne rfl).elim
      · exact Or.inr (top j)
      · exact Or.inl (top i)
      · exact part.disj (fun e => hne (congrArg some e))
    · ext t
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨(_ | i), hmem⟩
        · change c < t ∧ t ≤ b at hmem
          exact ⟨lt_trans (B.lo_lt_hi.trans_le (le_max_left _ _)) hmem.1, hmem.2⟩
        · have hm : t ∈ ⋃ k, (U k).band.oc := Set.mem_iUnion.mpr ⟨i, hmem⟩
          rw [part.union_oc] at hm
          exact ⟨hm.1, hm.2.trans hc.le⟩
      · intro hm
        by_cases htc : t ≤ c
        · have hu : t ∈ Set.Ioc B.lo c := ⟨hm.1, htc⟩
          rw [← part.union_oc] at hu
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
          exact ⟨some i, hi⟩
        · exact ⟨none, show c < t ∧ t ≤ b from ⟨lt_of_not_ge htc, hm.2⟩⟩

private theorem projectLift {ι : Type} [Finite ι] (s : C.Stack ι) (a : ι → C.Arr)
    (ha : ∀ i, (a i).On X (s.part i)) (i : ι) :
    (s.pr i).comp (s.lift X a) = a i := by
  classical
  letI := Fintype.ofFinite ι
  refine Arr.ext (ha i).src.symm ((s.pr_on i).tgt.trans (ha i).tgt.symm) ?_
  intro x
  rw [Arr.comp_apply, Stack.lift, Ob.sumAll_apply (X := X) (Y := s.total)
    (f := fun j => (s.inc j).comp (a j)) (fun j => (s.inc_on j).comp (ha j)), map_sum, Finset.sum_eq_single i]
  · rw [Arr.comp_apply, ← Arr.comp_apply (s.pr i) (s.inc i), s.pr_inc,
      Arr.id_apply_apply (ha i).tgt]
  · intro j _ hji
    rw [Arr.comp_apply, ← Arr.comp_apply (s.pr i) (s.inc j), s.pr_inc_ne hji.symm]
    rfl
  · simp

-- On the upper tail evaluation is split epic. A second prime identifies
-- earlier slots with later ones, so the tail factorization extends uniquely.
private theorem extendCross
    (S : Box → ℝ → C.Ob) (T : ℝ → C.Ob)
    (E : Box → ℝ → C.Arr) (R : Box → Nat.Primes → ℝ → ℝ → C.Arr)
    (L : Nat.Primes → ℝ → ℝ → C.Arr)
    (eo : ∀ I u, (E I u).On (T u) (S I u))
    (ro : ∀ I r u v, (R I r u v).On (S I u) (S I v))
    (nat : ∀ I r u v, (R I r u v).comp (E I u) = (E I v).comp (L r u v))
    (q : Nat.Primes)
    (iso : ∀ I u v, u ≤ v → (R I q u v).Iso)
    (chain : ∀ I u v w, u ≤ v → v ≤ w →
      (R I q v w).comp (R I q u v) = R I q u w)
    (square : ∀ I r u v a b, v - u = b - a →
      (R I q v b).comp (R I r u v) = (R I r a b).comp (R I q u a))
    (B A : Box)
    (tail : ∀ᶠ u in atTop, HasSection (E B u) (T u) (S B u) ∧
      (E B u).ker ≤ (E A u).ker) :
    ∃ m : ℝ → C.Arr, (∀ u, (m u).On (S B u) (S A u)) ∧
      (∀ u, (m u).comp (E B u) = E A u) ∧
      ∀ r u v, (m v).comp (R B r u v) = (R A r u v).comp (m u) := by
  obtain ⟨t, ht⟩ := eventually_atTop.1 tail
  have high (u : ℝ) (hu : t ≤ u) :=
    factorSection (eo B u) (eo A u) (ht u hu).1 (ht u hu).2
  choose k ko ke using high
  have natural (r : Nat.Primes) (u v : ℝ) (hu : t ≤ u) (hv : t ≤ v) :
      (k v hv).comp (R B r u v) = (R A r u v).comp (k u hu) := by
    refine (sectionEpi (eo B u) (ht u hu).1).cancel ?_ ?_ ?_
    · exact (eo B u).tgt.trans (ro B r u v).src.symm
    · exact (eo B u).tgt.trans (ko u hu).src.symm
    rw [Arr.comp_assoc, nat, ← Arr.comp_assoc, ke, Arr.comp_assoc (R A r u v), ke, nat]
  have descend (u : ℝ) : ∃ m : C.Arr, m.On (S B u) (S A u) ∧
      ∀ v (hv : t ≤ v), u ≤ v → (R A q u v).comp m = (k v hv).comp (R B q u v) := by
    let a := max t u
    have ta : t ≤ a := le_max_left _ _
    have ua : u ≤ a := le_max_right _ _
    obtain ⟨i, hi, ei⟩ := isoSection (ro A q u a) (iso A u a ua)
    let m := i.comp ((k a ta).comp (R B q u a))
    have base : (R A q u a).comp m = (k a ta).comp (R B q u a) := by
      unfold m
      rw [← Arr.comp_assoc, ei, Arr.id_comp ((ko a ta).comp (ro B q u a)).tgt]
    refine ⟨m, hi.comp ((ko a ta).comp (ro B q u a)), ?_⟩
    intro v hv uv
    have av : a ≤ v := max_le hv uv
    rw [← chain A u a v ua av, Arr.comp_assoc, base, ← Arr.comp_assoc,
      ← natural q a v ta hv, Arr.comp_assoc, chain B u a v ua av]
  choose m mo shift using descend
  refine ⟨m, mo, ?_, ?_⟩
  · intro u
    let v := max t u
    have tv : t ≤ v := le_max_left _ _
    have uv : u ≤ v := le_max_right _ _
    refine (iso A u v uv).mono.cancel ?_ ?_ ?_
    · exact (mo u).tgt.trans (ro A q u v).src.symm
    · exact (eo A u).tgt.trans (ro A q u v).src.symm
    rw [← Arr.comp_assoc, shift u v tv uv, Arr.comp_assoc, nat,
      ← Arr.comp_assoc, ke, nat]
  · intro r u v
    let s := max 0 (max (t - u) (t - v))
    have hs : 0 ≤ s := le_max_left _ _
    have tu : t ≤ u + s := by
      linarith [show t - u ≤ s from le_trans (le_max_left _ _) (le_max_right _ _)]
    have tv : t ≤ v + s := by
      linarith [show t - v ≤ s from le_trans (le_max_right _ _) (le_max_right _ _)]
    have uu : u ≤ u + s := le_add_of_nonneg_right hs
    have vv : v ≤ v + s := le_add_of_nonneg_right hs
    have eq : v - u = v + s - (u + s) := by ring
    refine (iso A v (v+s) vv).mono.cancel ?_ ?_ ?_
    · exact (mo v).tgt.trans (ro A q v (v+s)).src.symm
    · exact (ro A r u v).tgt.trans (ro A q v (v+s)).src.symm
    rw [← Arr.comp_assoc, shift v _ tv vv, Arr.comp_assoc, square B r u v _ _ eq,
      ← Arr.comp_assoc, natural r _ _ tu tv, Arr.comp_assoc, ← shift u _ tu uu,
      ← Arr.comp_assoc (R A q v (v+s)), square A r u v _ _ eq, Arr.comp_assoc]

end

variable {W V : Coh} [W.Here] [V.Here]
  {P : GoodSet} {Y : W.C.RF} {p q : Nat.Primes} {d : ℝ} {B A : Box}

private theorem reduceOn (v : W.Place) (d : ℝ) {a : W.C.Arr} {U Z : W.C.Ob}
    (ha : a.On U Z) : (v.redArr d a).On (v.red d U) (v.red d Z) := by
  unfold Coh.Place.redArr Coh.Place.red
  constructor
  · rw [Tensor.src_mul, Ob.src_id, ha.src]
  · rw [Tensor.tgt_mul, Ob.tgt_id, ha.tgt]

private theorem reduceComp (v : W.Place) (d : ℝ) {a b : W.C.Arr}
    (e : b.tgt = a.src) :
    (v.redArr d a).comp (v.redArr d b) = v.redArr d (a.comp b) := by
  unfold Coh.Place.redArr
  rw [← Tensor.comp_mul_comp (show (v.tape d).id.tgt = (v.tape d).id.src from rfl) e,
    show (v.tape d).id.comp (v.tape d).id = (v.tape d).id from
      Arr.id_comp (f := (v.tape d).id) (show (v.tape d).id.tgt = v.tape d from rfl)]

private theorem evalOn (h : Y.WeakRF P) (p : Nat.Primes) (d : ℝ) (I : Box) (w : ℝ) :
    ((W.place p).redArr d (Y.eval I w)).On ((W.place p).red d (Y.T w))
      ((W.place p).red d (Y.S I w)) :=
  reduceOn _ _ (h.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.eval I w)

private theorem radOn (h : Y.WeakRF P) (p : Nat.Primes) (d : ℝ) (I : Box)
    (r : Nat.Primes) (u v : ℝ) :
    ((W.place p).redArr d ((Y.slot I).rad r u v)).On
      ((W.place p).red d (Y.S I u)) ((W.place p).red d (Y.S I v)) :=
  reduceOn _ _ ((h.slot_laws I).valid.rad r u v)

private theorem evalNat (h : Y.WeakRF P) (p : Nat.Primes) (d : ℝ) (I : Box)
    (r : Nat.Primes) (u v : ℝ) :
    ((W.place p).redArr d ((Y.slot I).rad r u v)).comp ((W.place p).redArr d (Y.eval I u)) =
    ((W.place p).redArr d (Y.eval I v)).comp ((W.place p).redArr d (Y.tape.rad r u v)) := by
  have laws := h.toSharpRF.toPeriodRF.toBaseRF.toRFLaws
  have e1 := (laws.valid.eval I u).tgt.trans ((laws.slot_laws I).valid.rad r u v).src.symm
  have e2 := (laws.tape_laws.valid.rad r u v).tgt.trans (laws.valid.eval I v).src.symm
  rw [reduceComp _ _ e1, reduceComp _ _ e2, (laws.eval_hom I).rad r u v]

private theorem periodSection (h : Y.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d) (B : Box) :
    HasSection ((W.place p).redArr d (Y.eval B (B.h * logPrime p)))
      ((W.place p).red d (Y.T (B.h * logPrime p)))
      ((W.place p).red d (Y.S B (B.h * logPrime p))) := by
  have hb : B.hi ≤ B.lo + logPrime p := by
    have he : B.hi - B.lo < logPrime p := B.band.ell_lt_logPrime p
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((B.lo + logPrime p - B.hi) / 0.54)
  obtain ⟨ι, fi, U, thick, part, i, hi⟩ := partition B n _ hb
    ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.54)).mp hn).le
  letI : Finite ι := fi
  have per : Box.Period p B.h U := ⟨⟨B.lo, part⟩, thick⟩
  let t := B.h * logPrime p
  let s := Y.slots U t
  let v := W.place p
  have sj := isoSection (reduceOn v d (Y.joint_on U t)) (h.period hp per d hd)
  have sp : HasSection (v.redArr d (s.pr i)) (v.red d s.total) (v.red d (s.part i)) := by
    refine ⟨v.redArr d (s.inc i), reduceOn v d (s.inc_on i), ?_⟩
    rw [reduceComp _ _ ((s.inc_on i).tgt.trans (s.pr_on i).src.symm), s.pr_inc]
    exact (Tensor.id_mul (v.tape d) (s.part i)).symm
  have e : (s.pr i).comp (Y.joint U t) = Y.eval B t := by
    have valid := h.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid
    exact (projectLift s (fun j => Y.eval (U j) t) (X := Y.T t)
      (fun j => valid.eval (U j) t) i).trans (congrArg (fun I => Y.eval I t) hi)
  have sec := sectionComp sj sp (reduceOn v d (s.pr_on i))
  rw [reduceComp _ _ ((Y.joint_on U t).tgt.trans (s.pr_on i).src.symm), e] at sec
  change HasSection (v.redArr d (Y.eval B t)) (v.red d (Y.T t)) (v.red d (Y.S (U i) t)) at sec
  rwa [hi] at sec

private theorem lateSection (h : Y.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    (hq : q ∈ P) (hne : p ≠ q) (B : Box) :
    ∀ᶠ w in atTop, HasSection ((W.place p).redArr d (Y.eval B w))
      ((W.place p).red d (Y.T w)) ((W.place p).red d (Y.S B w)) := by
  let t := B.h * logPrime p
  refine (eventually_ge_atTop t).mono ?_
  intro w hw
  have ro := radOn h p d B q t w
  have sr := isoSection ro (h.other B hp hq hne hw d hd)
  have sec := sectionComp (periodSection h hp hd B) sr ro
  rw [evalNat h p d B q t w] at sec
  obtain ⟨i, hi, ei⟩ := sec
  have lo := reduceOn (W.place p) d (h.tape_laws.valid.rad q t w)
  exact ⟨((W.place p).redArr d (Y.tape.rad q t w)).comp i, lo.comp hi, ei⟩

private theorem lateKer (h : Y.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    (x : Box.Cross p d B A) :
    ∀ᶠ w in atTop, ((W.place p).redArr d (Y.eval B w)).ker ≤
      ((W.place p).redArr d (Y.eval A w)).ker := by
  have sub {I : Box} (le : I ≤ B) (w : ℝ) :
      ((W.place p).redArr d (Y.eval B w)).ker ≤
        ((W.place p).redArr d (Y.eval I w)).ker := by
    have valid := h.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid
    have mid := (valid.eval B w).tgt.trans (valid.res B I w).src.symm
    have k := Arr.ker_le_ker_comp ((W.place p).redArr d (Y.res B I w))
      ((W.place p).redArr d (Y.eval B w))
    rwa [reduceComp _ _ mid, h.res_eval le w] at k
  rcases x.factor with le | ⟨I, le, al⟩
  · exact Eventually.of_forall (sub le)
  · exact (h.crossing hp hd al).mono fun w hw => (sub le w).trans hw

private theorem existsCross (h : Y.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    (x : Box.Cross p d B A) : ∃ m, Y.IsCross p d B A m := by
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  let v := W.place p
  have chain (I : Box) (u a b : ℝ) (ha : u ≤ a) (hb : a ≤ b) :
      (v.redArr d ((Y.slot I).rad q a b)).comp (v.redArr d ((Y.slot I).rad q u a)) =
        v.redArr d ((Y.slot I).rad q u b) := by
    have l := h.slot_laws I
    rw [reduceComp _ _ ((l.valid.rad q u a).tgt.trans (l.valid.rad q a b).src.symm),
      l.rad_comp q ha hb]
  have square (I : Box) (r : Nat.Primes) (u w a b : ℝ) (e : w - u = b - a) :
      (v.redArr d ((Y.slot I).rad q w b)).comp (v.redArr d ((Y.slot I).rad r u w)) =
      (v.redArr d ((Y.slot I).rad r a b)).comp (v.redArr d ((Y.slot I).rad q u a)) := by
    have l := h.slot_laws I
    rw [reduceComp _ _ ((l.valid.rad r u w).tgt.trans (l.valid.rad q w b).src.symm),
      reduceComp _ _ ((l.valid.rad q u a).tgt.trans (l.valid.rad r a b).src.symm),
      l.rad_comm r q e]
  obtain ⟨m, mo, me, mr⟩ := extendCross (C := W.C)
    (fun I w => v.red d (Y.S I w)) (fun w => v.red d (Y.T w))
    (fun I w => v.redArr d (Y.eval I w))
    (fun I r u w => v.redArr d ((Y.slot I).rad r u w))
    (fun r u w => v.redArr d (Y.tape.rad r u w))
    (evalOn h p d) (radOn h p d) (evalNat h p d) q
    (fun I _ _ hu => h.other I hp hq ne.symm hu d hd) chain square B A
    ((lateSection h hp hd hq ne.symm B).and (lateKer h hp hd x))
  exact ⟨m, mo, me, mr⟩

private theorem chosenCross (ex : ∃ m, Y.IsCross p d B A m) :
    Y.IsCross p d B A (Y.cross p d B A) := by
  unfold Table.cross
  rw [dif_pos ex]
  exact ex.choose_spec

variable {F : W.C.Map V.C} [F.Total] {z : ℝ}

private theorem transport (H : Coh.PreservesRF F z) (h : Y.WeakRF P)
    {m : ℝ → W.C.Arr} (hm : Y.IsCross p d B A m) :
    (F.table Y).IsCross p d B A (fun w => F.arr (m w)) := by
  constructor
  · intro w
    constructor
    · change (F.arr (m w)).src = (V.place p).red d (F.ob (Y.S B w))
      rw [F.src_arr, (hm.on w).src, H.red]
    · change (F.arr (m w)).tgt = (V.place p).red d (F.ob (Y.S A w))
      rw [F.tgt_arr, (hm.on w).tgt, H.red]
  · intro w
    have e := congrArg F.arr (hm.eval w)
    rw [F.arr_compT _ _ ((evalOn h p d B w).tgt.trans (hm.on w).src.symm),
      H.redArr, H.redArr] at e
    exact e
  · intro r u v
    have e := congrArg F.arr (hm.rad r u v)
    rw [F.arr_compT _ _ ((radOn h p d B r u v).tgt.trans (hm.on v).src.symm),
      F.arr_compT _ _ ((hm.on u).tgt.trans (radOn h p d A r u v).src.symm),
      H.redArr, H.redArr] at e
    exact e

private theorem uniqueMapped (H : Coh.PreservesRF F z) (h : Y.WeakRF P)
    (hp : p ∈ P) (hd : 0 ≤ d) {m n : ℝ → V.C.Arr}
    (hm : (F.table Y).IsCross p d B A m) (hn : (F.table Y).IsCross p d B A n)
    (w : ℝ) : m w = n w := by
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  obtain ⟨u, hu, sec⟩ := ((eventually_ge_atTop w).and (lateSection h hp hd hq ne.symm B)).exists
  have ep := sectionMap F (evalOn h p d B u) sec
  have onE : (F.arr ((W.place p).redArr d (Y.eval B u))).On
      (F.ob ((W.place p).red d (Y.T u))) (F.ob ((W.place p).red d (Y.S B u))) :=
    ⟨by rw [F.src_arr, (evalOn h p d B u).src], by rw [F.tgt_arr, (evalOn h p d B u).tgt]⟩
  have epi := sectionEpi onE ep
  rw [H.redArr] at epi
  have et : ((V.place p).redArr d (F.arr (Y.eval B u))).tgt =
      (V.place p).red d ((F.table Y).S B u) := by
    exact (congrArg Arr.tgt (H.redArr p d (Y.eval B u)).symm).trans
      (onE.tgt.trans (H.red p d (Y.S B u)))
  have eu : m u = n u := epi.cancel (et.trans (hm.on u).src.symm)
    (et.trans (hn.on u).src.symm) ((hm.eval u).trans (hn.eval u).symm)
  have mono := mapMono F (h.other A hp hq ne.symm hu d hd)
  rw [H.redArr] at mono
  have rs : ((V.place p).redArr d (F.arr ((Y.slot A).rad q w u))).src =
      (V.place p).red d ((F.table Y).S A w) := by
    change _ = (V.place p).red d (F.ob (Y.S A w))
    rw [← H.redArr, F.src_arr, (radOn h p d A q w u).src, H.red]
  refine mono.cancel ((hm.on w).tgt.trans rs.symm) ((hn.on w).tgt.trans rs.symm) ?_
  exact (hm.rad q w u).symm.trans ((congrArg
    (fun a : V.C.Arr => a.comp ((V.place p).redArr d (((F.table Y).slot B).rad q w u)))
      eu).trans (hn.rad q w u))

end RfCrossV2

theorem Conjectures.Bsd.ClosureP15RfCrossV2 : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here]
    {F : W.C.Map V.C} [F.Total] {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z)
    {P : Conjectures.Bsd.SeedC04.GoodSet} {Y : W.C.RF} {p : Nat.Primes} {d : ℝ}
    {B A : Conjectures.Bsd.SeedC04.Box}
    (h : Y.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d) (x : Conjectures.Bsd.SeedC04.Box.Cross p d B A) (w : ℝ), (F.table Y).cross p d B A w = F.arr (Y.cross p d B A w)) := by
  intro W V _ _ F _ z H P Y p d B A h hp hd x w
  have src := RfCrossV2.chosenCross (RfCrossV2.existsCross h hp hd x)
  have dst := RfCrossV2.transport H h src
  exact RfCrossV2.uniqueMapped H h hp hd
    (RfCrossV2.chosenCross (Y := F.table Y) (p := p) (d := d) (B := B) (A := A) ⟨_, dst⟩)
    dst w
