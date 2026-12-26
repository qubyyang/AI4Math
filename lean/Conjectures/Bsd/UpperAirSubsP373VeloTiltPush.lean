import Conjectures.Bsd.ClosureUpperAirSubsV1

open OAI.NumberTheory.RankCircuits.Velo

namespace Conjectures.Bsd.UpperAirSubsV1.Velo

variable {P : Type} [Lattice P] [Zero P] [Kit P]
variable {R : Frame P} {a b : ℝ → P} {x y z : P}

private lemma together (ha : R.Good a) (hb : R.Good b)
    (S : Frame P) (hS : R.rays ⊆ S.rays) :
    ∃ T : Frame P, S.rays ⊆ T.rays ∧ a ∈ T.rays ∧ b ∈ T.rays := by
  obtain ⟨U, hU, hu⟩ := ha S hS
  obtain ⟨T, hT, ht⟩ := hb U (hS.trans hU)
  exact ⟨T, hU.trans hT, hT hu, ht⟩

private lemma goodScale (ha : R.Good a) (s : ℝ) :
    R.Good (fun t => a (t * s)) := by
  intro S hS
  obtain ⟨T, hT, v, hv⟩ := ha S hS
  let _ := T.add
  let _ := T.mul
  refine ⟨T, hT, s • v, ?_⟩
  rw [← hv]
  funext t
  simp only [Frame.ray, mul_smul]

private lemma scaleCore (ha : R.Good a) (s : ℝ) : R.Core (a s) :=
  ⟨_, goodScale ha s, by simp⟩

private lemma scalePair (ha : R.Good a) (hz : R.Core z) (s : ℝ) :
    pair (a s) z = s * pair (a 1) z := by
  obtain ⟨c, hc, rfl⟩ := hz
  obtain ⟨T, _, ⟨v, hv⟩, w, hw⟩ := together ha hc R (Set.Subset.refl _)
  let _ := T.add
  let _ := T.mul
  rw [← hv, ← hw]
  simp only [Frame.ray, one_smul]
  exact T.flat.pair_smul s v w

private lemma oppositeMid (ha : R.Good a) : seg (a 1) (a (-1)) (1/2) = 0 := by
  obtain ⟨T, _, v, hv⟩ := ha R (Set.Subset.refl _)
  let _ := T.add
  let _ := T.mul
  rw [← hv]
  change seg (T.f ((1 : ℝ) • v)) (T.f ((-1 : ℝ) • v)) (1/2) = 0
  rw [one_smul, neg_one_smul, T.flat.seg_eq _ _ half,
    show (1 - (1/2 : ℝ)) • v + (1/2 : ℝ) • (-v) = 0 by module, T.flat.base]

private lemma segCore (hx : R.Core x) (hy : R.Core y) {t : ℝ} (ht : UnitSeg t) :
    R.Core (seg x y t) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨fun s => seg (c s) (d s) t, ?_, rfl⟩
  intro S hS
  obtain ⟨T, hT, ⟨v, hv⟩, w, hw⟩ := together hc hd S hS
  let _ := T.add
  let _ := T.mul
  refine ⟨T, hT, (1-t) • v + t • w, ?_⟩
  rw [← hv, ← hw]
  funext s
  change T.f (s • ((1-t) • v + t • w)) = seg (T.f (s • v)) (T.f (s • w)) t
  rw [T.flat.seg_eq _ _ ht]
  exact congrArg T.f (by module)

private lemma segPair (hx : R.Core x) (hy : R.Core y) (hz : R.Core z)
    {t : ℝ} (ht : UnitSeg t) :
    pair (seg x y t) z = (1-t) * pair x z + t * pair y z := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  obtain ⟨e, he, rfl⟩ := hz
  obtain ⟨S, hS, h₁, h₂⟩ := together hc hd R (Set.Subset.refl _)
  obtain ⟨T, hT, u, hu⟩ := he S hS
  obtain ⟨v, hv⟩ := hT h₁
  obtain ⟨w, hw⟩ := hT h₂
  let _ := T.add
  let _ := T.mul
  rw [← hv, ← hw, ← hu]
  simp only [Frame.ray, one_smul]
  rw [T.flat.seg_eq _ _ ht]
  exact T.flat.pair_chord v w u t

private lemma goodFold (ha : R.Good a) (hb : R.Good b) :
    R.Good (fun t => fold t (a t) (b t)) := by
  intro S hS
  obtain ⟨T, hT, ⟨v, hv⟩, w, hw⟩ := together ha hb S hS
  let _ := T.add
  let _ := T.mul
  let d := (1/2 : ℝ) • (v-w)
  let U : Frame P := {
    V := T.V × ℝ
    add := inferInstance
    mul := inferInstance
    f := band T.f d
    flat := T.flat.band_flat d }
  refine ⟨U, hT.trans ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    refine ⟨(u, (0 : ℝ)), ?_⟩
    funext t
    change band T.f d (t • (u, (0 : ℝ))) = T.f (t • u)
    rw [Prod.smul_mk, smul_zero, band_zero]
  · refine ⟨((1/2 : ℝ) • (v+w), (1 : ℝ)), ?_⟩
    rw [← hv, ← hw]
    funext t
    exact band_join T.f v w t

private lemma latticeCore (hx : R.Core x) (hy : R.Core y) :
    R.Core (x ⊔ y) ∧ R.Core (x ⊓ y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨⟨_, goodFold hc hd, by norm_num [fold]⟩, ?_⟩
  have h := scaleCore (goodFold (goodScale hc (-1)) (goodScale hd (-1))) (-1)
  norm_num [fold] at h
  exact h

private lemma shiftCore (R : Frame P) (s : ℝ) : R.Core (shift 0 s) := by
  have h : R.Good (shift 0) := by
    intro S _
    let _ := S.add
    let _ := S.mul
    let U : Frame P := {
      V := S.V × ℝ
      add := inferInstance
      mul := inferInstance
      f := fun p => shift (S.f p.1) p.2
      flat := S.flat.unit }
    refine ⟨U, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨(v, (0 : ℝ)), ?_⟩
      funext t
      change shift (S.f (t • v)) (t • (0 : ℝ)) = S.f (t • v)
      rw [smul_zero, shift_zero]
    · refine ⟨((0 : S.V), (1 : ℝ)), ?_⟩
      funext t
      change shift (S.f (t • (0 : S.V))) (t • (1 : ℝ)) = shift 0 t
      rw [smul_zero, S.flat.base, smul_eq_mul, mul_one]
  exact scaleCore h s

private lemma denseBoth {p q : P → Prop} (hp : R.Dense p) (hq : R.Dense q) :
    R.Dense (fun u => p u ∧ q u) := by
  intro u hu pu
  obtain ⟨v, hv, pv, vu, a₁⟩ := hp u hu pu
  obtain ⟨w, hw, pw, wv, a₂⟩ := hq v hv pv
  exact ⟨w, hw, pw, wv.trans vu, fun z hz pz zw =>
    ⟨a₁ z hz pz (zw.trans wv), a₂ z hz pz zw⟩⟩

private lemma denseMap {p q : P → Prop} (hp : R.Dense p)
    (h : ∀ u, R.Core u → 0 < u → p u → q u) : R.Dense q := by
  intro u hu pu
  obtain ⟨v, hv, pv, vu, a₁⟩ := hp u hu pu
  exact ⟨v, hv, pv, vu, fun z hz pz zv => h z hz pz (a₁ z hz pz zv)⟩

-- Half the positive part of x-y detects the region where x dominates y.
private lemma detector (hx : R.Core x) (hy : R.Core y) :
    ∃ d : P, R.Core d ∧ 0 ≤ d ∧
      ∀ u, R.Core u → 2 * pair d u = pair (x ⊔ y) u - pair y u := by
  have hc := (latticeCore hx hy).1
  obtain ⟨c, h, rfl⟩ := hy
  have hn := scaleCore h (-1)
  refine ⟨_, segCore hc hn half, ?_, ?_⟩
  · exact (oppositeMid h).symm.le.trans (seg_mono half le_sup_right le_rfl)
  · intro u hu
    rw [segPair hc hn hu half, scalePair h hu (-1)]
    ring

private lemma denseOrder (hx : R.Core x) (hy : R.Core y)
    (h : R.Dense (fun u => pair x u ≤ pair y u)) : x ≤ y := by
  obtain ⟨d, hd, pd, e⟩ := detector hx hy
  have hc := (latticeCore hx hy).1
  rcases pd.eq_or_lt with h0 | hpos
  · rw [← h0] at e
    have e₁ := e _ hc
    have e₂ := e _ hy
    rw [zero_pair, pair_self, pair_sym y] at e₁
    rw [zero_pair, pair_self] at e₂
    have he : x ⊔ y = y := by
      apply eq_of_D
      unfold pair at e₁ e₂
      linarith only [e₁, e₂]
    exact sup_eq_right.mp he
  · exfalso
    obtain ⟨u, hu, pu, ud, s⟩ := h d hd hpos
    have hu₁ := s u hu pu le_rfl
    have hu₂ := pair_diff_mono (show x ≤ x ⊔ y from le_sup_left) ud
    have ex := e x hx
    have ec := e _ hc
    rw [pair_sym d x, pair_sym y x] at ex
    rw [pair_sym d (x ⊔ y), pair_sym y (x ⊔ y)] at ec
    have ort := pair_orth_sup x y
    rw [pair_sym (x ⊔ y) x] at ex
    linarith only [hu₁, hu₂, ex, ec, ort, e u hu, pair_pos pu, pair_mono ud pu.le]

private lemma denseLattice (hx : R.Core x) (hy : R.Core y) :
    R.Dense (fun u => pair (x ⊔ y) u = max (pair x u) (pair y u) ∧
      pair (x ⊓ y) u = min (pair x u) (pair y u)) := by
  obtain ⟨d, hd, pd, e⟩ := detector hx hy
  obtain ⟨hc, hi⟩ := latticeCore hx hy
  have top : R.Dense (fun u => pair (x ⊔ y) u = max (pair x u) (pair y u)) := by
    intro u hu pu
    have hn : 0 ≤ d ⊓ u := le_inf pd pu.le
    rcases hn.eq_or_lt with he | he
    · refine ⟨u, hu, pu, le_rfl, ?_⟩
      intro v hv pv vu
      have dis : d ⊓ v = 0 := le_antisymm
        ((inf_le_inf_left d vu).trans he.ge) (le_inf pd pv.le)
      have ev := e v hv
      rw [pair_disjoint dis] at ev
      have eq : pair (x ⊔ y) v = pair y v := by linarith only [ev]
      exact eq.trans (max_eq_right ((pair_mono (show x ≤ x ⊔ y from le_sup_left) pv.le).trans eq.le)).symm
    · refine ⟨d ⊓ u, (latticeCore hd hu).2, he, inf_le_right, ?_⟩
      intro v _ pv hv
      have m := pair_diff_mono (show x ≤ x ⊔ y from le_sup_left) (hv.trans inf_le_left)
      have ex := e x hx
      have ec := e _ hc
      rw [pair_sym d x, pair_sym y x, pair_sym (x ⊔ y) x] at ex
      rw [pair_sym d (x ⊔ y), pair_sym y (x ⊔ y)] at ec
      have eq : pair (x ⊔ y) v = pair x v := by
        linarith only [m, ex, ec, pair_orth_sup x y,
          pair_mono (show x ≤ x ⊔ y from le_sup_left) pv.le]
      exact eq.trans (max_eq_left ((pair_mono (show y ≤ x ⊔ y from le_sup_right) pv.le).trans eq.le)).symm
  refine denseMap top ?_
  intro u hu _ h
  refine ⟨h, ?_⟩
  have mid := fold_seg x y half
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num, fold_self] at mid
  have q : pair (seg x y (1/2)) u = pair (seg (x ⊓ y) (x ⊔ y) (1/2)) u :=
    congrArg (fun v => pair v u) mid
  rw [segPair hx hy hu half, segPair hi hc hu half, h] at q
  linarith only [q, max_add_min (pair x u) (pair y u)]

variable {A : Plane P} {f g : Label}

private lemma readUnique (hx : A.Reads f x) (hy : A.Reads f y) : x = y := by
  have h := denseBoth hx.sample hy.sample
  apply le_antisymm
  · refine denseOrder hx.core hy.core (denseMap h ?_)
    rintro u _ _ ⟨e₁, e₂⟩
    exact (e₁.trans e₂.symm).le
  · refine denseOrder hy.core hx.core (denseMap h ?_)
    rintro u _ _ ⟨e₁, e₂⟩
    exact (e₂.trans e₁.symm).le

private lemma rendered (h : A.Reads f x) : A.render f = x := by
  have he : ∃ y, A.Reads f y := ⟨x, h⟩
  rw [Plane.render, dite_eq_left he]
  exact readUnique he.choose_spec h

private lemma readLattice (hx : A.Reads f x) (hy : A.Reads g y) :
    A.Reads (f ⊔ g) (x ⊔ y) ∧ A.Reads (f ⊓ g) (x ⊓ y) := by
  have h := denseBoth (denseLattice hx.core hy.core) (denseBoth hx.sample hy.sample)
  obtain ⟨hc, hi⟩ := latticeCore hx.core hy.core
  refine ⟨⟨hc, denseMap h ?_⟩, ⟨hi, denseMap h ?_⟩⟩
  · rintro u _ pu ⟨⟨e, _⟩, e₁, e₂⟩
    change pair (x ⊔ y) u = tr u * max (f (A.atom u)) (g (A.atom u))
    have ht := tr_mono pu.le
    rw [tr_zero] at ht
    rw [e, e₁, e₂, mul_max_of_nonneg _ _ ht]
  · rintro u _ pu ⟨⟨_, e⟩, e₁, e₂⟩
    change pair (x ⊓ y) u = tr u * min (f (A.atom u)) (g (A.atom u))
    have ht := tr_mono pu.le
    rw [tr_zero] at ht
    rw [e, e₁, e₂, mul_min_of_nonneg _ _ ht]

private lemma readSeg (hx : A.Reads f x) (hy : A.Reads g y) {t : ℝ} (ht : UnitSeg t) :
    A.Reads ((1-t) • f + t • g) (seg x y t) := by
  refine ⟨segCore hx.core hy.core ht, denseMap (denseBoth hx.sample hy.sample) ?_⟩
  rintro u hu _ ⟨e₁, e₂⟩
  rw [segPair hx.core hy.core hu ht, e₁, e₂]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma readScale (ha : A.frm.Good a) (h : A.Reads f (a 1)) (s : ℝ) :
    A.Reads (s • f) (a s) := by
  refine ⟨scaleCore ha s, denseMap h.sample ?_⟩
  intro u hu _ e
  rw [scalePair ha hu s, e]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma readScaled (hx : A.Reads f x) (s : ℝ) :
    A.Reads (s • f) (A.render (s • f)) ∧
      ∀ u, A.frm.Core u → pair (A.render (s • f)) u = s * pair x u := by
  obtain ⟨c, hc, rfl⟩ := hx.core
  have h := readScale hc hx s
  rw [rendered h]
  exact ⟨h, fun _ hu => scalePair hc hu s⟩

private lemma midLabel (f g : Label) :
    (2 : ℝ) • ((1-(1/2 : ℝ)) • f + (1/2 : ℝ) • g) = f + g := by
  funext u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma readAdd (hx : A.Reads f x) (hy : A.Reads g y) :
    A.Reads (f+g) (A.render (f+g)) ∧
      ∀ u, A.frm.Core u → pair (A.render (f+g)) u = pair x u + pair y u := by
  have h := readScaled (readSeg hx hy half) 2
  rw [midLabel] at h
  refine ⟨h.1, fun u hu => ?_⟩
  rw [h.2 u hu, segPair hx.core hy.core hu half]
  ring

private lemma constantRead (A : Plane P) (s : ℝ) :
    A.Reads (fun _ => s) (shift 0 s) := by
  refine ⟨shiftCore _ _, ?_⟩
  intro u hu pu
  refine ⟨u, hu, pu, le_rfl, ?_⟩
  intro v _ _ _
  rw [pair_shift, zero_pair, zero_add, mul_comm]

private lemma baseRead (A : Plane P) (v : Phase) (l : Label)
    (hl : ∀ u : P, l (A.atom u) = pair (A.base v) u / tr u) (t : ℝ) :
    A.Reads (t • l) (A.base (t • v)) := by
  have ha : A.frm.Good (fun s => A.base (s • v)) := by
    intro S hS
    exact ⟨S, Set.Subset.refl _, hS ⟨v, rfl⟩⟩
  refine readScale (A := A) (f := l) ha ?_ t
  refine ⟨scaleCore ha 1, ?_⟩
  intro u hu pu
  refine ⟨u, hu, pu, le_rfl, ?_⟩
  intro w _ pw _
  have hp := tr_strict pw
  rw [tr_zero] at hp
  change pair (A.base ((1 : ℝ) • v)) w = tr w * l (A.atom w)
  rw [one_smul, hl, mul_div_cancel₀ _ hp.ne']

private lemma xRead (A : Plane P) (t : ℝ) :
    A.Reads (t • (fun z : Phase => z.1)) (A.base (t, 0)) := by
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] using
    baseRead A (1, 0) (fun z => z.1) (fun _ => rfl) t

private lemma yRead (A : Plane P) (t : ℝ) :
    A.Reads (t • (fun z : Phase => z.2)) (A.base (0, t)) := by
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] using
    baseRead A (0, 1) (fun z => z.2) (fun _ => rfl) t

private lemma readSelf (h : A.Reads f x) : A.Reads f (A.render f) := by
  rw [rendered h]
  exact h

private lemma readsPL (A : Plane P) (hf : PL f) : A.Reads f (A.render f) := by
  induction hf with
  | aff a b c =>
    exact (readAdd (readAdd (xRead A a) (yRead A b)).1 (constantRead A c)).1
  | sup _ _ ih jh => exact readSelf (readLattice ih jh).1
  | inf _ _ ih jh => exact readSelf (readLattice ih jh).2

private lemma renderZero (A : Plane P) : A.render 0 = 0 :=
  (rendered (constantRead A 0)).trans (shift_zero _)

private lemma renderSeg (A : Plane P) (hf : PL f) (hg : PL g) {t : ℝ} (ht : UnitSeg t) :
    A.render ((1-t) • f + t • g) = seg (A.render f) (A.render g) t :=
  rendered (readSeg (readsPL A hf) (readsPL A hg) ht)

private lemma traceLinear (A : Plane P) : LL (fun f => tr (A.render f)) := by
  have ht (x : P) : pair x (shift 0 1) = tr x := by
    rw [pair_sym, pair_shift, zero_pair, zero_add, one_mul]
  constructor
  · intro f g hf hg
    change tr (A.render (f + g)) = tr (A.render f) + tr (A.render g)
    simpa only [ht] using
      (readAdd (readsPL A hf) (readsPL A hg)).2 _ (shiftCore A.frm 1)
  · intro f hf s
    change tr (A.render (s • f)) = s * tr (A.render f)
    simpa only [ht] using (readScaled (readsPL A hf) s).2 _ (shiftCore A.frm 1)

private lemma plNeg (hf : PL f) : PL (-f) := by
  induction hf with
  | aff a b c =>
    convert PL.aff (-a) (-b) (-c) using 1
    funext u
    simp only [Pi.neg_apply]
    ring
  | @sup f g _ _ ih jh =>
    change PL (-(f ⊔ g))
    rw [neg_sup]
    exact PL.inf ih jh
  | @inf f g _ _ ih jh =>
    change PL (-(f ⊓ g))
    rw [neg_inf]
    exact PL.sup ih jh

private lemma plScalePos (hf : PL f) {s : ℝ} (hs : 0 ≤ s) : PL (s • f) := by
  induction hf with
  | aff a b c =>
    convert PL.aff (s*a) (s*b) (s*c) using 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  | @sup f g _ _ ih jh =>
    change PL (fun z => s * max (f z) (g z))
    simp only [mul_max_of_nonneg _ _ hs]
    exact PL.sup ih jh
  | @inf f g _ _ ih jh =>
    change PL (fun z => s * min (f z) (g z))
    simp only [mul_min_of_nonneg _ _ hs]
    exact PL.inf ih jh

private lemma plScale (hf : PL f) (s : ℝ) : PL (s • f) := by
  rcases le_total 0 s with hs | hs
  · exact plScalePos hf hs
  · simpa only [neg_smul, neg_neg] using plNeg (plScalePos hf (neg_nonneg.mpr hs))

private lemma plAdd (hf : PL f) (hg : PL g) : PL (f + g) := by
  induction hf with
  | aff a b c =>
    induction hg with
    | aff d e k =>
      convert PL.aff (a+d) (b+e) (c+k) using 1
      funext u
      simp only [Pi.add_apply]
      ring
    | @sup g h _ _ ih jh =>
      change PL (fun z => (a*z.1+b*z.2+c) + max (g z) (h z))
      simp only [← max_add_add_left]
      exact PL.sup ih jh
    | @inf g h _ _ ih jh =>
      change PL (fun z => (a*z.1+b*z.2+c) + min (g z) (h z))
      simp only [← min_add_add_left]
      exact PL.inf ih jh
  | @sup f h _ _ ih jh =>
    change PL (fun z => max (f z) (h z) + g z)
    simp only [← max_add_add_right]
    exact PL.sup ih jh
  | @inf f h _ _ ih jh =>
    change PL (fun z => min (f z) (h z) + g z)
    simp only [← min_add_add_right]
    exact PL.inf ih jh

private lemma plX : PL (fun z => z.1) := by simpa using PL.aff 1 0 0
private lemma plY : PL (fun z => z.2) := by simpa using PL.aff 0 1 0
private lemma plConst (s : ℝ) : PL (fun _ => s) := by simpa using PL.aff 0 0 s

private lemma linearAdd {L : Label → ℝ} (h : LL L) (hf : PL f) (hg : PL g) :
    L (f+g) = L f + L g := h.add hf hg

private lemma linearScale {L : Label → ℝ} (h : LL L) (hf : PL f) (s : ℝ) :
    L (s • f) = s * L f := h.scale hf s

private lemma linearNeg {L : Label → ℝ} (h : LL L) (hf : PL f) :
    L (-f) = -L f := by
  simpa only [neg_one_smul, neg_one_mul] using linearScale h hf (-1)

private lemma syncSum {B : Label → ℝ}
    (twice : ∀ {u v : Label}, PL u → PL v →
      B ((2 : ℝ) • u) + B ((2 : ℝ) • v) ≤ 2 * B (u+v))
    (hf : PL f) (hg : PL g)
    (ef : ∀ s : ℝ, 0 ≤ B (s • f) + B (-(s • f)))
    (eg : ∀ s : ℝ, 0 ≤ B (s • g) + B (-(s • g))) (s : ℝ) :
    0 ≤ B (s • (f+g)) + B (-(s • (f+g))) := by
  have u := twice (plScale hf s) (plScale hg s)
  have v := twice (plNeg (plScale hf s)) (plNeg (plScale hg s))
  rw [smul_smul, smul_smul] at u
  rw [smul_neg, smul_neg, smul_smul, smul_smul, ← neg_add] at v
  rw [smul_add]
  linarith only [u, v, ef (2*s), eg (2*s)]

private lemma tiltLower (A : Plane P) (b : P → ℝ) (hb : Tilt b)
    (h₁ : ∀ t : ℝ, 0 ≤ b (A.base (t, 0)) + b (A.base (-t, 0)))
    (h₂ : ∀ t : ℝ, 0 ≤ b (A.base (0, t)) + b (A.base (0, -t)))
    (h₃ : ∀ t : ℝ, 0 ≤ b (shift 0 t) + b (shift 0 (-t)))
    (upper : ∀ {u : Label}, PL u → b (A.render u) + b (A.render (-u)) ≤ 0)
    (twice : ∀ {u v : Label}, PL u → PL v →
      b (A.render ((2 : ℝ) • u)) + b (A.render ((2 : ℝ) • v)) ≤ 2 * b (A.render (u+v)))
    (hf : PL f) : 0 ≤ b (A.render f) + b (A.render (-f)) := by
  let B : Label → ℝ := fun l => b (A.render l)
  change 0 ≤ B f + B (-f)
  have up {u : Label} (hu : PL u) : B u + B (-u) ≤ 0 := upper hu
  have modular {f g : Label} (hf : PL f) (hg : PL g) :
      B f + B g ≤ B (f ⊓ g) + B (f ⊔ g) := by
    have h := readLattice (readsPL A hf) (readsPL A hg)
    unfold B
    rw [rendered h.1, rendered h.2]
    exact hb.modular _ _
  have syncLattice {f g : Label} (hf : PL f) (hg : PL g)
      (ef : 0 ≤ B f + B (-f)) (eg : 0 ≤ B g + B (-g)) :
      0 ≤ B (f ⊔ g) + B (-(f ⊔ g)) ∧ 0 ≤ B (f ⊓ g) + B (-(f ⊓ g)) := by
    have hs : PL (f ⊔ g) := PL.sup hf hg
    have hi : PL (f ⊓ g) := PL.inf hf hg
    have h := modular (plNeg hf) (plNeg hg)
    rw [← neg_sup, ← neg_inf] at h
    constructor <;> linarith only [ef, eg, modular hf hg, h, up hs, up hi]
  induction hf with
  | aff a d c =>
    have ex (s : ℝ) :
        0 ≤ B (s • (a • (fun z : Phase => z.1))) + B (-(s • (a • (fun z : Phase => z.1)))) := by
      rw [smul_smul, ← neg_smul]
      unfold B
      rw [rendered (xRead A (s*a)), rendered (xRead A (-(s*a)))]
      exact h₁ _
    have ey (s : ℝ) :
        0 ≤ B (s • (d • (fun z : Phase => z.2))) + B (-(s • (d • (fun z : Phase => z.2)))) := by
      rw [smul_smul, ← neg_smul]
      unfold B
      rw [rendered (yRead A (s*d)), rendered (yRead A (-(s*d)))]
      exact h₂ _
    have ec (s : ℝ) :
        0 ≤ B (s • (fun _ : Phase => c)) + B (-(s • (fun _ : Phase => c))) := by
      change 0 ≤ b (A.render (fun _ => s*c)) + b (A.render (fun _ => -(s*c)))
      rw [rendered (constantRead A (s*c)), rendered (constantRead A (-(s*c)))]
      exact h₃ _
    have hx := plScale plX a
    have hy := plScale plY d
    have xy := syncSum (B := B) (fun h k => twice h k) hx hy ex ey
    have e := syncSum (B := B) (fun h k => twice h k) (plAdd hx hy) (plConst c) xy ec 1
    rw [one_smul] at e
    exact e
  | sup hf hg ih jh => exact (syncLattice hf hg ih jh).1
  | inf hf hg ih jh => exact (syncLattice hf hg ih jh).2

private lemma tiltActive (A : Plane P) (b : P → ℝ) (hb : Tilt b)
    (h₁ : ∀ t : ℝ, 0 ≤ b (A.base (t, 0)) + b (A.base (-t, 0)))
    (h₂ : ∀ t : ℝ, 0 ≤ b (A.base (0, t)) + b (A.base (0, -t)))
    (h₃ : ∀ t : ℝ, 0 ≤ b (shift 0 t) + b (shift 0 (-t))) : A.Active b := by
  let B : Label → ℝ := fun l => b (A.render l)
  have bz : B 0 = 0 := by simp only [B, renderZero, hb.zero]
  have conc {f g : Label} (hf : PL f) (hg : PL g) {t : ℝ} (ht : UnitSeg t) :
      (1-t)*B f + t*B g ≤ B ((1-t) • f + t • g) := by
    unfold B
    rw [renderSeg A hf hg ht]
    exact hb.conc _ _ ht
  have upper {f : Label} (hf : PL f) : B f + B (-f) ≤ 0 := by
    have h := conc hf (plNeg hf) half
    rw [show (1-(1/2 : ℝ)) • f + (1/2 : ℝ) • (-f) = 0 by module, bz] at h
    linarith only [h]
  have twice {f g : Label} (hf : PL f) (hg : PL g) :
      B ((2 : ℝ) • f) + B ((2 : ℝ) • g) ≤ 2 * B (f+g) := by
    have h := conc (plScale hf 2) (plScale hg 2) half
    rw [show (1-(1/2 : ℝ)) • ((2 : ℝ) • f) + (1/2 : ℝ) • ((2 : ℝ) • g) =
      f + g by module] at h
    linarith only [h]
  have lower {u : Label} (hu : PL u) : 0 ≤ B u + B (-u) :=
    tiltLower A b hb h₁ h₂ h₃ (fun h => upper h) (fun h k => twice h k) hu
  have scale {f : Label} (hf : PL f) (s : ℝ) : B (s • f) = s * B f := by
    have h₀ : B ((0 : ℝ) • f) = 0 := by rw [zero_smul, bz]
    have hc (u v t : ℝ) (ht : UnitSeg t) :
        (1-t) * B (u • f) + t * B (v • f) ≤ B (((1-t)*u+t*v) • f) := by
      rw [add_smul, mul_smul, mul_smul]
      exact conc (plScale hf u) (plScale hf v) ht
    have hs (u : ℝ) : 0 ≤ B (u • f) + B ((-u) • f) := by
      rw [neg_smul]
      exact lower (plScale hf u)
    have h : B (s • f) = s * B ((1 : ℝ) • f) :=
      ray_linear (f := fun r => B (r • f)) h₀ hc hs s
    rwa [one_smul] at h
  have addLe {f g : Label} (hf : PL f) (hg : PL g) : B f + B g ≤ B (f+g) := by
    have h := twice hf hg
    rw [scale hf, scale hg] at h
    linarith only [h]
  change LL B
  constructor
  · intro f g hf hg
    change B (f+g) = B f + B g
    have h := addLe (plNeg hf) (plNeg hg)
    rw [← neg_add] at h
    linarith only [h, lower hf, lower hg, upper (plAdd hf hg), addLe hf hg]
  · intro f hf s
    exact scale hf s

private lemma tiltDominated (A : Plane P) (b : P → ℝ) (hb : Tilt b)
    (L : Label → ℝ) (hl : LL L) (h : ∀ f, PL f → L f ≤ b (A.render f))
    (f : Label) (hf : PL f) : b (A.render f) = L f := by
  have e := hb.conc (A.render f) (A.render (-f)) half
  rw [← renderSeg A hf (plNeg hf) half,
    show (1-(1/2 : ℝ)) • f + (1/2 : ℝ) • (-f) = 0 by module, renderZero, hb.zero] at e
  have hn := h _ (plNeg hf)
  rw [linearNeg hl hf] at hn
  linarith only [e, hn, h f hf]

variable {T : P → P} {K : ℝ} {p : P → ℝ}

private lemma pushMid (h : Push p T K) (hm : seg y z (1/2) = x)
    (hp : p y + p z = 2 * p x) :
    D (T x) y = D x y + K + 2 * (p x - p y) := by
  have h₁ := cat y z (T x) half
  rw [hm, D_sym x (T x), h.fixed, D_sym y (T x), D_sym z (T x)] at h₁
  have h₂ := cat y z y half
  rw [hm, D_self, D_sym z y] at h₂
  have h₃ := cat y z z half
  rw [hm, D_self] at h₃
  exact le_antisymm (h.upper x y) (by linarith only [hp, h₁, h₂, h₃, h.upper x z])

private lemma pushCross (A : Plane P) (h : Push p T K) (ha : A.Active p)
    (hf : PL f) (hg : PL g) :
    D (T (A.render f)) (A.render g) =
      D (A.render f) (A.render g) + K + 2 * (p (A.render f) - p (A.render g)) := by
  have hz := plAdd (plScale hf 2) (plNeg hg)
  apply pushMid (z := A.render ((2 : ℝ) • f + -g)) h
  · rw [← renderSeg A hg hz half]
    congr 1
    module
  · let L := fun u => p (A.render u)
    have hl : LL L := ha
    change L g + L ((2 : ℝ) • f + -g) = 2 * L f
    rw [linearAdd hl (plScale hf 2) (plNeg hg), linearScale hl hf, linearNeg hl hg]
    ring

private lemma pushIso (A : Plane P) (h : Push p T K) (ha : A.Active p)
    (hf : PL f) (hg : PL g) :
    D (T (A.render f)) (T (A.render g)) = D (A.render f) (A.render g) := by
  refine le_antisymm (h.bound _ _) ?_
  have q := D_quad (T (A.render f)) (A.render g) (T (A.render g)) (A.render f)
  rw [pushCross A h ha hf hg, pushCross A h ha hg hf, h.fixed,
    D_sym (A.render g) (T (A.render g)), h.fixed, D_sym (A.render g) (A.render f)] at q
  linarith only [q]

private lemma orderedDist (hxy : x ≤ y) (hyz : y ≤ z) :
    D x y + D y z ≤ D x z := by
  have h := sorting x y z y
  rw [inf_eq_left.mpr hxy, inf_eq_right.mpr hyz, sup_eq_right.mpr hxy,
    sup_eq_left.mpr hyz, D_self, add_zero] at h
  exact h

private lemma shrinkLattice (h : Shrinks T) (e : D (T x) (T y) = D x y) :
    T (x ⊔ y) = T x ⊔ T y ∧ T (x ⊓ y) = T x ⊓ T y := by
  constructor
  · have a : T x ⊔ T y ≤ T (x ⊔ y) := sup_le (h.mono le_sup_left) (h.mono le_sup_right)
    have u := orderedDist (show T x ≤ T x ⊔ T y from le_sup_left) a
    have v := orderedDist (show T y ≤ T x ⊔ T y from le_sup_right) a
    rw [D_sym (T y) (T x ⊔ T y), D_sym (T y) (T (x ⊔ y))] at v
    symm
    apply eq_of_D
    linarith only [u, v, h.bound x (x ⊔ y), h.bound (x ⊔ y) y,
      D_top (T x) (T y), D_top x y, e]
  · have a : T (x ⊓ y) ≤ T x ⊓ T y := le_inf (h.mono inf_le_left) (h.mono inf_le_right)
    have u := orderedDist a (show T x ⊓ T y ≤ T x from inf_le_left)
    have v := orderedDist a (show T x ⊓ T y ≤ T y from inf_le_right)
    rw [D_sym (T x ⊓ T y) (T x), D_sym (T (x ⊓ y)) (T x)] at u
    apply eq_of_D
    linarith only [u, v, h.bound x (x ⊓ y), h.bound (x ⊓ y) y,
      D_bot (T x) (T y), D_bot x y, e]

private lemma shrinkSeg (h : Shrinks T) (e : D (T x) (T y) = D x y)
    {t : ℝ} (ht : UnitSeg t) :
    T (seg x y t) = seg (T x) (T y) t := by
  have u := (h.bound (seg x y t) x).trans (cat x y x ht)
  have v := (h.bound (seg x y t) y).trans (cat x y y ht)
  rw [D_self, D_sym y x] at u
  rw [D_self] at v
  symm
  apply eq_of_D
  refine (cat (T x) (T y) (T (seg x y t)) ht).trans ?_
  rw [D_sym (T x) (T (seg x y t)), D_sym (T y) (T (seg x y t)), e]
  linear_combination mul_le_mul_of_nonneg_left u ht.compl.1 +
    mul_le_mul_of_nonneg_left v ht.1

end Conjectures.Bsd.UpperAirSubsV1.Velo

open Conjectures.Bsd.UpperAirSubsV1.Velo

theorem Conjectures.Bsd.UpperAirSubsP373VeloTiltPush : (Conjectures.Bsd.UpperAirSubsV1.Velo.VeloTiltPushProp) := by
  intro P _ _ _ A
  refine ⟨traceLinear A, tiltActive A, tiltDominated A, ?_⟩
  intro b T K h ha f g hf hg
  have e := pushIso A h ha hf hg
  have l := shrinkLattice h.toShrinks e
  have r := readLattice (readsPL A hf) (readsPL A hg)
  refine ⟨e, (congrArg T (rendered r.1)).trans l.1,
    (congrArg T (rendered r.2)).trans l.2, ?_⟩
  intro t ht
  exact (congrArg T (renderSeg A hf hg ht)).trans (shrinkSeg h.toShrinks e ht)
