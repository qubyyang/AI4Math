import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

namespace Conjectures.Bsd

open SeedC03 SeedC03.Sheet RadcomC06Faithful RadcomMegaC07C08

private theorem seedRatWidth {s : Finset ℕ} {A : SeedEcTower.HMat ℕ}
    (ha : hmatDP A s) :
    (SeedC04.WallDom.rat s).Valid ((TowerUnified.HMatEquiv ℕ).symm A) := by
  have hw : A.Width s := ha.1
  refine ⟨hw.on, ?_⟩
  intro i j
  change A.mat i j ∈ SeedC04.qRat
  by_cases hij : i = j
  · subst j
    have hm := SeedEcTower.HMat.Graded.mem hw.allowed i i
    change A i i ∈ SeedEcTower.qRat
    rw [SeedEcTower.eq_qRatH_inf]
    refine ⟨?_, SeedEcTower.mem_qReal_iff_star.mpr (A.star_apply i i)⟩
    cases hc : SeedEcTower.color i <;> rw [hc] at hm
    · exact SeedEcTower.qRat_le _ hm
    · exact SeedEcTower.qRatI_le_qRatH hm
  · rw [ha.2.2 i j hij]
    exact zero_mem _

private theorem seedTraceNeg (A : SeedC03.HMat ℕ) (s : Finset ℕ) :
    hmatDetP (-A) s = -hmatDetP A s := by
  have hn : TowerUnified.HMatEquiv ℕ (-A) = -(TowerUnified.HMatEquiv ℕ A) := rfl
  simp only [hmatDetP, hn, SeedEcTower.HMat.restr, SeedEcTower.HMat.tr,
    SeedEcTower.HMat.mat_select, SeedEcTower.HMat.mat_neg,
    SeedEcTower.QMat.mul_neg, SeedEcTower.QMat.neg_mul, SeedEcTower.QMat.tr_neg]

-- Both signs of a rational width lie in the domain of the rank formula.
private theorem seedFullBot {C : Sheet} [C.Length] [C.Ranked]
    {s : Finset ℕ} {c : ℝ} (X : SeedC03.HMat ℕ → C.Ob)
    (hr : ∀ ⦃A⦄, (SeedC04.WallDom.rat s).Valid A → (X A).rk = c * hmatDetP A s)
    {A : SeedC03.HMat ℕ} (ha : (SeedC04.WallDom.rat s).Valid A) :
    (X A).full = ⊥ := by
  have hn : (SeedC04.WallDom.rat s).Valid (-A) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      exact ha.1.1 (i := i) (j := j) (neg_ne_zero.mp hij)
    · intro i j hij
      exact ha.1.2 (i := i) (j := j) (neg_ne_zero.mp hij)
    · intro i j
      change -A.mat i j ∈ SeedC04.qRat
      exact neg_mem (ha.2 i j)
  have hnonneg := (X (-A)).rk_nonneg
  rw [hr hn, seedTraceNeg, mul_neg] at hnonneg
  apply Ob.rk_eq_zero.mp
  exact le_antisymm ((hr ha).le.trans (neg_nonneg.mp hnonneg)) (X A).rk_nonneg

private theorem seedPushBot {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    {X : C.Ob} (hx : X.full = ⊥) : (F.ob X).full = ⊥ := by
  rw [← Sheet.Map.PP.full (F := F) X (Sheet.Map.Total.all X), hx]
  exact Sheet.Map.PP.bot (F := F)

private theorem seedPencil {C : Sheet} [C.Length] [C.Ranked] {X Y Z : C.Ob}
    (hx : X.full = ⊥) (hy : Y.full = ⊥) (hz : Z.full = ⊥) :
    ((X.zero Y).pair (X.zero Y)).Mono ∧
    Sheet.Exact ((X.zero Y).pair (X.zero Y)) ((-(Y.zero Z)).copair (Y.zero Z)) ∧
    ((-(Y.zero Z)).copair (Y.zero Z)).Epi := by
  have hmid : (Y.plus Y).full = ⊥ := by
    apply Ob.rk_eq_zero.mp
    rw [Ob.rk_plus, Ob.rk_eq_zero.mpr hy, zero_add]
  let f := (X.zero Y).pair (X.zero Y)
  let g := (-(Y.zero Z)).copair (Y.zero Z)
  have h1 : f.ker = ⊥ := bot_unique (f.ker_le_full.trans hx.le)
  have h2 : f.im = ⊥ := bot_unique (f.im_le_full.trans hmid.le)
  have h3 : g.ker = ⊥ := bot_unique (g.ker_le_full.trans hmid.le)
  have h4 : g.im = ⊥ := bot_unique (g.im_le_full.trans hz.le)
  exact ⟨h1, ⟨rfl, h2.trans h3.symm⟩, h4.trans hz.symm⟩

private theorem seedStrong {T : SeedEcTower.Tower} [T.Laws] {h : SeedEcTower.Color}
    {W : Coh} [Coords W] {P : SeedC04.GoodSet} [RRegular W P]
    {q : PacketRF W P (h.curve T.E)} {s : Finset ℕ}
    {m : TowerUnified.MarkMap T (R W P)} {c K : ℝ}
    (hf : PacketRFExt.Full q s c K) (_hm : PacketRFExt.Marked q s m) :
    ∃ v : VMark T h W P, v.q = q ∧ v.Valid s c K := by
  classical
  letI : (R W P).Length := (rpack W P).length
  letI : (R W P).Ranked := (rpack W P).ranked
  let X : SeedEcTower.HMat ℕ → (R W P).Ob := fun A =>
    if hmatDP A s then q.X ((TowerUnified.HMatEquiv ℕ).symm A) else 0
  have hx (A) : (X A).full = ⊥ := by
    dsimp only [X]
    split_ifs with ha
    · exact seedFullBot (s := s) (c := c) q.X hf.wall.2.2 (seedRatWidth ha)
    · exact Ob.full_zero
  let F : TowerUnified.Pen T (R W P) :=
    { supp := s
      dom := PenExt.pdDom s
      obj := X
      map := fun A B _ => (X A).zero (X B)
      map_on := fun _ _ _ => ⟨rfl, rfl⟩ }
  let v : VMark T h W P := ⟨q, F⟩
  have hslot (B : SeedC04.Box) (w : ℝ) (A : SeedEcTower.HMat ℕ) :
      (((v.vertical B w).push W.η).obj A).full = ⊥ :=
    seedPushBot W.η (seedPushBot (CohExt.rVertexStrict W P (.slot B w)) (hx A))
  refine ⟨v, rfl, ⟨⟨⟨?_, ?_, ?_⟩, ?_, rfl, rfl, ?_⟩, hf⟩⟩
  · intro A ha
    exact if_pos ha
  · intro A A' a i _ _ _ _ B w g b
    refine le_trans (Arr.map_le_full _ _) ?_
    rw [TowerUnified.Pen.tgt_map, hslot]
    exact bot_le
  · intro A i r a b t _ _ _ _ _ B w g
    unfold PenExt.Detect
    refine le_trans inf_le_left (le_trans (Arr.comap_le_full _ _) ?_)
    rw [TowerUnified.Pen.src_map, hslot]
    exact bot_le
  · intro u d a b _ _ _ _
    exact seedPencil (hx u) (hx (u + d)) (hx (u + d + d))
  · intro u _ a
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    intro i
    let L := CohExt.rVertexStrict W P i
    have hl : (L.ob (X u)).full = ⊥ := seedPushBot L (hx u)
    have hon : Arr.On (L.arr ((X u).zero (X u))) (L.ob (X u)) (L.ob (X u)) :=
      ⟨L.src_arr _, L.tgt_arr _⟩
    have hs := Ob.sca_on (L.ob (X u)) a
    apply Arr.On.ext hon hs
    intro x _
    have he : ∀ y ∈ (L.ob (X u)).full, y = 0 := by
      rw [hl]
      exact fun _ hy => Cut.mem_bot.mp hy
    exact (he _ (hon.apply_mem x)).trans (he _ (hs.apply_mem x)).symm

end Conjectures.Bsd

theorem Conjectures.Bsd.ClosureVmarkSeedReduction : ((∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge] {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Conjectures.Bsd.RadcomC06Faithful.Monster W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] [Conjectures.Bsd.RadcomMegaC04C06.Wide W.Neutral] [(Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W).Length] {E : Conjectures.Bsd.SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E}, (∀ p : Nat.Primes, p ∈ P → Conjectures.Bsd.RadcomC06Faithful.CurveGood E p) → Conjectures.Bsd.SeedC04.Sep.CatSep D₀ (Conjectures.Bsd.RadcomMegaC04C06.neutralSheet W) → (∀ s : Finset ℕ, let w := q.shift (-Conjectures.Bsd.SeedC03.HMat.diagId s); Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) → ∀ (c : Conjectures.Bsd.SeedC03.Color) (s : Finset ℕ), (∀ i ∈ s, Conjectures.Bsd.SeedC03.color i = c) → ∃ (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' s 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked q' s m) → Conjectures.Bsd.LowerSweetSpotV1.C06VMarkSeed) := by
  intro transfer
  exact ⟨@Conjectures.Bsd.seedStrong, transfer⟩
