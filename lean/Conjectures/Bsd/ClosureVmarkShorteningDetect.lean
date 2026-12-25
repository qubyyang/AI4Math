import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08

theorem Conjectures.Bsd.ClosureVmarkShorteningDetect : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] {m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)} {s : Finset ℕ} {c : ℝ} {A H : Conjectures.Bsd.SeedC03.HMat ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ} {x y : T.A}, Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Core q s c → Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Marked q s m → (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → Conjectures.Bsd.SeedC04.PacketRow s v → (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid H → H.Step → Conjectures.Bsd.TowerUnified.towerPencil T H x y → ∀ (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curveDyadic E) (b : ℝ), ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rGv W P (.slot B w)).arr (m H A x)).comap (q.cut (A + H) B w v g b) ⊓ ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rGv W P (.slot B w)).arr (m H A y)).comap (q.cut (A + H) B w v g b) = q.cut A B w v g b) := by
  intro W _ P _ E q T _ m s c A H v x y core marked hA hv hH _ pencil B w g b
  letI : (R W P).Length := (rpack W P).length
  letI : (R W P).Ranked := (rpack W P).ranked
  have hn : (SeedC04.WallDom.rat s).Valid (-A) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      exact hA.1.1 (i := i) (j := j) (neg_ne_zero.mp hij)
    · intro i j hij
      exact hA.1.2 (i := i) (j := j) (neg_ne_zero.mp hij)
    · intro i j
      exact neg_mem (hA.2 i j)
  have ht : hmatDetP (-A) s = -hmatDetP A s := by
    have he : TowerUnified.HMatEquiv ℕ (-A) = -(TowerUnified.HMatEquiv ℕ A) := rfl
    simp only [hmatDetP, he, SeedEcTower.HMat.tr, SeedEcTower.HMat.restr,
      SeedEcTower.HMat.mat_select, SeedEcTower.HMat.mat_neg,
      SeedEcTower.QMat.mul_neg, SeedEcTower.QMat.neg_mul, SeedEcTower.QMat.tr_neg]
  have hr : (q.X A).rk = 0 := by
    have hnrank := (q.X (-A)).rk_nonneg
    rw [core.wall.2.2 hn, ht, mul_neg] at hnrank
    exact le_antisymm ((core.wall.2.2 hA).le.trans (neg_nonneg.mp hnrank)) (q.X A).rk_nonneg
  have hzero : (q.X A).full = ⊥ := by
    by_contra hne
    have hlt : (⊥ : (R W P).Cut) < (q.X A).full := lt_of_le_of_ne bot_le (Ne.symm hne)
    exact (Ranked.strict hlt).ne (by rw [Cut.len_bot, Ob.len_full, hr])
  let F := mapComp W.η (CohExt.rVertexStrict W P (.slot B w))
  have hf : (F.ob (q.X A)).full = ⊥ := by
    rw [← Map.PP.full (F := F) (q.X A) (Map.Total.all _), hzero, Map.PP.bot]
  have hcut : q.cut A B w v g b = ⊥ :=
    bot_unique ((core.le hA hv B w g b).trans hf.le)
  have hsrc : (F.arr (m H A x)).src = F.ob (q.X A) :=
    (F.src_arr _).trans (congrArg F.ob (marked.laws.on hA hH pencil.1).src)
  have hle : (F.arr (m H A x)).comap (q.cut (A + H) B w v g b) ≤
      (F.arr (m H A x)).src.full := by
    intro z hz
    exact hz.1
  rw [hcut]
  apply bot_unique
  exact inf_le_left.trans (hle.trans (by rw [hsrc, hf]))
