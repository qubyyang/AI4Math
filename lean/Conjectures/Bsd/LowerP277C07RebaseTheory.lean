import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08

theorem Conjectures.Bsd.LowerP277C07RebaseTheory : (Conjectures.Bsd.LowerSweetSpotV1.C07RebaseTheory) := by
  constructor
  intro T _ _ _ W _ _ _ _ _ _ P _ Y K _ ys hy v hv G s ht
  -- The rational wall rank law also applies to negative diagonal widths.
  let A : SeedC03.HMat ℕ := -SeedC03.HMat.diagId ys
  have entry (i j : ℕ) : A.mat i j = -(if i ∈ ys ∧ i = j then 1 else 0) := by
    rw [show A = -SeedC03.HMat.diagId ys from rfl, SeedC03.HMat.mat_neg,
      SeedC03.HMat.mat_diagId, SeedC03.QMat.neg_apply, SeedC03.QMat.diagId_apply]
  have support (i j : ℕ) (h : A.mat i j ≠ 0) : i ∈ ys ∧ i = j := by
    by_contra hn
    exact h (by rw [entry, if_neg hn, neg_zero])
  have valid : (SeedC04.WallDom.axes ys false).Valid A := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j h
      exact (support i j h).1
    · intro i j h
      obtain ⟨hi, rfl⟩ := support i j h
      exact hi
    · intro i j
      change A.mat i j ∈ SeedC04.qRat
      rw [entry]
      apply neg_mem
      split
      · exact one_mem _
      · exact zero_mem _
  have negative : hmatDetP A ys < 0 := by
    rw [hmatDetP, SeedEcTower.HMat.tr, SeedEcTower.QMat.tr_fintype,
      SeedEcTower.HMat.restr, SeedEcTower.HMat.mat_select]
    refine Finset.sum_neg ?_ ?_
    · intro i _
      rw [SeedEcTower.QMat.mul_adj_select_apply, SeedEcTower.QMat.select_mul_apply]
      change (A.mat i.val i.val).re < 0
      rw [entry, if_pos ⟨i.property, rfl⟩]
      norm_num
    · obtain ⟨i, hi⟩ := hy.nonempty
      exact ⟨⟨i, hi⟩, Finset.mem_univ _⟩
  letI : (R W P).Length := (rpack W P).length
  have wall : PacketRFExt.wallIsRat v.q ys 1 := hv.toVMarkStrong.toValid.full.wall
  have rank : (v.q.X A).rk = 1 * hmatDetP A ys := wall.2.2 valid
  have nonneg : 0 ≤ (v.q.X A).rk := SeedC03.Sheet.Ob.rk_nonneg _
  rw [rank, one_mul] at nonneg
  exact (negative.not_ge nonneg).elim
