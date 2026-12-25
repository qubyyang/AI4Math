import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.LowerSweetSpotV1

private theorem crossing_restr_diag (M : SeedEcTower.HMat ℕ) (s : Finset ℕ) (i : s) :
    (M.restr s).mat i i = M.mat i.val i.val := by
  rw [SeedEcTower.HMat.restr, SeedEcTower.HMat.mat_select,
    SeedEcTower.QMat.mul_apply, finsum_eq_single _ i.val]
  · rw [SeedEcTower.QMat.adj_apply, SeedEcTower.QMat.select_apply, ite_eq_left rfl,
      star_one, mul_one, SeedEcTower.QMat.mul_apply, finsum_eq_single _ i.val]
    · simp [SeedEcTower.QMat.select_apply]
    · intro j hj
      simp [SeedEcTower.QMat.select_apply, Ne.symm hj]
  · intro j hj
    simp [SeedEcTower.QMat.adj_apply, SeedEcTower.QMat.select_apply, Ne.symm hj]

private theorem crossing_wall_false {W : SeedC03.Coh} [W.Here] {P : SeedC04.GoodSet}
    [RRegular W P] {E : SeedEcTower.Curve} {q : PacketRF W P E}
    (hw : PacketRFExt.wallIsRat q {4} 1) : False := by
  let A : SeedC03.HMat ℕ := -SeedC03.HMat.diagId {4}
  have hentry (i j : ℕ) :
      A.mat i j = -(if i ∈ ({4} : Finset ℕ) ∧ i = j then 1 else 0) := by
    simp only [A, SeedC03.HMat.mat_neg, SeedC03.HMat.mat_diagId,
      SeedC03.QMat.neg_apply, SeedC03.QMat.diagId_apply]
  have hs {i j : ℕ} (h : A.mat i j ≠ 0) : i ∈ ({4} : Finset ℕ) ∧ i = j := by
    by_contra hn
    exact h (by rw [hentry, ite_eq_right hn, neg_zero])
  have ha : (SeedC04.WallDom.axes {4} false).Valid A := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      exact (hs hij).1
    · intro i j hij
      exact (hs hij).2 ▸ (hs hij).1
    · intro i j
      change A.mat i j ∈ SeedC04.qRat
      rw [hentry]
      apply neg_mem
      split
      · exact one_mem _
      · exact zero_mem _
  have ht : hmatDetP A {4} = -1 := by
    rw [hmatDetP, SeedEcTower.HMat.tr, SeedEcTower.QMat.tr_fintype]
    have hd (i : ↥({4} : Finset ℕ)) :
        (((TowerUnified.HMatEquiv ℕ A).restr {4}).mat i i).re = -1 := by
      rw [crossing_restr_diag, TowerUnified.hmatEquiv_mat, TowerUnified.qmatEquiv_apply,
        hentry, ite_eq_left ⟨i.property, rfl⟩]
      simp
    simp [hd]
  let _ : (R W P).Length := (rpack W P).length
  have hn := SeedC03.Sheet.Ob.rk_nonneg (q.X A)
  rw [hw.2.2 ha, ht, one_mul] at hn
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) hn

theorem Conjectures.Bsd.LowerP277C07CrossingTheory : (∀ [Conjectures.Bsd.SeedC04.EvalTheory], Conjectures.Bsd.LowerSweetSpotV1.C07CrossingTheory) := by
  intro _
  constructor
  intro T _ _ _ W _ _ _ P _ Y K _ hs
  have hy : PhaseV.Axes {4} := by
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    intro i hi
    rw [Finset.mem_singleton.mp hi]
  obtain ⟨v, hv⟩ := hs hy
  exact False.elim (crossing_wall_false hv.toVMarkStrong.toValid.full.toBasic.toLaws.toCore.wall)
