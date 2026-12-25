import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08

private theorem restrictedDiagonal (M : SeedEcTower.HMat ℕ) (s : Finset ℕ) (i : s) :
    (M.restr s).mat i i = M.mat i.val i.val := by
  rw [SeedEcTower.HMat.restr, SeedEcTower.HMat.mat_select,
    SeedEcTower.QMat.mul_apply, finsum_eq_single _ i.val]
  · rw [SeedEcTower.QMat.adj_apply, SeedEcTower.QMat.select_apply, ite_eq_left rfl,
      star_one, mul_one, SeedEcTower.QMat.mul_apply, finsum_eq_single _ i.val]
    · rw [SeedEcTower.QMat.select_apply, ite_eq_left rfl, one_mul]
    · intro k hk
      rw [SeedEcTower.QMat.select_apply, ite_eq_right (Ne.symm hk), zero_mul]
  · intro k hk
    rw [SeedEcTower.QMat.adj_apply, SeedEcTower.QMat.select_apply,
      ite_eq_right (Ne.symm hk), star_zero, mul_zero]

theorem Conjectures.Bsd.LowerP277C07RawThm : (Conjectures.Bsd.LowerSweetSpotV1.C07RawThm) := by
  constructor
  intro T _ _ _ W _ _ _ _ _ _ P _ Y K h ys hy
  exfalso
  let s : Finset ℕ := {0}
  obtain ⟨q, _, hq, _⟩ := h.supply s (Finset.singleton_nonempty 0) (by
    intro i hi
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst i
    exact SeedEcTower.color_zero)
  let A : SeedC03.HMat ℕ := -SeedC03.HMat.diagId s
  have support : ∀ i j, A.mat i j ≠ 0 → i ∈ s ∧ i = j := by
    intro i j hn
    by_contra hout
    exact hn (by simp [A, SeedC03.QMat.diagId_apply, hout])
  have valid : (SeedC04.WallDom.axes s false).Valid A := by
    refine ⟨⟨fun i j hn => (support i j hn).1, ?_⟩, ?_⟩
    · intro i j hn
      obtain ⟨hi, rfl⟩ := support i j hn
      exact hi
    · intro i j
      change A.mat i j ∈ SeedC04.qRat
      rw [SeedC04.mem_qRat]
      by_cases hij : i ∈ s ∧ i = j
      · obtain ⟨hi, rfl⟩ := hij
        exact ⟨-1, by simp [A, SeedC03.QMat.diagId_apply, hi]⟩
      · exact ⟨0, by simp [A, SeedC03.QMat.diagId_apply, hij]⟩
  have trace : hmatDetP A s = -1 := by
    rw [hmatDetP, SeedEcTower.HMat.tr, SeedEcTower.QMat.tr_fintype]
    calc
      _ = ∑ _i : s, (-1 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [restrictedDiagonal, TowerUnified.hmatEquiv_mat, TowerUnified.qmatEquiv_apply]
        simp [A, SeedC03.QMat.diagId_apply, i.property]
      _ = -1 := by simp [s]
  let _ : (R W P).Length := (rpack W P).length
  have hr := (q.X A).rk_nonneg
  rw [hq.wall.2.2 valid, trace, one_mul] at hr
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) hr
