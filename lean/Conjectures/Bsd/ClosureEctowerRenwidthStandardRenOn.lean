import Conjectures.Bsd.ClosureExportTowerBridge.BridgeDefs

open Conjectures.Bsd.SeedEcTower

theorem Conjectures.Bsd.ClosureEctowerRenwidthStandardRenOn : (∀ {ι κ γ δ : Type} {C S : Type} [SetLike S (Quaternion ℝ)] [SubringClass S (Quaternion ℝ)] {K : C → S} {c : ι → C} {d : κ → C} {c' : γ → C} {d' : δ → C} {s : Finset ι} {A : Conjectures.Bsd.SeedEcTower.HMat ι} {f : ι → κ} {a : ι → Conjectures.Bsd.SeedEcTower.Color} {b : κ → Conjectures.Bsd.SeedEcTower.Color} {g : Prop} (h : A.Standard g a) (hs : A.On s) (hf : ∀ i ∈ s, b (f i) = a i), (A.ren f).Standard g b) := by
  classical
  intro ι κ γ δ C S _ _ K c d c' d' s A f a b g h hs hf
  have hon : A.mat.On s := hs
  have hr : (A.ren f).mat = (QMat.selectOn s f).adj * A.mat * QMat.selectOn s f := by
    change A.mat.ren f f = _
    rw [QMat.ren, (hon.2.renL f).renR_eq f, QMat.renL, hon.1.adj.renR_eq f,
      QMat.adj_mul, QMat.adj_adj]
  have hp : (QMat.selectOn s f).Graded (Color.intCoeff g) a b := by
    constructor
    · intro i j hn
      rw [QMat.selectOn_apply] at hn
      split at hn
      · next hij => exact (hf i hij.1).symm.trans (congrArg b hij.2)
      · exact (hn rfl).elim
    · intro i j
      rw [QMat.selectOn_apply]
      split
      · exact one_mem _
      · exact zero_mem _
  constructor
  · change (A.ren f).mat.Graded (Color.intCoeff g) b b
    rw [hr]
    exact (hp.adj.mul h.integral.mat).mul hp
  · intro i j hij
    change (2 : ℝ)⁻¹ • (A.ren f).mat i j ∈ Color.intCoeff g (b i)
    rw [hr, QMat.mul_apply_of_rows _ (QMat.rows_selectOn s f), Finset.smul_sum]
    refine sum_mem fun y hy => ?_
    rw [QMat.selectOn_apply]
    by_cases fy : f y = j
    · rw [if_pos ⟨hy, fy⟩, mul_one, QMat.mul_apply_of_rows _ hon.1, Finset.smul_sum]
      refine sum_mem fun x hx => ?_
      rw [QMat.adj_apply, QMat.selectOn_apply]
      by_cases fx : f x = i
      · have hxy : x ≠ y := fun e => hij (fx.symm.trans ((congrArg f e).trans fy))
        have hb : b i = a x := (congrArg b fx.symm).trans (hf x hx)
        rw [if_pos ⟨hx, fx⟩, star_one, one_mul, hb]
        exact h.offdiag hxy
      · rw [if_neg (fun p => fx p.2), star_zero, zero_mul, smul_zero]
        exact zero_mem _
    · rw [if_neg (fun p => fy p.2), mul_zero, smul_zero]
      exact zero_mem _
