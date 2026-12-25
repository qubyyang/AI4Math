import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open scoped Quaternion
open Conjectures.Bsd
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.C06StageSig
open Conjectures.Bsd.LowerWaveEV1
open Conjectures.Bsd.TowerUnified (HMatEquiv)

theorem Conjectures.Bsd.WaveeP347OrientationAlign : (Conjectures.Bsd.LowerWaveEV1.OrientationAlignTheory) := by
  classical
  constructor
  intro _ T _ C _ _ _ _ _ _ _ _ _ _ seed c
  obtain ⟨e, f, he, hf, hd⟩ := seed.2.1 c
  have sep (i j : ℕ) (hi : i ∈ e.supp) (hj : j ∈ f.supp) : j ≠ i := by
    rintro rfl
    exact Finset.disjoint_left.mp hd hi hj
  have haa := sep e.a f.a (by simp [Face.supp]) (by simp [Face.supp])
  have hab := sep e.b f.a (by simp [Face.supp]) (by simp [Face.supp])
  have hba := sep e.a f.b (by simp [Face.supp]) (by simp [Face.supp])
  have hbb := sep e.b f.b (by simp [Face.supp]) (by simp [Face.supp])
  let weight (A : HMat ℕ) : ℝ :=
    if (A.mat f.a f.a).re = 0 then |(A.mat e.a e.a).re + (A.mat e.b e.b).re|
    else ((A.mat f.a e.a).imI * (A.mat f.b e.b).imI) ^ 2
  have realize (A : HMat ℕ) : ∃ X : C.Ob, X.rk = weight A := by
    apply FullScale.has_scale (C := C)
    unfold weight
    split
    · exact abs_nonneg _
    · exact sq_nonneg _
  choose X hX using realize
  let obj (u : SeedEcTower.HMat ℕ) := X ((HMatEquiv ℕ).symm u)
  let F : TowerUnified.Pen T C := {
    supp := e.supp
    dom := Set.univ
    obj := obj
    map := fun u v _ => (obj u).zero (obj v)
    map_on := fun _ _ _ => ⟨rfl, rfl⟩
  }
  have rank (A : HMat ℕ) : (F.obj (HMatEquiv ℕ A)).rk = weight A := by
    change (X ((HMatEquiv ℕ).symm (HMatEquiv ℕ A))).rk = _
    rw [Equiv.symm_apply_apply, hX]
  have single : OriSingle e F := by
    refine ⟨rfl, fun {_} _ => Set.mem_univ _, ?_⟩
    intro x y hx hy
    rw [rank]
    have hxy : 0 ≤ (x : ℝ) + (y : ℝ) := by positivity
    simp [weight, Face.diag, QMat.diagId_apply, haa, hab, e.ne, e.ne.symm,
      Quaternion.re_smul, abs_of_nonneg hxy]
  have step (i j : ℕ) (q : ℍ) (r s : ℕ) :
      (sfStep i j q).mat r s =
        star ((if r = j then (1 : ℍ) else 0) + q * (if r = i then 1 else 0)) *
          ((if s = j then (1 : ℍ) else 0) + q * (if s = i then 1 else 0)) := by
    simp only [sfStep, HMat.mat_sq, QMat.mul_apply_fintype, Fintype.sum_unique,
      QMat.adj_apply, QMat.add_apply, QMat.scalar_apply]
    simp [QMat.unitRow, QMat.single_apply]
  let base := (1 / 2 : ℝ) • HMat.diagId (e.supp ∪ f.supp)
  have test (q : ℍ) :
      sfDiff (fun A => weight (A + base)) (sfStep e.b f.b q) (sfStep e.a f.a q) =
        (q.imI * q.imI) ^ 2 := by
    norm_num [sfDiff, weight, base, step, Face.supp, QMat.diagId_apply,
      Quaternion.re_smul, e.ne, e.ne.symm, f.ne, f.ne.symm, haa, haa.symm,
      hab, hab.symm, hba, hba.symm, hbb, hbb.symm]
  have gap (q : ℍ) : oriGap e f F q = (q.imI * q.imI) ^ 2 + (q.imI * q.imI) ^ 2 := by
    simp only [oriGap, sfGap, rank]
    rw [test q, test (-q), Quaternion.imI_neg, neg_mul_neg]
  refine ⟨e, f, F, F, he, hf, hd, single, fun _ => rfl, ?_, ?_⟩
  · rw [gap]
    norm_num
  · intro _
    rw [gap]
    change 0 < ((1 : ℝ) * 1) ^ 2 + (1 * 1) ^ 2
    norm_num
