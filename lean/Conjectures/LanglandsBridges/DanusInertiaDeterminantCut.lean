import Mathlib.LinearAlgebra.Matrix.Adjugate

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusInertiaDeterminantCut : (by
  classical
  exact
    ∀ (k R I J : Type) [CommRing k] [CommRing R] [Fintype I] [DecidableEq I]
      [Fintype J] (P : J → Matrix I I k),
      (∀ j, P j * P j = P j) →
      let d := ∏ j, (P j).det
      d*d = d ∧ ∀ φ : k →+* R,
        (φ d = 1 ↔ ∀ j, (P j).map φ = 1)) := by
  classical
  intro k R I J _ _ _ _ _ P hP
  dsimp only
  have hdet (j : J) : (P j).det * (P j).det = (P j).det := by
    rw [← Matrix.det_mul, hP j]
  constructor
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => hdet j)
  · intro φ
    rw [map_prod φ]
    constructor
    · intro hprod j
      have hfactor := Finset.mul_prod_erase (Finset.univ : Finset J)
        (fun x => φ (P x).det) (Finset.mem_univ j)
      have hscalar : φ (P j).det * φ (P j).det = φ (P j).det := by
        rw [← map_mul, hdet j]
      have habsorb : φ (P j).det * (∏ x, φ (P x).det) = ∏ x, φ (P x).det := by
        calc
          _ = φ (P j).det * (φ (P j).det * ∏ x ∈ Finset.univ.erase j, φ (P x).det) :=
            congrArg (fun a : R => φ (P j).det * a) hfactor.symm
          _ = φ (P j).det * ∏ x ∈ Finset.univ.erase j, φ (P x).det := by
            rw [← mul_assoc, hscalar]
          _ = _ := hfactor
      have hscalar_one : φ (P j).det = 1 := by
        rw [hprod, mul_one] at habsorb
        exact habsorb
      let A := (P j).map φ
      have hA : A * A = A := by
        change (P j).map φ * (P j).map φ = (P j).map φ
        rw [← Matrix.map_mul, hP j]
      have hA_det : A.det = 1 := (φ.map_det (P j)).symm.trans hscalar_one
      have hA_inv : A * A.adjugate = 1 := by
        rw [Matrix.mul_adjugate, hA_det, one_smul]
      change A = 1
      calc
        A = A * (A * A.adjugate) := by rw [hA_inv, mul_one]
        _ = (A * A) * A.adjugate := (mul_assoc _ _ _).symm
        _ = A * A.adjugate := by rw [hA]
        _ = 1 := hA_inv
    · intro h
      refine Finset.prod_eq_one ?_
      intro j _
      calc
        φ (P j).det = ((P j).map φ).det := φ.map_det (P j)
        _ = 1 := by rw [h j, Matrix.det_one]
