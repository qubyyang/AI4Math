import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

theorem Conjectures.Goldbach.Cond2FiniteRankExpansion : (∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (φ : ℕ → (E →ₗ[ℝ] ℝ)) (y : ℕ → E) (s : Finset ℕ) (z : ℝ),
  LinearMap.det ((LinearMap.id : E →ₗ[ℝ] E) + z •
      (∑ i ∈ s, (φ i).smulRight (y i))) =
    ∑ t ∈ s.powerset, z ^ t.card *
      Matrix.det (Matrix.of fun i j : t => φ i (y j))) := by
  classical
  intro E _ _ _ φ y s z
  let b := Module.finBasis ℝ E
  let A : Matrix (Fin (Module.finrank ℝ E)) s ℝ :=
    Matrix.of fun i j => b.repr (y j) i
  let B : Matrix s (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun i j => φ i (b j)
  let M : Matrix s s ℝ := Matrix.of fun i j => φ i (y j)
  have hAB : LinearMap.toMatrix b b (∑ i ∈ s, (φ i).smulRight (y i)) = A * B := by
    rw [map_sum]
    ext i j
    simp only [Matrix.sum_apply, LinearMap.toMatrix_smulRight, Matrix.vecMulVec_apply,
      Function.comp_apply, Matrix.mul_apply, A, B, Matrix.of_apply]
    exact (Finset.sum_attach s (fun k => b.repr (y k) i * φ k (b j))).symm
  have hBA : B * A = M := by
    ext i j
    simp only [Matrix.mul_apply, A, B, M, Matrix.of_apply]
    conv_rhs => rw [← b.sum_repr (y j), map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id, map_smul, hAB,
    ← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul, hBA, add_comm]
  change Matrix.detRowAlternating ((z • M).row + (1 : Matrix s s ℝ).row) = _
  rw [AlternatingMap.map_add_univ]
  let e : s ↪ ℕ := Function.Embedding.subtype (fun i => i ∈ s)
  refine Finset.sum_bij (fun t _ => t.map e) ?_ ?_ ?_ ?_
  · intro t _
    apply Finset.mem_powerset.mpr
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  · intro t _ u _ h
    exact Finset.map_injective e h
  · intro t ht
    refine ⟨t.subtype (fun i => i ∈ s), Finset.mem_univ _, ?_⟩
    exact Finset.subtype_map_of_mem (p := fun i => i ∈ s)
      (fun _ hi => Finset.mem_powerset.mp ht hi)
  · intro t _
    refine (Matrix.det_piecewise_one_eq_submatrix_det (z • M) t).trans ?_
    change Matrix.det (z • (M.submatrix (Subtype.val : t → s) (Subtype.val : t → s))) = _
    rw [Matrix.det_smul, Fintype.card_coe, Finset.card_map]
    exact congrArg (fun r : ℝ => z ^ t.card * r)
      (Matrix.det_submatrix_equiv_self (t.equivMap e)
        (Matrix.of fun i j : t.map e => φ i (y j)))
