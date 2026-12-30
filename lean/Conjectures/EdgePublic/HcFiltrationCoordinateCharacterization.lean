import Mathlib

theorem Conjectures.EdgePublic.HcFiltrationCoordinateCharacterization : (∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ)
    (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ) (k : ℤ) (x : Fin n → F),
    x ∈ Submodule.span F {y : Fin n → F | ∃ i, k ≤ w i ∧ y = fun j => (A : Matrix (Fin n) (Fin n) F) j i} ↔
    ∀ i, w i < k → ((↑A⁻¹ : Matrix (Fin n) (Fin n) F).mulVec x) i = 0) := by
  intro F _ n A w k x
  let M : Matrix (Fin n) (Fin n) F := ↑A
  let B : Matrix (Fin n) (Fin n) F := ↑A⁻¹
  have hBM : B * M = 1 := by
    exact congrArg (fun u : (Matrix (Fin n) (Fin n) F)ˣ =>
      (u : Matrix (Fin n) (Fin n) F)) (inv_mul_cancel A)
  have hMB : M * B = 1 := by
    exact congrArg (fun u : (Matrix (Fin n) (Fin n) F)ˣ =>
      (u : Matrix (Fin n) (Fin n) F)) (mul_inv_cancel A)
  let S : Set (Fin n → F) := {y | ∃ i, k ≤ w i ∧ y = fun j => M j i}
  change x ∈ Submodule.span F S ↔ ∀ i, w i < k → B.mulVec x i = 0
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ => ∀ i, w i < k → B.mulVec y i = 0)
      ?_ ?_ ?_ ?_ hx
    · intro y hy i hi
      rcases hy with ⟨a, ha, rfl⟩
      have hia : i ≠ a := by
        intro h
        subst a
        exact (not_lt_of_ge ha) hi
      change (B * M) i a = 0
      rw [hBM]
      simp [Matrix.one_apply, hia, Ne.symm hia]
    · intro i hi
      simp [Matrix.mulVec, dotProduct]
    · intro u v hu hv ihu ihv i hi
      change (∑ j, B i j * (u j + v j)) = 0
      simp only [mul_add, Finset.sum_add_distrib]
      change B.mulVec u i + B.mulVec v i = 0
      rw [ihu i hi, ihv i hi, add_zero]
    · intro c u hu ihu i hi
      change (∑ j, B i j * (c * u j)) = 0
      calc
        (∑ j, B i j * (c * u j)) = c * (∑ j, B i j * u j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = 0 := by
          change c * B.mulVec u i = 0
          rw [ihu i hi, mul_zero]
  · intro hx
    let z := B.mulVec x
    have hMz : M.mulVec z = x := by
      change M.mulVec (B.mulVec x) = x
      rw [Matrix.mulVec_mulVec, hMB]
      simp
    have hsum : (∑ j : Fin n, z j • (fun i => M i j)) = x := by
      rw [← hMz]
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [← hsum]
    apply Submodule.sum_mem
    intro j hj
    by_cases hw : k ≤ w j
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hw, rfl⟩)
    · have hz : z j = 0 := hx j (lt_of_not_ge hw)
      rw [hz, zero_smul]
      exact Submodule.zero_mem _
