import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Data.Finset.Powerset

theorem Conjectures.Goldbach.Cond2ExteriorKernel : (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ) (x : Fin d → ℕ → E) (w : Fin d → ℕ → ℝ) (s : Finset ℕ) (k : ℕ),
  Matrix.PosSemidef (Matrix.of fun p q : Fin d =>
    ∑ t ∈ s.powersetCard k,
      (∏ i ∈ t, w p i * w q i) *
        Matrix.det (Matrix.of fun i j : t => Inner.inner ℝ (x p i) (x q j)))) := by
  intro E _ _ d x w s k
  let M (t : Finset ℕ) := Matrix.of fun p q : Fin d =>
    (∏ i ∈ t, w p i * w q i) *
      Matrix.det (Matrix.of fun i j : t => Inner.inner ℝ (x p i) (x q j))
  have hM (t : Finset ℕ) : (M t).PosSemidef := by
    let f : Fin d × t → E := fun a => x a.1 a.2
    let V := Submodule.span ℝ (Set.range f)
    let _ : FiniteDimensional ℝ V :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    let e := (Fintype.equivFin t).symm
    let y (p : Fin d) (i : Fin (Fintype.card t)) : V :=
      ⟨f (p, e i), Submodule.subset_span (Set.mem_range_self (p, e i))⟩
    let v (p : Fin d) := exteriorPower.ιMulti ℝ (Fintype.card t) (y p)
    let a (p : Fin d) := ∏ i ∈ t, w p i
    have heq : M t = Matrix.diagonal a * Matrix.gram ℝ v *
        (Matrix.diagonal a).conjTranspose := by
      apply Matrix.ext
      intro p q
      let A := Matrix.of fun i j : t => Inner.inner ℝ (x p i) (x q j)
      have hg : Matrix.gram ℝ v p q = A.det := by
        calc
          _ = (A.submatrix e e).transpose.det :=
            exteriorPower.inner_ιMulti_ιMulti (y p) (y q)
          _ = (A.submatrix e e).det := Matrix.det_transpose _
          _ = A.det := Matrix.det_submatrix_equiv_self e A
      rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Pi.star_apply, star_trivial, hg]
      dsimp only [M, Matrix.of_apply]
      rw [Finset.prod_mul_distrib]
      exact mul_right_comm (a p) (a q) A.det
    rw [heq]
    exact (Matrix.posSemidef_gram ℝ v).mul_mul_conjTranspose_same (Matrix.diagonal a)
  have h := Matrix.posSemidef_sum (x := M) (s.powersetCard k) (fun t _ => hM t)
  refine Eq.mp (congrArg Matrix.PosSemidef ?_) h
  apply Matrix.ext
  intro p q
  rw [Matrix.sum_apply]
  rfl
