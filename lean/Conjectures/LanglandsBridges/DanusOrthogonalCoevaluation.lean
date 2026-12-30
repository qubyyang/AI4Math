import Mathlib.LinearAlgebra.Matrix.Trace

theorem Conjectures.LanglandsBridges.DanusOrthogonalCoevaluation : (by
  classical
  exact
    ∀ (k I G : Type) [Field k] [CharZero k] [Fintype I] [DecidableEq I]
      [Nonempty I] [Group G] (ρ : G →* (Matrix I I k)ˣ) (B : (Matrix I I k)ˣ),
      (∀ g, (ρ g).val.transpose * B.val * (ρ g).val = B.val) →
      let act := fun g X => (ρ g).val * X * (ρ g).val.transpose
      ∃ p : Matrix I I k →ₗ[k] k, p (↑(B⁻¹)) = 1 ∧
        (∀ g, act g (↑(B⁻¹)) = ↑(B⁻¹)) ∧ ∀ g X, p (act g X) = p X) := by
  intro k I G _ _ _ _ _ _ ρ B h
  let C : Matrix I I k := ↑(B⁻¹)
  have hBC : B.val * C = 1 := Units.mul_inv B
  have hCB : C * B.val = 1 := Units.inv_mul B
  let mulB : Matrix I I k →ₗ[k] Matrix I I k :=
    { toFun := fun X => B.val * X
      map_add' := Matrix.mul_add B.val
      map_smul' := Matrix.mul_smul B.val }
  let p : Matrix I I k →ₗ[k] k :=
    (Fintype.card I : k)⁻¹ • (Matrix.traceLinearMap I k k).comp mulB
  refine ⟨p, ?_, ?_, ?_⟩
  · change (Fintype.card I : k)⁻¹ * Matrix.trace (B.val * C) = 1
    rw [hBC, Matrix.trace_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := I)))
  · intro g
    let A : Matrix I I k := (ρ g).val
    let Ainv : Matrix I I k := ↑((ρ g)⁻¹)
    have hA : A.transpose * B.val * A = B.val := h g
    have hAAinv : A * Ainv = 1 := Units.mul_inv (ρ g)
    have hleft : A.transpose * B.val = B.val * Ainv := by
      calc
        _ = (A.transpose * B.val * A) * Ainv := by
          rw [mul_assoc (A.transpose * B.val) A Ainv, hAAinv, mul_one]
        _ = _ := by rw [hA]
    have hright : C * A.transpose = Ainv * C := by
      calc
        _ = C * (A.transpose * B.val * C) := by
          rw [mul_assoc A.transpose B.val C, hBC, mul_one]
        _ = C * (B.val * Ainv * C) := by rw [hleft]
        _ = _ := by
          rw [mul_assoc B.val Ainv C, ← mul_assoc C B.val (Ainv * C), hCB, one_mul]
    change A * C * A.transpose = C
    rw [mul_assoc A C A.transpose, hright, ← mul_assoc A Ainv C, hAAinv, one_mul]
  · intro g X
    let A : Matrix I I k := (ρ g).val
    have hA : A.transpose * B.val * A = B.val := h g
    change (Fintype.card I : k)⁻¹ * Matrix.trace (B.val * (A * X * A.transpose)) =
      (Fintype.card I : k)⁻¹ * Matrix.trace (B.val * X)
    apply congrArg (fun t : k => (Fintype.card I : k)⁻¹ * t)
    calc
      Matrix.trace (B.val * (A * X * A.transpose)) =
          Matrix.trace ((B.val * A * X) * A.transpose) := by simp only [mul_assoc]
      _ = Matrix.trace (A.transpose * (B.val * A) * X) :=
        Matrix.trace_mul_cycle (B.val * A) X A.transpose
      _ = Matrix.trace (B.val * X) := by rw [← mul_assoc A.transpose B.val A, hA]
