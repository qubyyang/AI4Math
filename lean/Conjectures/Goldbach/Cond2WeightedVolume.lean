import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities

theorem Conjectures.Goldbach.Cond2WeightedVolume : (∀ (I : Type) [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) (u v : I → ℝ),
  (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → (∀ i j, |A i j| ≤ u i * v j) →
  A.det ^ 2 ≤ (Fintype.card I : ℝ) ^ Fintype.card I * (∏ i, u i * v i) ^ 2) := by
  intro I _ _ A u v hu hv hA
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [Matrix.det_isEmpty]
  have hn : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let B : Matrix I I ℝ := Matrix.of fun i j => A i j / (u i * v j)
  have hB (i j : I) : |B i j| ≤ 1 := by
    change |A i j / (u i * v j)| ≤ 1
    rw [abs_div, abs_of_nonneg (mul_nonneg (hu i) (hv j))]
    exact div_le_one_of_le₀ (hA i j) (mul_nonneg (hu i) (hv j))
  have hfac : A = Matrix.diagonal u * B * Matrix.diagonal v := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have he : A i j = B i j * (u i * v j) := by
      by_cases hz : u i * v j = 0
      · rw [hz, mul_zero]
        exact abs_nonpos_iff.mp ((hA i j).trans_eq hz)
      · exact (div_mul_cancel₀ (A i j) hz).symm
    rw [he]
    ac_rfl
  let G := B.conjTranspose * B
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have htrace : G.trace ≤ (Fintype.card I : ℝ) * Fintype.card I := by
    calc
      G.trace ≤ ∑ _i : I, (Fintype.card I : ℝ) := by
        unfold Matrix.trace
        apply Finset.sum_le_sum
        intro i _
        change (B.conjTranspose * B) i i ≤ (Fintype.card I : ℝ)
        rw [Matrix.mul_apply]
        calc
          _ ≤ ∑ _j : I, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro j _
            rw [Matrix.conjTranspose_apply]
            simpa [pow_two] using (sq_le_one_iff_abs_le_one (B j i)).mpr (hB j i)
          _ = _ := by simp
      _ = _ := by simp [nsmul_eq_mul]
  have hmean : G.det ^ ((Fintype.card I : ℝ)⁻¹) ≤ G.trace / Fintype.card I := by
    rw [hG.isHermitian.det_eq_prod_eigenvalues, hG.isHermitian.trace_eq_sum_eigenvalues]
    simpa [nsmul_eq_mul] using
      Real.geom_mean_le_arith_mean Finset.univ (fun _ : I => (1 : ℝ))
        hG.isHermitian.eigenvalues (fun _ _ => zero_le_one)
        (by simpa using hn) (fun i _ => hG.eigenvalues_nonneg i)
  have hdet : B.det ^ 2 ≤ (Fintype.card I : ℝ) ^ Fintype.card I := by
    have hroot : G.det ^ ((Fintype.card I : ℝ)⁻¹) ≤ (Fintype.card I : ℝ) :=
      hmean.trans ((div_le_iff₀ hn).mpr htrace)
    have hp := (Real.rpow_inv_le_iff_of_pos hG.det_nonneg hn.le hn).mp hroot
    rw [Real.rpow_natCast] at hp
    have he : G.det = B.det ^ 2 := by
      unfold G
      rw [Matrix.det_mul, Matrix.det_conjTranspose, pow_two]
      simp
    rwa [he] at hp
  have hd : A.det = B.det * (∏ i, u i * v i) := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_diagonal, Finset.prod_mul_distrib]
    ac_rfl
  rw [hd, mul_pow]
  exact mul_le_mul_of_nonneg_right hdet (sq_nonneg _)
