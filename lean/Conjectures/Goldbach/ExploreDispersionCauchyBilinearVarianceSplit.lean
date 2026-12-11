import Mathlib

theorem Conjectures.Goldbach.ExploreDispersionCauchyBilinearVarianceSplit : (letI := Classical.propDecidable;
∀ (Q M : Finset ℕ) (c α : ℕ → ℂ) (A T : ℕ → ℕ → ℂ),
  ‖∑ q ∈ Q, c q * (∑ m ∈ M, α m * (A q m - T q m))‖ ^ 2 ≤
    (∑ m ∈ M, ‖α m‖ ^ 2) *
      ((∑ m ∈ M, ‖∑ q ∈ Q, c q * A q m‖ ^ 2) -
       2 * (∑ m ∈ M, ((∑ q ∈ Q, c q * A q m) * star (∑ q ∈ Q, c q * T q m)).re) +
       (∑ m ∈ M, ‖∑ q ∈ Q, c q * T q m‖ ^ 2))) := by
  intro Q M c α A T
  set u : ℕ → ℂ := fun m => ∑ q ∈ Q, c q * A q m
  set v : ℕ → ℂ := fun m => ∑ q ∈ Q, c q * T q m
  have hswap :
      ∑ q ∈ Q, c q * (∑ m ∈ M, α m * (A q m - T q m)) =
      ∑ m ∈ M, α m * (u m - v m) := by
    calc ∑ q ∈ Q, c q * (∑ m ∈ M, α m * (A q m - T q m))
        = ∑ q ∈ Q, ∑ m ∈ M, c q * (α m * (A q m - T q m)) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ m ∈ M, ∑ q ∈ Q, c q * (α m * (A q m - T q m)) := Finset.sum_comm
      _ = ∑ m ∈ M, α m * (u m - v m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [u, v, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q _ => by ring
  have htri : ‖∑ m ∈ M, α m * (u m - v m)‖ ≤ ∑ m ∈ M, ‖α m‖ * ‖u m - v m‖ := by
    calc ‖∑ m ∈ M, α m * (u m - v m)‖
        ≤ ∑ m ∈ M, ‖α m * (u m - v m)‖ := norm_sum_le _ _
      _ = ∑ m ∈ M, ‖α m‖ * ‖u m - v m‖ := by simp_rw [norm_mul]
  have hsq : ‖∑ m ∈ M, α m * (u m - v m)‖ ^ 2 ≤
      (∑ m ∈ M, ‖α m‖ ^ 2) * (∑ m ∈ M, ‖u m - v m‖ ^ 2) := by
    calc ‖∑ m ∈ M, α m * (u m - v m)‖ ^ 2
        ≤ (∑ m ∈ M, ‖α m‖ * ‖u m - v m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ m ∈ M, ‖α m‖ ^ 2) * (∑ m ∈ M, ‖u m - v m‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq M (fun m => ‖α m‖) (fun m => ‖u m - v m‖)
  have hnorm (z w : ℂ) : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * star w).re + ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hexpand :
      ∑ m ∈ M, ‖u m - v m‖ ^ 2 =
      (∑ m ∈ M, ‖u m‖ ^ 2) - 2 * (∑ m ∈ M, (u m * star (v m)).re) + (∑ m ∈ M, ‖v m‖ ^ 2) := by
    simp_rw [hnorm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hswap, ← hexpand]
  exact hsq
