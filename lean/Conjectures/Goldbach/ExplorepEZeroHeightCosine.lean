import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExplorepEZeroHeightCosine : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let I := (Finset.range N).filter (fun m => 3*m > N ∧ 2*m < N ∧ m.Coprime N)
    let w := fun m : ℕ => (1 - (6*(m:ℝ)/(N:ℝ)-3)^2)^2
    let v := fun m : ℕ => if m.Prime then Real.log (m:ℝ) else 0
    let A := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v m : ℝ) : ℂ) * χ (m : ZMod N)
    let B := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v (N-m) : ℝ) : ℂ) * χ (m : ZMod N)
    let X := fun χ : DirichletCharacter ℂ N => (A χ * star (B χ)).re
    let M := ∑ χ ∈ O, X χ
    let g := fun χ : DirichletCharacter ℂ N => sInf (insert (1:ℝ) {t : ℝ | ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s = 0 ∧ t = |s.im| * Real.log (N:ℝ)})
    let F := fun u : ℝ => ∑ χ ∈ O, (X χ : ℂ) * Complex.exp (((u*g χ : ℝ):ℂ) * Complex.I)
    ∀ u : ℝ,
    M^2 - ‖F u‖^2 = 2 * ∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ * Real.sin (u*(g χ-g ψ)/2)^2) := by
  classical
  intro N _ _ _ O I w v A B X M g F u
  have hnorm_sq :
      ‖F u‖ ^ 2 = ∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ * Real.cos (u * (g χ - g ψ)) := by
    have hmul : (F u * star (F u)).re = ‖F u‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hmul]
    change ((∑ χ ∈ O, (X χ : ℂ) * Complex.exp (((u * g χ : ℝ) : ℂ) * Complex.I)) *
        star (∑ ψ ∈ O, (X ψ : ℂ) * Complex.exp (((u * g ψ : ℝ) : ℂ) * Complex.I))).re = _
    rw [star_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj_arg :
        (starRingEnd ℂ) (((u * g ψ : ℝ) : ℂ) * Complex.I) =
          -((u * g ψ : ℝ) : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal, Complex.conj_I]
    rw [hconj_arg]
    have hprod :
        (X χ : ℂ) * Complex.exp (((u * g χ : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (-((u * g ψ : ℝ) : ℂ) * Complex.I) * (X ψ : ℂ)) =
          ((X χ * X ψ : ℝ) : ℂ) * Complex.exp (((u * (g χ - g ψ) : ℝ) : ℂ) * Complex.I) := by
      rw [show (X χ : ℂ) * Complex.exp (((u * g χ : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (-((u * g ψ : ℝ) : ℂ) * Complex.I) * (X ψ : ℂ)) =
            ((X χ : ℂ) * (X ψ : ℂ)) *
              (Complex.exp (((u * g χ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (-((u * g ψ : ℝ) : ℂ) * Complex.I)) by ring,
        ← Complex.exp_add, ← Complex.ofReal_mul]
      congr 2
      rw [← add_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add]
      congr 2
      ring
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hM_sq : M ^ 2 = ∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ := by
    change (∑ χ ∈ O, X χ) ^ 2 = _
    rw [sq, Finset.sum_mul_sum]
  rw [hM_sq, hnorm_sq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have hcos : 1 - Real.cos (u * (g χ - g ψ)) = 2 * Real.sin (u * (g χ - g ψ) / 2) ^ 2 := by
    set θ := u * (g χ - g ψ) / 2
    have harg : u * (g χ - g ψ) = 2 * θ := by ring
    rw [harg, Real.cos_two_mul]
    have hpyth := Real.sin_sq_add_cos_sq θ
    linarith
  rw [show X χ * X ψ - X χ * X ψ * Real.cos (u * (g χ - g ψ)) =
      X χ * X ψ * (1 - Real.cos (u * (g χ - g ψ))) by ring, hcos]
  ring
