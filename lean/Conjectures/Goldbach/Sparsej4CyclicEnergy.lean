import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

theorem Conjectures.Goldbach.Sparsej4CyclicEnergy : (∀ (N : ℕ) [NeZero N] (F : ZMod N → ℂ),
  let a := fun j : ZMod N => ∑ n : ZMod N, F n *
    Complex.exp (2 * Real.pi * Complex.I * ((j*n).val : ℂ) / N)
  let c := fun b : ZMod N => ∑ n : ZMod N, F (n+b) * star (F n)
  ∑ j : ZMod N, ‖a j‖^4 = (N : ℝ) * ∑ b : ZMod N, ‖c b‖^2) := by
  classical
  intro N hN F
  let P (j b : ZMod N) : ℂ := ZMod.stdAddChar (b * j)
  let T (G : ZMod N → ℂ) (j : ZMod N) := ∑ b, G b * P j b
  let C (G : ZMod N → ℂ) (b : ZMod N) :=
    ∑ n, G (n + b) * (starRingEnd ℂ) (G n)
  have hp (j b d : ZMod N) : P j (b + d) = P j b * P j d := by
    simp only [P, add_mul, AddChar.map_add_eq_mul]
  have hz (j : ZMod N) : P j 0 = 1 := by
    simp [P, AddChar.map_zero_eq_one]
  have hs (z : ℂ) : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' z
  have hn (j b : ZMod N) : (starRingEnd ℂ) (P j b) = P j (-b) := by
    have hu : ‖P j b‖ = 1 := by
      simp only [P, ZMod.stdAddChar_apply, Circle.norm_coe]
    have hne : P j b ≠ 0 := by
      intro h
      simp [h] at hu
    apply mul_left_cancel₀ hne
    rw [hs, hu, ← hp, add_neg_cancel, hz]
    simp
  have hcorr (G : ZMod N → ℂ) (j : ZMod N) :
      T (C G) j = ((‖T G j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hs]
    calc
      T (C G) j =
          ∑ n : ZMod N, ∑ b : ZMod N, (G (n + b) * (starRingEnd ℂ) (G n)) * P j b := by
            simp only [T, C, Finset.sum_mul]
            rw [Finset.sum_comm]
      _ = ∑ n : ZMod N, ∑ m : ZMod N,
          (G m * P j m) * ((starRingEnd ℂ) (G n) * P j (-n)) := by
            apply Finset.sum_congr rfl
            intro n _
            refine Fintype.sum_equiv (Equiv.addLeft n) _ _ (fun b => ?_)
            change (G (n + b) * (starRingEnd ℂ) (G n)) * P j b =
              (G (n + b) * P j (n + b)) * ((starRingEnd ℂ) (G n) * P j (-n))
            have hphase : P j (n + b) * P j (-n) = P j b := by
              rw [← hp, show n + b + -n = b by abel]
            rw [← hphase]
            ring
      _ = T G j * (starRingEnd ℂ) (T G j) := by
            simp only [T, map_sum, map_mul, hn, Finset.sum_mul_sum]
            rw [Finset.sum_comm]
  have hortho (b : ZMod N) : ∑ j : ZMod N, P j b = if b = 0 then (N : ℂ) else 0 := by
    by_cases h : b = 0
    · subst b
      simp [hz, ZMod.card]
    · simp only [h, if_false, P]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)
  have hsum (G : ZMod N → ℂ) : ∑ j : ZMod N, T G j = (N : ℂ) * G 0 := by
    calc
      ∑ j : ZMod N, T G j = ∑ b : ZMod N, G b * ∑ j : ZMod N, P j b := by
        simp only [T, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = (N : ℂ) * G 0 := by
        simp [hortho, mul_ite, mul_comm]
  have hparseval (G : ZMod N → ℂ) :
      ∑ j : ZMod N, ‖T G j‖ ^ 2 = (N : ℝ) * ∑ b : ZMod N, ‖G b‖ ^ 2 := by
    have hh := hsum (C G)
    simp only [hcorr, C, add_zero, hs] at hh
    exact_mod_cast hh
  have ha (j : ZMod N) :
      T F j = ∑ n : ZMod N, F n *
        Complex.exp (2 * Real.pi * Complex.I * ((j*n).val : ℂ) / N) := by
    simp only [T, P, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_comm n j]
  have hnorm (j : ZMod N) : ‖T (C F) j‖ = ‖T F j‖ ^ 2 := by
    rw [hcorr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (∑ j : ZMod N, ‖∑ n : ZMod N, F n *
      Complex.exp (2 * Real.pi * Complex.I * ((j*n).val : ℂ) / N)‖ ^ 4) =
    (N : ℝ) * ∑ b : ZMod N, ‖C F b‖ ^ 2
  rw [← hparseval (C F)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← ha, hnorm, ← pow_mul]
