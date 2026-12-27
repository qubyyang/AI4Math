import Mathlib

/-- In volume II, V5, line 106, the same calculation applies to each root
group: a linear functional sends the truncated exponential to a polynomial
coordinate, and its derivative at zero reads off the degree-one term with
factorial normalization `1! = 1`.
Manuscript: https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L336
-/
theorem Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates : (by
  classical
  exact ∀ (A : Type) [Ring A] [Algebra ℂ A] (D : A) (n : ℕ), 2 ≤ n → let R := fun t : ℂ => ∑ k ∈ Finset.range n, (t^k / (k.factorial : ℂ)) • D^k; ∀ l : A →ₗ[ℂ] ℂ, (∃ p : Polynomial ℂ, ∀ t, l (R t) = p.eval t) ∧ HasDerivAt (fun t => l (R t)) (l D) 0) := by
  classical
  intro A _ _ D n hn R l
  let c : ℕ → ℂ := fun k => l (D ^ k) / (k.factorial : ℂ)
  let p : Polynomial ℂ := ∑ k ∈ Finset.range n, Polynomial.monomial k (c k)
  have heval (t : ℂ) : l (R t) = p.eval t := by
    change l (∑ k ∈ Finset.range n, (t ^ k / (k.factorial : ℂ)) • D ^ k) =
      (∑ k ∈ Finset.range n, Polynomial.monomial k (c k)).eval t
    rw [map_sum, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro k _
    rw [l.map_smul, smul_eq_mul, Polynomial.eval_monomial]
    change (t ^ k / (k.factorial : ℂ)) * l (D ^ k) =
      (l (D ^ k) / (k.factorial : ℂ)) * t ^ k
    simp only [div_eq_mul_inv]
    ac_rfl
  have hcoeff : p.coeff 1 = l D := by
    change (∑ k ∈ Finset.range n, Polynomial.monomial k (c k)).coeff 1 = l D
    have hmem : 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem 1 hmem]
    · rw [Polynomial.coeff_monomial_same]
      simp [c, Nat.factorial_one]
    · intro k _ hk
      exact Polynomial.coeff_monomial_of_ne (c k) (Ne.symm hk)
  have hderiv : p.derivative.eval 0 = l D := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simpa using hcoeff
  refine ⟨⟨p, heval⟩, ?_⟩
  rw [show (fun t => l (R t)) = (fun t => p.eval t) from funext heval, ← hderiv]
  exact p.hasDerivAt 0
