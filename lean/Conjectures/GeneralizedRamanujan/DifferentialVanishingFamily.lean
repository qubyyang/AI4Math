import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-- The vanishing step used to propagate the subgroup equations in Volume II,
V5, line 106 (C3 generic temperedness). Differentiation stays within the family
and lowers the degree of each nonconstant polynomial. Once the derivative
vanishes, the value at zero forces the resulting constant to vanish. -/
theorem Conjectures.GeneralizedRamanujan.DifferentialVanishingFamily : (by
  classical
  exact ∀ S : Set (ℂ → ℂ), (∀ f ∈ S, (∃ p : Polynomial ℂ, ∀ t, f t = p.eval t) ∧ f 0 = 0 ∧ deriv f ∈ S) → ∀ f ∈ S, ∀ t, f t = 0) := by
  intro S hS
  have vanish : ∀ n : ℕ, ∀ p : Polynomial ℂ, p.natDegree = n →
      (fun t => p.eval t) ∈ S → ∀ t, p.eval t = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hdegree hp t
      obtain ⟨_, hpzero, hpclosed⟩ := hS (fun x => p.eval x) hp
      change p.eval 0 = 0 at hpzero
      by_cases hconstant : p.natDegree = 0
      · have hC := Polynomial.eq_C_of_natDegree_eq_zero hconstant
        calc
          p.eval t = p.eval 0 := by
            rw [hC] <;> simp only [Polynomial.eval_C]
          _ = 0 := hpzero
      · have hderiv : deriv (fun x => p.eval x) = fun x => p.derivative.eval x := by
          funext x
          exact (p.hasDerivAt x).deriv
        rw [hderiv] at hpclosed
        have hlt : p.derivative.natDegree < n :=
          hdegree ▸ Polynomial.natDegree_derivative_lt hconstant
        have hzero := ih p.derivative.natDegree hlt p.derivative rfl hpclosed
        have hdiff : Differentiable ℂ (fun x => p.eval x) :=
          fun x => (p.hasDerivAt x).differentiableAt
        have hderivzero : ∀ x, deriv (fun y => p.eval y) x = 0 := by
          rw [hderiv]
          exact hzero
        exact (is_const_of_deriv_eq_zero hdiff hderivzero t 0).trans hpzero
  intro f hf t
  obtain ⟨p, hp⟩ := (hS f hf).1
  have heq : f = fun x => p.eval x := funext hp
  have hmem : (fun x => p.eval x) ∈ S := heq ▸ hf
  exact (hp t).trans (vanish p.natDegree p rfl hmem t)
