import Mathlib

/-- The tangent-space step in C3 on generic temperedness has the following
pullback proof. Conjugation pulls vanishing polynomials back to vanishing
polynomials and carries the line through the identity to the line in the
conjugated direction. The outer actions are in Volume II, V5, line 106. -/
theorem Conjectures.GeneralizedRamanujan.TangentConjugation : (by
  classical
  exact ∀ (A : Type) [Ring A] [Algebra ℂ A] (G : Subgroup Aˣ), let P := MvPolynomial (A →ₗ[ℂ] ℂ) ℂ; let ev := fun (p : P) (a : A) => MvPolynomial.eval (fun l => l a) p; let T := fun X : A => ∀ p : P, (∀ g ∈ G, ev p g.val = 0) → HasDerivAt (fun t : ℂ => ev p (1 + t • X)) 0 0; ∀ u : Aˣ, (∀ g ∈ G, u*g*u⁻¹ ∈ G) → ∀ X, T X → T (u.val * X * (u⁻¹).val)) := by
  classical
  intro A instRing instAlgebra G
  dsimp only
  intro u hu X hX p hp
  let c : A →ₗ[ℂ] A :=
    { toFun := fun a => u.val * a * (u⁻¹).val
      map_add' := by
        intro a b
        simp only [mul_add, add_mul]
      map_smul' := by
        intro t a
        simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
  let q : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun l => MvPolynomial.X (l.comp c)) p
  have heval (a : A) :
      MvPolynomial.eval (fun l => l a) q = MvPolynomial.eval (fun l => l (c a)) p := by
    have hC : (MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l a)).comp MvPolynomial.C =
        RingHom.id ℂ := by
      apply RingHom.ext
      intro r
      exact MvPolynomial.eval_C r
    simp only [q, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_eval₂, hC,
      MvPolynomial.eval_X, LinearMap.comp_apply, MvPolynomial.eval₂_id]
  have hq (g : Aˣ) (hg : g ∈ G) : MvPolynomial.eval (fun l => l g.val) q = 0 := by
    rw [heval]
    exact hp (u * g * u⁻¹) (hu g hg)
  have hc : c 1 = 1 := by
    change u.val * 1 * (u⁻¹).val = 1
    rw [mul_one, Units.mul_inv]
  have hline (t : ℂ) : c (1 + t • X) = 1 + t • (u.val * X * (u⁻¹).val) := by
    rw [map_add, map_smul, hc] <;> rfl
  have hfun : (fun t : ℂ => MvPolynomial.eval (fun l => l (1 + t • X)) q) =
      (fun t : ℂ => MvPolynomial.eval (fun l => l (1 + t • (u.val * X * (u⁻¹).val))) p) := by
    funext t
    rw [heval, hline]
  have hd := hX q hq
  rw [hfun] at hd
  exact hd
