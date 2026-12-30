import Mathlib.RepresentationTheory.Basic

theorem Conjectures.LanglandsBridges.DanusLeviIdealInvariants : (by
  classical
  exact
    ∀ (k Γ M I : Type) [Field k] [Group Γ] [AddCommGroup M] [Module k M]
      (D : I → Type) [∀ i, AddCommGroup (D i)] [∀ i, Module k (D i)]
      (ρ : Representation k Γ M) (τ : ∀ i, Representation k Γ (D i))
      (Z : Submodule k M) (p : ∀ i, M →ₗ[k] D i)
      (e : ∀ i, D i →ₗ[k] M),
      (∀ i g x, p i (ρ g x) = τ i g (p i x)) →
      (∀ i g y, e i (τ i g y) = ρ g (e i y)) →
      (∀ i y, p i (e i y) = y) →
      (∀ x, x ∈ Z ↔ ∀ i, p i x = 0) →
      (∀ g x, x ∈ Z → ρ g x = x) →
      ((∀ x, (x ∈ Z ↔ ∀ g, ρ g x = x)) ↔
        (∀ i y, (∀ g, τ i g y = y) → y = 0))) := by
  intro k Γ M I _ _ _ _ D _ _ ρ τ Z p e hp he hsection hker hZ
  constructor
  · intro h i y hy
    have hfixed : ∀ g, ρ g (e i y) = e i y := by
      intro g
      calc
        ρ g (e i y) = e i (τ i g y) := (he i g y).symm
        _ = e i y := congrArg (fun z => e i z) (hy g)
    have hmem : e i y ∈ Z := (h (e i y)).mpr hfixed
    calc
      y = p i (e i y) := (hsection i y).symm
      _ = 0 := (hker (e i y)).mp hmem i
  · intro h x
    constructor
    · intro hx g
      exact hZ g x hx
    · intro hx
      apply (hker x).mpr
      intro i
      apply h i (p i x)
      intro g
      calc
        τ i g (p i x) = p i (ρ g x) := (hp i g x).symm
        _ = p i x := congrArg (fun z => p i z) (hx g)
