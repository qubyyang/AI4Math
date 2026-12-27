import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Basic.Complex.Basic

/-- The discriminant-character step in the manuscript's classical descent section
(`07-classical-descent/paper.md`): the pointwise identity of squares makes the
normalized character `d / w^n` square to the trivial character. -/
theorem Conjectures.Langlands.DiscriminantCharacter : (by
  classical
  exact ∀ (G : Type) [Group G] (n : ℕ) (d w : G →* ℂˣ), (∀ g, d g ^ 2=w g ^ (2*n)) → (d / w^n)^2=1) := by
  intro G _ n d w h
  apply MonoidHom.ext
  intro g
  simp only [MonoidHom.pow_apply, MonoidHom.div_apply, MonoidHom.one_apply]
  rw [div_pow, ← pow_mul, Nat.mul_comm n 2, h g]
  simp
