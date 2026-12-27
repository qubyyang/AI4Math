import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Set.Finite.Basic

/-- The finite commutator-lift criterion for the elliptic image in the nonlinear
transfer manuscript (`05-nonlinear-transfer/paper.md`). A centralizing element
in the target lifts by surjectivity, and the lift's commutators land in the kernel.
Thus the target centralizer is contained in the image of the given finite set. -/
theorem Conjectures.Langlands.EllipticImage : (by
  classical
  exact ∀ (G H : Type) [Group G] [Group H] (W : Type) [Group W] (f : G →* H) (σ : W →* G), Function.Surjective f → {x : G | ∀ w, x*σ w*x⁻¹*(σ w)⁻¹ ∈ f.ker}.Finite → {y : H | ∀ w, Commute y (f (σ w))}.Finite) := by
  intro G H _ _ W _ f σ hf hfinite
  refine (hfinite.image (f : G → H)).subset ?_
  intro y hy
  obtain ⟨x, hxy⟩ := hf y
  refine ⟨x, ?_, hxy⟩
  intro w
  have hcomm : y * f (σ w) = f (σ w) * y := hy w
  rw [MonoidHom.mem_ker]
  simp only [map_mul, map_inv, hxy]
  rw [hcomm]
  simp [mul_assoc]
