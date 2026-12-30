import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Ring.Divisibility.Basic

theorem Conjectures.LanglandsBridges.DanusLeviErasureCriterion : (by
  classical
  exact
    ∀ (R V L I : Type) [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup L] [Module R L]
      (π : V →ₗ[R] L) (s : L →ₗ[R] V) (f : V →ₗ[R] R)
      (t : R) (n : ℕ) (d : I → ℕ) (x y : I → V),
      (∀ u, π (s u) = u) → LinearMap.ker π ≤ LinearMap.ker f →
      (∀ i, d i ≤ n) → (∀ i, ∃ v, x i - y i = t ^ n • v) →
      (∃! g : L →ₗ[R] R, g.comp π = f) ∧
      (∀ i, (t ^ d i ∣ f (x i) ↔ t ^ d i ∣ f (s (π (y i))))) ∧
      ∀ s' : L →ₗ[R] V, (∀ u, π (s' u) = u) → f.comp s' = f.comp s) := by
  intro R V L I _ _ _ _ _ π s f t n d x y hs hker hle hxy
  have hdesc (v : V) : f (s (π v)) = f v := by
    have hv : v - s (π v) ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, π.map_sub, hs (π v), sub_self]
    have hzero : f (v - s (π v)) = 0 := LinearMap.mem_ker.mp (hker hv)
    rw [f.map_sub, sub_eq_zero] at hzero
    exact hzero.symm
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨f.comp s, ?_, ?_⟩
    · apply LinearMap.ext
      exact hdesc
    · intro g hg
      apply LinearMap.ext
      intro u
      simpa only [LinearMap.comp_apply, hs u] using LinearMap.congr_fun hg (s u)
  · intro i
    rw [hdesc (y i)]
    obtain ⟨v, hv⟩ := hxy i
    have hdiff : t ^ d i ∣ f (x i) - f (y i) := by
      rw [← f.map_sub, hv, f.map_smul, smul_eq_mul]
      exact (pow_dvd_pow t (hle i)).trans (dvd_mul_right (t ^ n) (f v))
    constructor
    · intro hx
      simpa only [sub_sub_cancel] using dvd_sub hx hdiff
    · intro hy
      simpa only [sub_add_cancel] using dvd_add hdiff hy
  · intro s' hs'
    apply LinearMap.ext
    intro u
    simpa only [LinearMap.comp_apply, hs' u] using (hdesc (s' u)).symm
