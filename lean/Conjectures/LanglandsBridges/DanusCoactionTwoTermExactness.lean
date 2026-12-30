import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Submodule.Range

theorem Conjectures.LanglandsBridges.DanusCoactionTwoTermExactness : (by
  classical
  exact
    ∀ (k : Type) [Field k] (T U : ℕ → Type)
      [∀ i, AddCommGroup (T i)] [∀ i, Module k (T i)]
      [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
      (d : ∀ i, T (i+1) →ₗ[k] T i) (b : ∀ i, U (i+1) →ₗ[k] U i)
      (p : ∀ i, U i →ₗ[k] T i),
      Function.Surjective (d 0) →
      (∀ i, LinearMap.range (d (i+1)) = LinearMap.ker (d i)) →
      (∀ i, b (i+1) = 0) → (∀ i, Function.Surjective (p (i+1))) →
      (∀ i x, d i (p (i+1) x) = p i (b i x)) →
      Function.Bijective (d 0) ∧ (∀ i, Subsingleton (T (i+2)))) := by
  intro k _ T U _ _ _ _ d b p hSurj hExact hb hp hIntertwine
  have higherZero (i : ℕ) (x : T (i + 1 + 1)) : d (i + 1) x = 0 := by
    obtain ⟨y, hy⟩ := hp (i + 1) x
    rw [← hy, hIntertwine (i + 1) y, hb i, LinearMap.zero_apply, (p (i + 1)).map_zero]
  have kernelZero (i : ℕ) (x : T (i + 1)) (hx : d i x = 0) : x = 0 := by
    have hxRange : x ∈ LinearMap.range (d (i + 1)) := by
      rw [hExact i]
      exact LinearMap.mem_ker.mpr hx
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hxRange
    exact hy.symm.trans (higherZero i y)
  have hInjective : Function.Injective (d 0) :=
    (LinearMap.ker_eq_bot (f := d 0)).mp
      ((LinearMap.ker_eq_bot' (f := d 0)).mpr (kernelZero 0))
  refine ⟨⟨hInjective, hSurj⟩, ?_⟩
  intro i
  exact ⟨fun x y => (kernelZero (i + 1) x (higherZero i x)).trans
    (kernelZero (i + 1) y (higherZero i y)).symm⟩
