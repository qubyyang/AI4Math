import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Module.Submodule.Range

theorem Conjectures.LanglandsBridges.DanusHighestStalkRestriction : (by
  classical
  exact
    ∀ (k U V : Type) [Field k] [CharZero k] [AddCommGroup U] [Module k U]
      [AddCommGroup V] [Module k V] (r : U →ₗ[k] V)
      (A : Module.End k U) (B : Module.End k V),
      Function.Injective r → (∀ u, B (r u) = r (A u)) →
      LinearMap.range B ≤ LinearMap.range r →
      ∀ n : ℕ, (LinearMap.ker ((A - 2)^n)).map r = LinearMap.ker ((B - 2)^n)) := by
  classical
  intro k U V _ _ _ _ _ _ r A B hr intertwines range_le n
  have shift (u : U) : (B - 2) (r u) = r ((A - 2) u) := by
    simp only [LinearMap.sub_apply, Module.End.ofNat_apply, two_smul, map_sub, map_add,
      intertwines]
  have shift_pow (m : ℕ) (u : U) : ((B - 2) ^ m) (r u) = r (((A - 2) ^ m) u) := by
    induction m with
    | zero => simp only [pow_zero, one_apply_eq_self]
    | succ m ih => simp only [pow_succ', mul_apply_eq_comp, ih, shift]
  have mem_of_shift (v : V) (hv : (B - 2) v ∈ LinearMap.range r) :
      v ∈ LinearMap.range r := by
    have hBv : B v ∈ LinearMap.range r := range_le (LinearMap.mem_range_self B v)
    have hscalar : (2 : k) • v ∈ LinearMap.range r := by
      simpa only [LinearMap.sub_apply, Module.End.ofNat_apply, two_smul, sub_sub_cancel]
        using (LinearMap.range r).sub_mem hBv hv
    exact ((LinearMap.range r).smul_mem_iff (OfNat.ofNat_ne_zero 2 : (2 : k) ≠ 0)).mp hscalar
  have mem_of_power (m : ℕ) (v : V) (hv : ((B - 2) ^ m) v ∈ LinearMap.range r) :
      v ∈ LinearMap.range r := by
    induction m generalizing v with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hv
    | succ m ih =>
        apply mem_of_shift
        exact ih ((B - 2) v) (by simpa only [pow_succ, mul_apply_eq_comp] using hv)
  apply Submodule.ext
  intro v
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    apply LinearMap.mem_ker.mpr
    rw [shift_pow, LinearMap.mem_ker.mp hu, map_zero]
  · intro hv
    have hvzero := LinearMap.mem_ker.mp hv
    have hvr : v ∈ LinearMap.range r := mem_of_power n v (by
      rw [hvzero]
      exact (LinearMap.range r).zero_mem)
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hvr
    have hu : ((A - 2) ^ n) u = 0 := hr (by
      simpa only [shift_pow, map_zero] using hvzero)
    exact Submodule.mem_map.mpr ⟨u, LinearMap.mem_ker.mpr hu, rfl⟩
