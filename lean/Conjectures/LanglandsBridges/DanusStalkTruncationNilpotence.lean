import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Lattice

theorem Conjectures.LanglandsBridges.DanusStalkTruncationNilpotence : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
      (F : ℕ → Submodule k V) (n : ℕ) (A : Module.End k V) (c : k),
      F 0 = ⊥ → F n = ⊤ →
      (∀ i < n, ∀ x ∈ F (i+1), A x - c • x ∈ F i) →
      (A - c • 1)^n = 0 ∧
      ∀ (W : Type) [AddCommGroup W] [Module k W]
        (p : V →ₗ[k] W) (B : Module.End k W), Function.Surjective p →
        p.comp A = B.comp p → (B - c • 1)^n = 0) := by
  intro k V _ _ _ F n A c hzero htop hstep
  let E : Module.End k V := A - c • 1
  have hkill : ∀ i ≤ n, ∀ x ∈ F i, (E ^ i) x = 0 := by
    intro i
    induction i with
    | zero =>
        intro _ x hx
        rw [hzero] at hx
        simpa only [pow_zero, Module.End.one_eq_id, LinearMap.id_apply] using
          (Submodule.mem_bot k).mp hx
    | succ i ih =>
        intro hi x hx
        have hi' : i < n := hi
        have hx' : E x ∈ F i := by
          simpa only [E, LinearMap.sub_apply, LinearMap.smul_apply,
            Module.End.one_eq_id, LinearMap.id_apply] using hstep i hi' x hx
        change (E ^ (i + 1)) x = 0
        rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
        exact ih (Nat.le_of_lt hi') (E x) hx'
  have hE : E ^ n = 0 := by
    apply LinearMap.ext
    intro x
    have hx : x ∈ F n := by
      rw [htop]
      exact Submodule.mem_top
    simpa only [LinearMap.zero_apply] using hkill n le_rfl x hx
  refine ⟨hE, ?_⟩
  intro W _ _ p B hp hAB
  let D : Module.End k W := B - c • 1
  change D ^ n = 0
  have hcomm (x : V) : p (E x) = D (p x) := by
    have hAx : p (A x) = B (p x) := by
      simpa only [LinearMap.comp_apply] using LinearMap.congr_fun hAB x
    simp only [E, D, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_eq_id, LinearMap.id_apply, p.map_sub, p.map_smul, hAx]
  have hcommPow (i : ℕ) (x : V) : p ((E ^ i) x) = (D ^ i) (p x) := by
    induction i generalizing x with
    | zero => simp only [pow_zero, Module.End.one_eq_id, LinearMap.id_apply]
    | succ i ih =>
        change p ((E ^ (i + 1)) x) = (D ^ (i + 1)) (p x)
        simp only [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
        rw [ih, hcomm]
  apply LinearMap.ext
  intro w
  obtain ⟨x, rfl⟩ := hp w
  rw [← hcommPow n x, hE]
  simp only [LinearMap.zero_apply, p.map_zero]
