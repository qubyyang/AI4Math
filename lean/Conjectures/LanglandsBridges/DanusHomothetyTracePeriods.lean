import Mathlib.Algebra.Group.Subgroup.Map

theorem Conjectures.LanglandsBridges.DanusHomothetyTracePeriods : (by
  classical
  exact
    ∀ (G A : Type) [Group G] (f : G → A) (φ : G ≃* G),
      (∀ g x, f (g*x*g⁻¹) = f x) → (∀ x, f (φ x) = f x) →
      ∃ N : Subgroup G, N.Normal ∧
        (∀ g, g ∈ N ↔ ∀ x, f (g*x) = f x) ∧ N.map φ.toMonoidHom = N) := by
  intro G A inst f φ hconj hφ
  let N : Subgroup G :=
    { carrier := {g | ∀ x, f (g * x) = f x}
      one_mem' := by
        change ∀ x, f (1 * x) = f x
        intro x
        rw [one_mul]
      mul_mem' := by
        intro g h hg hh
        change ∀ x, f (g * x) = f x at hg
        change ∀ x, f (h * x) = f x at hh
        change ∀ x, f ((g * h) * x) = f x
        intro x
        rw [mul_assoc, hg (h * x), hh x]
      inv_mem' := by
        intro g hg
        change ∀ x, f (g * x) = f x at hg
        change ∀ x, f (g⁻¹ * x) = f x
        intro x
        simpa only [← mul_assoc, mul_inv_cancel, one_mul] using (hg (g⁻¹ * x)).symm }
  have preserves_period (e : G ≃* G) (he : ∀ x, f (e x) = f x) {g : G}
      (hg : g ∈ N) : e g ∈ N := by
    change ∀ x, f (g * x) = f x at hg
    change ∀ x, f (e g * x) = f x
    intro x
    calc
      f (e g * x) = f (e (g * e.symm x)) := by rw [map_mul e, e.apply_symm_apply]
      _ = f (g * e.symm x) := he _
      _ = f (e.symm x) := hg _
      _ = f x := by simpa only [e.apply_symm_apply] using (he (e.symm x)).symm
  have hsymm (x : G) : f (φ.symm x) = f x := by
    simpa only [φ.apply_symm_apply] using (hφ (φ.symm x)).symm
  refine ⟨N, ?_, fun _ => Iff.rfl, ?_⟩
  · refine ⟨?_⟩
    intro n hn g
    change ∀ x, f (n * x) = f x at hn
    change ∀ x, f ((g * n * g⁻¹) * x) = f x
    intro x
    calc
      f (g * n * g⁻¹ * x) = f (g * (n * (g⁻¹ * x * g)) * g⁻¹) := by
        simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = f (n * (g⁻¹ * x * g)) := hconj g _
      _ = f (g⁻¹ * x * g) := hn _
      _ = f x := by simpa only [inv_inv] using hconj (g⁻¹) x
  · apply Subgroup.ext
    intro g
    rw [Subgroup.mem_map_equiv]
    constructor
    · intro hg
      simpa only [φ.apply_symm_apply] using preserves_period φ hφ hg
    · intro hg
      exact preserves_period φ.symm hsymm hg
