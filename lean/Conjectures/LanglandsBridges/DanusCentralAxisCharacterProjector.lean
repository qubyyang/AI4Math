import Mathlib.RepresentationTheory.Basic

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusCentralAxisCharacterProjector : (by
  classical
  exact
    ∀ (k V W : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      [AddCommGroup W] [Module k W] (G : Type) [CommGroup G] [Fintype G]
      (ρ : Representation k G V) (χ : G →* kˣ) (r : V →ₗ[k] W) (a : G),
      χ a ≠ 1 → (∀ v, r (ρ a v) = r v) →
      let P := (Fintype.card G : k)⁻¹ • ∑ g, (χ g).val⁻¹ • ρ g
      P * P = P ∧ (∀ v, (P v = v ↔ (∀ g, ρ g v = (χ g).val • v))) ∧
        r.comp P = 0) := by
  classical
  intro k V W _ _ _ _ _ _ G _ _ ρ χ r a hχ hr
  let P : V →ₗ[k] V := (Fintype.card G : k)⁻¹ • ∑ g, (χ g).val⁻¹ • ρ g
  change P * P = P ∧ (∀ v, (P v = v ↔ ∀ g, ρ g v = (χ g).val • v)) ∧ r.comp P = 0
  have hcard : (Fintype.card G : k) ≠ 0 := by
    letI : Nonempty G := ⟨1⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hP (v : V) (h : G) : ρ h (P v) = (χ h).val • P v := by
    have hcoeff (g : G) : (χ g).val⁻¹ = (χ h).val * (χ (h * g)).val⁻¹ := by
      have hne : (χ (h * g)).val ≠ 0 := Units.ne_zero _
      apply (eq_mul_inv_iff_mul_eq₀ hne).2
      rw [map_mul χ h g, Units.val_mul, mul_comm (χ h).val (χ g).val, ← mul_assoc,
        inv_mul_cancel₀ (Units.ne_zero (χ g)), one_mul]
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    rw [smul_comm (χ h).val (Fintype.card G : k)⁻¹]
    refine congrArg (fun x : V => (Fintype.card G : k)⁻¹ • x) ?_
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
    intro g
    change (χ g).val⁻¹ • ρ h (ρ g v) =
      (χ h).val • ((χ (h * g)).val⁻¹ • ρ (h * g) v)
    rw [map_mul ρ h g, mul_apply_eq_comp, smul_smul, hcoeff g]
  have hfixed (v : V) (hv : ∀ g : G, ρ g v = (χ g).val • v) : P v = v := by
    have hterm (g : G) : (χ g).val⁻¹ • ρ g v = v := by
      rw [hv g, smul_smul, inv_mul_cancel₀ (Units.ne_zero (χ g)), one_smul]
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    change P (P v) = P v
    exact hfixed (P v) (hP v)
  · intro v
    constructor
    · intro hv g
      simpa only [hv] using hP v g
    · exact hfixed v
  · apply LinearMap.ext
    intro v
    change r (P v) = 0
    have h : (χ a).val • r (P v) = r (P v) := by
      calc
        (χ a).val • r (P v) = r (ρ a (P v)) := by rw [hP v a, map_smul]
        _ = r (P v) := hr (P v)
    have hne : (χ a).val - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      intro heq
      apply hχ
      exact Units.val_injective (show (χ a).val = (1 : kˣ).val from heq)
    apply (smul_eq_zero_iff_right hne).mp
    rw [sub_smul, one_smul, h, sub_self]
