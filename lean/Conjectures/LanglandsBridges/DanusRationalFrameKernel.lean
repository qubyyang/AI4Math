import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Basic.ExistsUnique

theorem Conjectures.LanglandsBridges.DanusRationalFrameKernel : (by
  classical
  exact
    ∀ (G H : Type) [Group G] [Group H] (p : G →* H) (F : G →* G) (D : H →* H),
      Function.Surjective p → (∀ x, p (F x) = D (p x)) →
      (∀ a ∈ p.ker, ∃ k ∈ p.ker, k * (F k)⁻¹ = a) →
      ∀ y, D y = y →
        ∃ x, p x = y ∧ F x = x ∧
          ∀ z, ((p z = y ∧ F z = z) ↔ (∃! k, k ∈ p.ker ∧ F k = k ∧ z = x * k))) := by
  intro G H _ _ p F D hp hcomm hLang y hy
  obtain ⟨g, hg⟩ := hp y
  have hdiscrepancy : g⁻¹ * F g ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hcomm g, hg, hy, inv_mul_cancel]
  obtain ⟨k, hk, hkLang⟩ := hLang (g⁻¹ * F g) hdiscrepancy
  let x := g * k
  have hpx : p x = y := by
    change p (g * k) = y
    rw [map_mul, hg, MonoidHom.mem_ker.mp hk, mul_one]
  have hFx : F x = x := by
    calc
      F x = F g * F k := map_mul F g k
      _ = g * ((g⁻¹ * F g) * F k) := by rw [← mul_assoc, mul_inv_cancel_left]
      _ = x := by rw [← hkLang, inv_mul_cancel_right]
  refine ⟨x, hpx, hFx, ?_⟩
  intro z
  constructor
  · rintro ⟨hpz, hFz⟩
    refine ⟨x⁻¹ * z, ⟨?_, ?_, (mul_inv_cancel_left x z).symm⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, hpx, hpz, inv_mul_cancel]
    · rw [map_mul, map_inv, hFx, hFz]
    · intro j hj
      exact mul_left_cancel (hj.2.2.symm.trans (mul_inv_cancel_left x z).symm)
  · rintro ⟨j, ⟨hj, hFj, hz⟩, _⟩
    constructor
    · rw [hz, map_mul, hpx, MonoidHom.mem_ker.mp hj, mul_one]
    · rw [hz, map_mul, hFx, hFj]
