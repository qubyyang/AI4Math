import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Basic

theorem Conjectures.LanglandsBridges.DanusCentralIsogenyCommutator : (by
  classical
  exact
    ∀ (D B : Type) [Group D] [TopologicalSpace D] [T1Space D] [Group B]
      (p : D →* B) (D₀ T : Subgroup D) (S : Set D),
      S.Nonempty → T ≤ D₀ → IsPreconnected (T : Set D) →
      Set.Finite ((D₀ ⊓ p.ker : Subgroup D) : Set D) →
      (∀ s ∈ S, ∀ x ∈ D₀, s * x * s⁻¹ ∈ D₀) →
      (∀ s ∈ S, ContinuousOn (fun x => s * x * s⁻¹ * x⁻¹) (T : Set D)) →
      T.map p ≤ Subgroup.centralizer (p '' S) →
      T ≤ Subgroup.centralizer S ∧
        (Subgroup.centralizer S ⊓ p.ker : Subgroup D) =
          ⨅ s : ↥S, (Subgroup.centralizer ({s.val} : Set D) ⊓ p.ker : Subgroup D)) := by
  intro D B _ _ _ _ p D₀ T S hS hTD hT hfinite hconj hcont hmap
  constructor
  · intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro s hs
    have hmaps : Set.MapsTo (fun y : D => s * y * s⁻¹ * y⁻¹)
        (T : Set D) ((D₀ ⊓ p.ker : Subgroup D) : Set D) := by
      intro y hy
      change s * y * s⁻¹ * y⁻¹ ∈ D₀ ⊓ p.ker
      refine Subgroup.mem_inf.mpr
        ⟨D₀.mul_mem (hconj s hs y (hTD hy)) (D₀.inv_mem (hTD hy)), ?_⟩
      have hcomm : p s * p y = p y * p s :=
        Subgroup.mem_centralizer_iff.mp (hmap (Subgroup.mem_map_of_mem p hy))
          (p s) (Set.mem_image_of_mem (p : D → B) hs)
      apply MonoidHom.mem_ker.mpr
      simp only [map_mul, map_inv]
      rw [hcomm, mul_inv_cancel_right, mul_inv_cancel]
    have hcommutator : s * x * s⁻¹ * x⁻¹ = 1 := by
      simpa only [mul_one, inv_one, mul_inv_cancel] using
        hT.constant_of_mapsTo hfinite.isDiscrete (hcont s hs) hmaps hx T.one_mem
    have hconjugate : s * x * s⁻¹ = x := by
      simpa only [one_mul] using mul_inv_eq_iff_eq_mul.mp hcommutator
    exact mul_inv_eq_iff_eq_mul.mp hconjugate
  · apply SetLike.ext
    intro x
    rw [Subgroup.mem_inf, Subgroup.mem_iInf]
    constructor
    · rintro ⟨hx, hker⟩ s
      exact Subgroup.mem_inf.mpr
        ⟨Subgroup.centralizer_le (Set.singleton_subset_iff.mpr s.property) hx, hker⟩
    · intro hx
      obtain ⟨s, hs⟩ := hS
      refine ⟨Subgroup.mem_centralizer_iff.mpr ?_, (Subgroup.mem_inf.mp (hx ⟨s, hs⟩)).2⟩
      intro t ht
      exact Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp (hx ⟨t, ht⟩)).1
        t (Set.mem_singleton t)
