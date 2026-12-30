import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Topology.Closure
import Mathlib.Topology.Connected.Clopen

theorem Conjectures.LanglandsBridges.DanusConnectedFramingOrbit : (by
  classical
  exact
    ∀ (G : Type) [Group G] [TopologicalSpace G] [ConnectedSpace G] (F : G →* G),
      (∀ b, IsOpen (Set.range (fun x => x⁻¹ * b * F x))) →
      (∀ b c : G, ∃ x, x⁻¹ * b * F x = c) ∧
      (∀ b : G, ∃ y, b = y⁻¹ * F y) ∧
      ∀ b c : G, ∃ y : G, y⁻¹ * b * F y = c ∧
        ∃ e : {x : G // b * F x * b⁻¹ = x} ≃ {x : G // x⁻¹ * b * F x = c},
          (∀ x, (e x).val = x.val * y) ∧ ∀ t, (e.symm t).val = t.val * y⁻¹) := by
  classical
  intro G _ _ _ F hopen
  let twist (b x : G) : G := x⁻¹ * b * F x
  let orbit (b : G) : Set G := Set.range (twist b)
  have twist_one (b : G) : twist b 1 = b := by
    simp only [twist, inv_one, one_mul, map_one, mul_one]
  have twist_mul (b x y : G) : twist b (x * y) = twist (twist b x) y := by
    simp only [twist, mul_inv_rev, map_mul, mul_assoc]
  have twist_inv (b x : G) : twist (twist b x) x⁻¹ = b := by
    rw [← twist_mul, mul_inv_cancel, twist_one]
  have mem_orbit_self (b : G) : b ∈ orbit b := by
    change ∃ x : G, twist b x = b
    exact ⟨1, twist_one b⟩
  have transitive : ∀ b c : G, ∃ x : G, twist b x = c := by
    intro b c
    have hclosed : IsClosed (orbit b) := by
      apply isOpen_compl_iff.mp
      apply isOpen_iff_forall_mem_open.mpr
      intro d hd
      refine ⟨orbit d, ?_, hopen d, mem_orbit_self d⟩
      intro z hz
      change z ∉ orbit b
      intro hzb
      obtain ⟨x, hx⟩ : ∃ x : G, twist d x = z := hz
      obtain ⟨w, hw⟩ : ∃ w : G, twist b w = z := hzb
      change d ∉ orbit b at hd
      apply hd
      change ∃ u : G, twist b u = d
      refine ⟨w * x⁻¹, ?_⟩
      rw [twist_mul, hw, ← hx, twist_inv]
    have huniv : orbit b = Set.univ :=
      IsClopen.eq_univ ⟨hclosed, hopen b⟩ ⟨b, mem_orbit_self b⟩
    have hc : c ∈ orbit b := huniv.symm ▸ Set.mem_univ c
    exact hc
  refine ⟨transitive, ?_, ?_⟩
  · intro b
    obtain ⟨y, hy⟩ := transitive 1 b
    exact ⟨y, by simpa only [twist, mul_one] using hy.symm⟩
  · intro b c
    obtain ⟨y, hy⟩ := transitive b c
    have fixed_iff (x : G) : b * F x * b⁻¹ = x ↔ twist b x = b := by
      change b * F x * b⁻¹ = x ↔ x⁻¹ * b * F x = b
      rw [mul_assoc (x⁻¹) b (F x), mul_inv_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul]
    let e : {x : G // b * F x * b⁻¹ = x} ≃ {x : G // x⁻¹ * b * F x = c} :=
      { toFun := fun x => ⟨x.val * y, by
          change twist b (x.val * y) = c
          rw [twist_mul, (fixed_iff x.val).mp x.property, hy]⟩
        invFun := fun t => ⟨t.val * y⁻¹, by
          apply (fixed_iff (t.val * y⁻¹)).mpr
          have ht : twist b t.val = c := t.property
          rw [twist_mul, ht, ← hy, twist_inv]⟩
        left_inv := by
          intro x
          apply Subtype.ext
          exact mul_inv_cancel_right x.val y
        right_inv := by
          intro t
          apply Subtype.ext
          exact inv_mul_cancel_right t.val y }
    exact ⟨y, hy, e, (fun _ => rfl), fun _ => rfl⟩
