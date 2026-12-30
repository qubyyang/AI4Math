import Mathlib.Algebra.Group.Subgroup.Ker

theorem Conjectures.LanglandsBridges.DanusEnvelopeLevelSurjection : (by
  classical
  exact
    ∀ (B H D E : Type) [Group B] [Group H] [Group D] [Group E]
      (b : B →* H) (r : B →* D) (s : H →* E) (q : D →* E),
      Function.Surjective b → (∀ x, s (b x) = q (r x)) →
      (r.ker.map b = s.ker ↔ q.ker ⊓ r.range = b.ker.map r)) := by
  intro B H D E _ _ _ _ b r s q hb hcomm
  constructor
  · intro h
    apply Subgroup.ext
    intro d
    rw [Subgroup.mem_inf, Subgroup.mem_map]
    constructor
    · rintro ⟨hd, hrd⟩
      obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp hrd
      have hbx : b x ∈ s.ker := MonoidHom.mem_ker.mpr (by
        rw [hcomm x, hx]
        exact MonoidHom.mem_ker.mp hd)
      rw [← h] at hbx
      obtain ⟨y, hy, hby⟩ := Subgroup.mem_map.mp hbx
      refine ⟨x / y, MonoidHom.mem_ker.mpr ?_, ?_⟩
      · rw [b.map_div, hby, div_self']
      · rw [r.map_div, MonoidHom.mem_ker.mp hy, div_one, hx]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨MonoidHom.mem_ker.mpr ?_, MonoidHom.mem_range.mpr ⟨x, rfl⟩⟩
      rw [← hcomm x, MonoidHom.mem_ker.mp hx, map_one s]
  · intro h
    apply Subgroup.ext
    intro z
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      apply MonoidHom.mem_ker.mpr
      rw [hcomm x, MonoidHom.mem_ker.mp hx, map_one q]
    · intro hz
      obtain ⟨x, hx⟩ := hb z
      have hqrx : r x ∈ q.ker := MonoidHom.mem_ker.mpr (by
        rw [← hcomm x, hx]
        exact MonoidHom.mem_ker.mp hz)
      have hrx : r x ∈ q.ker ⊓ r.range :=
        Subgroup.mem_inf.mpr ⟨hqrx, MonoidHom.mem_range.mpr ⟨x, rfl⟩⟩
      rw [h] at hrx
      obtain ⟨y, hy, hry⟩ := Subgroup.mem_map.mp hrx
      refine ⟨x / y, MonoidHom.mem_ker.mpr ?_, ?_⟩
      · rw [r.map_div, hry, div_self']
      · rw [b.map_div, MonoidHom.mem_ker.mp hy, div_one, hx]
