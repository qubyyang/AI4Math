import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

theorem Conjectures.LanglandsBridges.DanusSocleTestSaturation : (by
  classical
  exact
    ∀ (k I V : Type) [Field k] [Fintype I] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (d m a b r : I → ℕ)
      (S : I → Submodule k V),
      (∀ i, d i > 0 ∧ a i ≤ m i ∧ b i ≤ m i ∧ 2 * r i ≤ a i + b i) →
      (∑ i, d i * m i) = Module.finrank k V →
      (∑ i, d i * r i) = Module.finrank k V →
      (∀ i, Module.finrank k (S i) = d i * a i) → iSupIndep S →
      (∀ i, m i = r i ∧ a i = r i ∧ b i = r i) ∧ (⨆ i, S i) = ⊤) := by
  classical
  intro k I V _ _ _ _ _ d m a b r S hbounds hm hr hS hIndependent
  have hr_le_m (i : I) : r i ≤ m i := by
    obtain ⟨_, ha, hb, hab⟩ := hbounds i
    have htwice : 2 * r i ≤ 2 * m i := by
      simpa only [two_mul] using hab.trans (Nat.add_le_add ha hb)
    exact Nat.le_of_mul_le_mul_left htwice (by decide)
  have hmr (i : I) : m i = r i := by
    refine le_antisymm (le_of_not_gt ?_) (hr_le_m i)
    intro hi
    have hlt : (∑ j, d j * r j) < ∑ j, d j * m j :=
      Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_left (d j) (hr_le_m j))
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi (hbounds i).1⟩
    exact (ne_of_lt hlt) (hr.trans hm.symm)
  have hsaturated (i : I) : m i = r i ∧ a i = r i ∧ b i = r i := by
    obtain ⟨_, ha, hb, hab⟩ := hbounds i
    rw [hmr i] at ha hb
    rw [two_mul] at hab
    refine ⟨hmr i, le_antisymm ha ?_, le_antisymm hb ?_⟩
    · exact Nat.le_of_add_le_add_right (hab.trans (Nat.add_le_add_left hb (a i)))
    · exact Nat.le_of_add_le_add_left (hab.trans (Nat.add_le_add_right ha (b i)))
  have hInjective : Function.Injective (DirectSum.coeLinearMap S) :=
    hIndependent.dfinsupp_lsum_injective
  refine ⟨hsaturated, Submodule.eq_top_of_finrank_eq ?_⟩
  rw [← DirectSum.range_coeLinearMap (A := S), LinearMap.finrank_range_of_inj hInjective]
  calc
    Module.finrank k (DirectSum I (fun i => ↥(S i))) =
        ∑ i, Module.finrank k (S i) := Module.finrank_directSum k (fun i => ↥(S i))
    _ = ∑ i, d i * r i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hS i, (hsaturated i).2.1]
    _ = Module.finrank k V := hr
