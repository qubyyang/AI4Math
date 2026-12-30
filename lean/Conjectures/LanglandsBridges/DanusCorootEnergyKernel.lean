import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic

theorem Conjectures.LanglandsBridges.DanusCorootEnergyKernel : (by
  classical
  exact
    ∀ (I V : Type) [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (H E F : I → Module.End ℝ V),
      (∀ i x y, inner ℝ (H i x) y = inner ℝ x (H i y)) →
      (∀ i x y, inner ℝ (E i x) y = inner ℝ x (F i y)) →
      let P := ∑ i, (H i * H i + E i * F i + F i * E i)
      ∀ x : V, (P x = 0 ↔ ∀ i, H i x = 0 ∧ E i x = 0 ∧ F i x = 0)) := by
  classical
  intro I V _ _ _ H E F hH hEF
  dsimp only
  intro x
  let summand (i : I) : V := H i (H i x) + E i (F i x) + F i (E i x)
  let energy (i : I) : ℝ :=
    inner ℝ (H i x) (H i x) + inner ℝ (F i x) (F i x) + inner ℝ (E i x) (E i x)
  have hEval : (∑ i, (H i * H i + E i * F i + F i * E i)) x = ∑ i, summand i := by
    let eval : Module.End ℝ V →+ V :=
      { toFun := fun A => A x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact map_sum eval (fun i : I => H i * H i + E i * F i + F i * E i) Finset.univ
  have hEnergy :
      inner ℝ ((∑ i, (H i * H i + E i * F i + F i * E i)) x) x = ∑ i, energy i := by
    rw [hEval, sum_inner]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [summand, energy]
    rw [inner_add_left, inner_add_left, hH i (H i x) x, hEF i (F i x) x,
      real_inner_comm x (F i (E i x)), ← hEF i x (E i x)]
  constructor
  · intro hx i
    have hsum : (∑ j, energy j) = 0 := by
      rw [← hEnergy, hx, inner_zero_left]
    have hnonneg : ∀ j ∈ (Finset.univ : Finset I), 0 ≤ energy j := by
      intro j _
      dsimp only [energy]
      exact add_nonneg (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)
        real_inner_self_nonneg
    have hi : energy i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
    dsimp only [energy] at hi
    have hHnonneg : 0 ≤ inner ℝ (H i x) (H i x) := real_inner_self_nonneg
    have hFnonneg : 0 ≤ inner ℝ (F i x) (F i x) := real_inner_self_nonneg
    have hEnonneg : 0 ≤ inner ℝ (E i x) (E i x) := real_inner_self_nonneg
    obtain ⟨hHF, hEzero⟩ :=
      (add_eq_zero_iff_of_nonneg (add_nonneg hHnonneg hFnonneg) hEnonneg).mp hi
    obtain ⟨hHzero, hFzero⟩ := (add_eq_zero_iff_of_nonneg hHnonneg hFnonneg).mp hHF
    exact ⟨inner_self_eq_zero.mp hHzero, inner_self_eq_zero.mp hEzero,
      inner_self_eq_zero.mp hFzero⟩
  · intro hx
    rw [hEval]
    refine Finset.sum_eq_zero ?_
    intro i _
    obtain ⟨hiH, hiE, hiF⟩ := hx i
    simp [summand, hiH, hiE, hiF]
