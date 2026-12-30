import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Span.Defs

theorem Conjectures.LanglandsBridges.DanusMinusculeCentralSpan : (by
  classical
  exact
    ∀ (L I k V : Type) [AddCommGroup L] [Field k] [AddCommGroup V] [Module k V]
      (q : L →+ ℤ) (μ : I → L) (i₀ : I) (w : L →+ V),
      (∀ i, q (μ i) = q (μ i₀)) →
      AddSubgroup.closure {x | ∃ i j, x = μ i - μ j} = q.ker →
      (q (μ i₀) : k) ≠ 0 →
      Submodule.span k (Set.range w) = ⊤ →
      Submodule.span k (Set.range (w ∘ μ)) = ⊤) := by
  intro L I k V _ _ _ _ q μ i₀ w _ hclosure hne hspan
  let S : Submodule k V := Submodule.span k (Set.range (w ∘ μ))
  have hweight (i : I) : w (μ i) ∈ S :=
    Submodule.subset_span (s := Set.range (w ∘ μ)) ⟨i, rfl⟩
  have hker : q.ker ≤ S.toAddSubgroup.comap w := by
    rw [← hclosure]
    apply (AddSubgroup.closure_le _).2
    rintro x ⟨i, j, rfl⟩
    change w (μ i - μ j) ∈ S
    rw [map_sub]
    exact S.sub_mem (hweight i) (hweight j)
  change S = ⊤
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.2
  rintro y ⟨x, rfl⟩
  have hz : q (μ i₀) • x - q x • μ i₀ ∈ q.ker := by
    apply AddMonoidHom.mem_ker.2
    simp only [map_sub, map_zsmul, Int.zsmul_eq_mul, sub_eq_zero]
    exact mul_comm (q (μ i₀)) (q x)
  have hwz : w (q (μ i₀) • x - q x • μ i₀) ∈ S := hker hz
  have hdiff : (q (μ i₀) : k) • w x - (q x : k) • w (μ i₀) ∈ S := by
    simpa only [map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul k] using hwz
  have hbase : (q x : k) • w (μ i₀) ∈ S := S.smul_mem _ (hweight i₀)
  have hscaled : (q (μ i₀) : k) • w x ∈ S := by
    simpa only [sub_add_cancel] using S.add_mem hdiff hbase
  exact (S.smul_mem_iff hne).1 hscaled
