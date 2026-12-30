import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Prod

theorem Conjectures.LanglandsBridges.DanusOddCoefficientIdeal : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [CharP R 2] (t : R) (h i : R × R),
      let mul := fun a b : R × R => (a.1*b.1+t*a.2*b.2, a.1*b.2+a.2*b.1)
      Submodule.span R ({(1,0),h,i,mul h i} : Set (R × R)) =
        (Submodule.span R ({h.2,i.2} : Set R)).comap (LinearMap.snd R R R)) := by
  intro R _ _ t h i
  let product : R × R := (h.1 * i.1 + t * h.2 * i.2, h.1 * i.2 + h.2 * i.1)
  let generators : Set (R × R) := {(1, 0), h, i, product}
  let S := Submodule.span R generators
  let I := Submodule.span R ({h.2, i.2} : Set R)
  change S = I.comap (LinearMap.snd R R R)
  have hhOdd : h.2 ∈ I := Submodule.subset_span (by simp)
  have hiOdd : i.2 ∈ I := Submodule.subset_span (by simp)
  apply le_antisymm
  · change Submodule.span R generators ≤ I.comap (LinearMap.snd R R R)
    apply Submodule.span_le.mpr
    intro p hp
    change p.2 ∈ I
    simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact I.zero_mem
    · exact hhOdd
    · exact hiOdd
    · change h.1 * i.2 + h.2 * i.1 ∈ I
      rw [mul_comm h.2 i.1]
      exact I.add_mem (I.smul_mem h.1 hiOdd) (I.smul_mem i.1 hhOdd)
  · have hone : (1, 0) ∈ S := Submodule.subset_span (by simp [generators])
    have heven (a : R) : (a, 0) ∈ S := by
      have hs := S.smul_mem a hone
      change (a * 1, a * 0) ∈ S at hs
      simpa only [mul_one, mul_zero] using hs
    have stripEven (p : R × R) (hp : p ∈ S) : (0, p.2) ∈ S := by
      have hs := S.sub_mem hp (heven p.1)
      change (p.1 - p.1, p.2 - 0) ∈ S at hs
      simpa only [sub_self, sub_zero] using hs
    have odd_le : I ≤ S.comap (LinearMap.inr R R R) := by
      change Submodule.span R ({h.2, i.2} : Set R) ≤ S.comap (LinearMap.inr R R R)
      apply Submodule.span_le.mpr
      intro b hb
      change (0, b) ∈ S
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · exact stripEven h (Submodule.subset_span (by simp [generators]))
      · exact stripEven i (Submodule.subset_span (by simp [generators]))
    rintro ⟨a, b⟩ hab
    change b ∈ I at hab
    have hb : (0, b) ∈ S := odd_le hab
    have hs := S.add_mem (heven a) hb
    change (a + 0, 0 + b) ∈ S at hs
    simpa only [add_zero, zero_add] using hs
