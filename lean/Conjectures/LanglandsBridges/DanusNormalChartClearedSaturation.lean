import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.Ideal.Span

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusNormalChartClearedSaturation : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] [Fintype I] (t B d w r : I → R),
      let F := fun i => B i - r i * d i - (r i)^2 * w i
      let T := ∏ i, t i
      let J := Ideal.span (Set.range F)
      let K := Ideal.span (Set.range fun i => t i ^ 2 * F i)
      (∀ x : R, T*x ∈ J → x ∈ J) →
      ∀ x : R, ((∃ n : ℕ, T^n * x ∈ K) ↔ (x ∈ J))) := by
  classical
  intro R I hR hI t B d w r F T J K hcancel x
  have hKJ : K ≤ J := by
    change Ideal.span (Set.range fun i => t i ^ 2 * F i) ≤ J
    apply Ideal.span_le.mpr
    intro y hy
    obtain ⟨i, rfl⟩ := Set.mem_range.mp hy
    have hi : F i ∈ J := Ideal.subset_span (Set.mem_range_self (f := F) i)
    exact J.mul_mem_left (t i ^ 2) hi
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx
    have cancelPowers : ∀ m : ℕ, T ^ m * x ∈ J → x ∈ J := by
      intro m
      induction m with
      | zero =>
          intro hm
          simpa only [pow_zero, one_mul] using hm
      | succ m ih =>
          intro hm
          apply ih
          apply hcancel
          simpa only [pow_succ', mul_assoc] using hm
    exact cancelPowers n (hKJ hn)
  · intro hx
    refine ⟨2, ?_⟩
    refine Submodule.span_induction (R := R) (s := Set.range F)
      (p := fun y _ => T ^ 2 * y ∈ K) ?_ ?_ ?_ ?_ hx
    · intro y hy
      obtain ⟨i, rfl⟩ := Set.mem_range.mp hy
      let u : R := ∏ j ∈ Finset.univ.erase i, t j
      have hT : t i * u = T := Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i)
      have hi : t i ^ 2 * F i ∈ K :=
        Ideal.subset_span (Set.mem_range_self (f := fun j => t j ^ 2 * F j) i)
      rw [← hT, mul_pow, mul_comm (t i ^ 2) (u ^ 2), mul_assoc]
      exact K.mul_mem_left (u ^ 2) hi
    · simpa only [mul_zero] using K.zero_mem
    · intro y z _ _ hy hz
      rw [mul_add]
      exact K.add_mem hy hz
    · intro a y _ hy
      change T ^ 2 * (a * y) ∈ K
      rw [mul_left_comm (T ^ 2) a y]
      exact K.mul_mem_left a hy
