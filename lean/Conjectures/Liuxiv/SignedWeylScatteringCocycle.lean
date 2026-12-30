import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Basic

open scoped BigOperators

theorem Conjectures.Liuxiv.SignedWeylScatteringCocycle : (∀ (W I : Type) [Group W] [Fintype W] [Fintype I]
    (p : W → Equiv.Perm I) (neg : W → I → Bool)
    (g : ℕ) (A B : Polynomial ℂ) (r : I → Polynomial ℂ),
  (∀ u v i, p (u * v) i = p u (p v i)) →
  (∀ u v i, neg (u * v) i = Bool.xor (neg u (p v i)) (neg v i)) →
  A.eval 0 ≠ 0 → B.eval 0 ≠ 0 → B.natDegree ≤ 1 + 2 * g →
  (∀ i, (r i).eval 0 = 0) →
  let f := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  let a := fun i => f (A.comp (r i)) / f (B.comp (r i))
  let act := fun (w : W) (y : I → RatFunc ℂ) (j : I) =>
    let i := (p w).symm j
    if neg w i then (y i)⁻¹ else y i
  let M := fun (w : W) (y : I → RatFunc ℂ) => ∏ i, if neg w i then y i else 1
  let D := ∏ i, B.comp (r i)
  D.eval 0 ≠ 0 ∧ D.natDegree ≤ (1 + 2 * g) * ∑ i, (r i).natDegree ∧
  (∀ u v, act (u * v) a = act u (act v a) ∧
    M (u * v) a = M u (act v a) * M v a) ∧
  ∀ w, M w a ≠ 0 ∧ (M w a).denom ∣ D ∧
    (M w a).denom.natDegree ≤ (1 + 2 * g) * ∑ i, (r i).natDegree) := by
  intro W I _ _ _ p neg g A B r hp hneg hA hB hBdegree hr f a act M D
  have hcomp (P : Polynomial ℂ) (hP : P.eval 0 ≠ 0) (i : I) :
      (P.comp (r i)).eval 0 ≠ 0 := by
    simpa only [Polynomial.eval_comp, hr i] using hP
  have hf (q : Polynomial ℂ) (hq : q.eval 0 ≠ 0) : f q ≠ 0 := by
    intro h
    have heq : f q = f 0 := h.trans (map_zero f).symm
    have hz : q = 0 := RatFunc.algebraMap_injective ℂ heq
    exact hq (by simp [hz])
  have ha (i : I) : a i ≠ 0 :=
    div_ne_zero (hf _ (hcomp A hA i)) (hf _ (hcomp B hB i))
  have hDeval : D.eval 0 ≠ 0 := by
    change (∏ i, B.comp (r i)).eval 0 ≠ 0
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hcomp B hB i
  have hDne : D ≠ 0 := by
    intro hz
    exact hDeval (by simp [hz])
  have hDdegree : D.natDegree ≤ (1 + 2 * g) * ∑ i, (r i).natDegree := by
    calc
      D.natDegree ≤ ∑ i, (B.comp (r i)).natDegree :=
        Polynomial.natDegree_prod_le Finset.univ (fun i => B.comp (r i))
      _ ≤ ∑ i, (1 + 2 * g) * (r i).natDegree :=
        Finset.sum_le_sum fun i _ =>
          (Polynomial.natDegree_comp_le (p := B) (q := r i)).trans
            (Nat.mul_le_mul_right (r i).natDegree hBdegree)
      _ = (1 + 2 * g) * ∑ i, (r i).natDegree := by rw [Finset.mul_sum]
  have act_apply (w : W) (y : I → RatFunc ℂ) (i : I) :
      act w y (p w i) = (if neg w i then (y i)⁻¹ else y i) := by
    simp only [act, Equiv.symm_apply_apply]
  have haction (u v : W) : act (u * v) a = act u (act v a) := by
    funext j
    obtain ⟨i, rfl⟩ := (p (u * v)).surjective j
    rw [act_apply, hp u v i, act_apply, act_apply, hneg u v i]
    cases hu : neg u (p v i) <;> cases hv : neg v i <;>
      simp [hu, hv, Bool.xor]
  have hcocycle (u v : W) : M (u * v) a = M u (act v a) * M v a := by
    let F : I → RatFunc ℂ := fun j => if neg u j then act v a j else 1
    change (∏ i, if neg (u * v) i then a i else 1) =
      (∏ j, F j) * (∏ i, if neg v i then a i else 1)
    rw [← Equiv.prod_comp (p v) F, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (if neg (u * v) i then a i else 1) =
      (if neg u (p v i) then act v a (p v i) else 1) *
        (if neg v i then a i else 1)
    rw [hneg u v i, act_apply]
    cases hu : neg u (p v i) <;> cases hv : neg v i <;>
      simp [hu, hv, Bool.xor, ha i]
  refine ⟨hDeval, hDdegree, fun u v => ⟨haction u v, hcocycle u v⟩, ?_⟩
  intro w
  let s : Finset I := Finset.univ.filter (fun i => neg w i = true)
  have hprod : M w a = ∏ i ∈ s, a i :=
    (Finset.prod_filter (s := Finset.univ) (fun i => neg w i = true) a).symm
  have hMne : M w a ≠ 0 := by
    rw [hprod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ha i
  have hquot :
      M w a = f (∏ i ∈ s, A.comp (r i)) / f (∏ i ∈ s, B.comp (r i)) := by
    rw [hprod, map_prod f _ s, map_prod f _ s]
    exact Finset.prod_div_distrib (fun i => f (A.comp (r i))) (fun i => f (B.comp (r i)))
  have hdiv : (M w a).denom ∣ D := by
    rw [hquot]
    exact (RatFunc.denom_div_dvd
      (∏ i ∈ s, A.comp (r i)) (∏ i ∈ s, B.comp (r i))).trans
      (Finset.prod_dvd_prod_of_subset s Finset.univ (fun i => B.comp (r i))
        (Finset.subset_univ s))
  exact ⟨hMne, hdiv, (Polynomial.natDegree_le_of_dvd hdiv hDne).trans hDdegree⟩
