import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs

theorem Conjectures.LanglandsBridges.DanusMarkedDivisorFibre : (by
  classical
  exact
    ∀ (R k I : Type) [CommRing R] [Field k] [Fintype I] (φ : R →+* k)
      (a : I → R) (m : I → ℕ) (u : Polynomial R) (p : k),
      Polynomial.eval p (u.map φ) ≠ 0 →
      let f := u * ∏ i, (Polynomial.X - Polynomial.C (a i)) ^ m i
      let n := ∑ i, if φ (a i) = p then m i else 0
      ∃ g : Polynomial k, f.map φ = (Polynomial.X - Polynomial.C p)^n * g ∧
        g.eval p ≠ 0 ∧ ¬ (Polynomial.X - Polynomial.C p)^(n+1) ∣ f.map φ) := by
  classical
  intro R k I _ _ _ φ a m u p hu f n
  let linear : Polynomial k := Polynomial.X - Polynomial.C p
  let factor (i : I) : Polynomial k := (Polynomial.X - Polynomial.C (φ (a i))) ^ m i
  let marked : Finset I := Finset.univ.filter (fun i => φ (a i) = p)
  let other : Finset I := Finset.univ.filter (fun i => ¬ (φ (a i) = p))
  let g : Polynomial k := u.map φ * (∏ i ∈ other, factor i)
  have hsum : (∑ i ∈ marked, m i) = n :=
    Finset.sum_filter (s := Finset.univ) (fun i => φ (a i) = p) m
  have hmarked : (∏ i ∈ marked, factor i) = linear ^ n := calc
    (∏ i ∈ marked, factor i) = ∏ i ∈ marked, linear ^ m i := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      change i ∈ Finset.univ.filter (fun j => φ (a j) = p) at hi
      have heq : φ (a i) = p := (Finset.mem_filter.mp hi).2
      simp only [factor, linear, heq]
    _ = linear ^ (∑ i ∈ marked, m i) := Finset.prod_pow_eq_pow_sum marked m linear
    _ = linear ^ n := by rw [hsum]
  have hsplit : (∏ i, factor i) = (∏ i ∈ marked, factor i) * (∏ i ∈ other, factor i) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => φ (a i) = p) factor).symm
  have hfactor : f.map φ = linear ^ n * g := calc
    f.map φ = u.map φ * (∏ i, factor i) := by
      simp only [f, factor, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    _ = linear ^ n * g := by
      rw [hsplit, hmarked]
      exact mul_left_comm _ _ _
  have hg : g.eval p ≠ 0 := by
    simp only [g, Polynomial.eval_mul, Polynomial.eval_prod]
    refine mul_ne_zero hu (Finset.prod_ne_zero_iff.mpr ?_)
    intro i hi
    change i ∈ Finset.univ.filter (fun j => ¬ (φ (a j) = p)) at hi
    have hne : φ (a i) ≠ p := (Finset.mem_filter.mp hi).2
    simp only [factor, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hne))
  refine ⟨g, hfactor, hg, ?_⟩
  intro hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hpower : linear ^ n ≠ 0 := pow_ne_zero n (Polynomial.X_sub_C_ne_zero p)
  have heq : g = linear * q := by
    refine mul_left_cancel₀ hpower ?_
    calc
      linear ^ n * g = f.map φ := hfactor.symm
      _ = linear ^ (n + 1) * q := hq
      _ = linear ^ n * (linear * q) := by rw [pow_succ, mul_assoc]
  exact hg (by simp only [heq, linear, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul])
