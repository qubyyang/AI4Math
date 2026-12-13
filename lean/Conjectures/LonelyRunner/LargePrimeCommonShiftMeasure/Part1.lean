import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- This development adapts the archived ClosedArcTrigonometricSandwich,
   ThreeSupportRelationRanks, and TwoSupportRelationComponents proofs. -/


namespace ClosedArcTrigSandwichAux

open scoped BigOperators
open Complex Real Finset

/-! ### Part 2: Elementary Bonferroni / union bound -/

lemma sum_sub_ordered_pairs_le_one {α : Type*} [LinearOrder α] (J : Finset α) (a : α → ℝ)
    (ha : ∀ j ∈ J, 0 ≤ a j ∧ a j ≤ 1) :
    (∑ j ∈ J, a j) - (∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k), a j * a k) ≤ 1 := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert x J hx ih =>
    have hax : 0 ≤ a x ∧ a x ≤ 1 := ha x (Finset.mem_insert_self x J)
    have haJ : ∀ j ∈ J, 0 ≤ a j ∧ a j ≤ 1 := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hIH := ih haJ
    have hS2_nonneg : 0 ≤ ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k), a j * a k :=
      Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk =>
        mul_nonneg (haJ j hj).1 (haJ k (Finset.mem_filter.mp hk).1).1
    have hsum1 : ∑ j ∈ insert x J, a j = a x + ∑ j ∈ J, a j := Finset.sum_insert hx
    have hfilter_x : (insert x J).filter (fun k => x < k) = J.filter (fun k => x < k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hk, hlt⟩
        · exact (lt_irrefl k hlt).elim
        · exact ⟨hk, hlt⟩
      · rintro ⟨hk, hlt⟩
        exact ⟨Or.inr hk, hlt⟩
    have hpair_J :
        ∑ j ∈ J, ∑ k ∈ (insert x J).filter (fun k => j < k), a j * a k =
          (∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k), a j * a k) +
          ∑ j ∈ J.filter (fun j => j < x), a j * a x := by
      have hterm : ∀ j ∈ J,
          ∑ k ∈ (insert x J).filter (fun k => j < k), a j * a k =
            (∑ k ∈ J.filter (fun k => j < k), a j * a k) + (if j < x then a j * a x else 0) := by
        intro j _
        by_cases hjx : j < x
        · have hfeq : (insert x J).filter (fun k => j < k) =
              insert x (J.filter (fun k => j < k)) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hk, hlt⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hk, hlt⟩
            · rintro (rfl | ⟨hk, hlt⟩)
              · exact ⟨Or.inl rfl, hjx⟩
              · exact ⟨Or.inr hk, hlt⟩
          have hxnot : x ∉ J.filter (fun k => j < k) := by
            simp [hx]
          rw [hfeq, Finset.sum_insert hxnot, ite_eq_left hjx, add_comm]
        · have hfeq : (insert x J).filter (fun k => j < k) =
              J.filter (fun k => j < k) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hk, hlt⟩
              · exact (hjx hlt).elim
              · exact ⟨hk, hlt⟩
            · rintro ⟨hk, hlt⟩
              exact ⟨Or.inr hk, hlt⟩
          rw [hfeq, ite_eq_right hjx, add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite,
        Finset.sum_const_zero, add_zero]
    have hsplit :
        (∑ k ∈ J.filter (fun k => x < k), a x * a k) +
          (∑ j ∈ J.filter (fun j => j < x), a j * a x) =
          a x * ∑ j ∈ J, a j := by
      have h1 : ∑ k ∈ J.filter (fun k => x < k), a x * a k =
          a x * ∑ k ∈ J.filter (fun k => x < k), a k := by
        rw [Finset.mul_sum]
      have h2 : ∑ j ∈ J.filter (fun j => j < x), a j * a x =
          a x * ∑ j ∈ J.filter (fun j => j < x), a j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hfilt : J.filter (fun j => j < x) = J.filter (fun j => ¬ x < j) := by
        ext j
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hj, hlt⟩
          exact ⟨hj, not_lt.mpr (le_of_lt hlt)⟩
        · rintro ⟨hj, hnot⟩
          have hne : j ≠ x := fun h => hx (h ▸ hj)
          exact ⟨hj, lt_of_le_of_ne (not_lt.mp hnot) hne⟩
      rw [h1, h2, hfilt, ← mul_add, Finset.sum_filter_add_sum_filter_not]
    have hsum2 :
        ∑ j ∈ insert x J, ∑ k ∈ (insert x J).filter (fun k => j < k), a j * a k =
          (∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k), a j * a k) + a x * ∑ j ∈ J, a j := by
      rw [Finset.sum_insert hx, hfilter_x, hpair_J]
      linarith [hsplit]
    rw [hsum1, hsum2]
    set S1 := ∑ j ∈ J, a j
    set S2 := ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k), a j * a k
    by_cases hS1 : S1 ≤ 1
    · nlinarith [hax.1, hax.2, hS2_nonneg]
    · nlinarith [hax.1, hIH]

lemma part2_bound (m : ℕ) (i : Fin m) (J : Finset (Fin m)) (I V Q : Fin m → ℝ)
    (_hi : i ∉ J)
    (h : ∀ j, (I j = 0 ∨ I j = 1) ∧ 0 ≤ V j ∧ V j ≤ 1 ∧ |I j - V j| ≤ Q j) :
    (∑ j ∈ J, (V i * V j - Q i * V j - Q j * V i)) -
      (∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k), V i * V j * V k) ≤
      (if I i = 1 ∧ (∃ j ∈ J, I j = 1) then 1 else 0) := by
  classical
  have hQ_nonneg : ∀ j, 0 ≤ Q j := fun j => le_trans (abs_nonneg _) (h j).2.2.2
  have hV_nonneg : ∀ j, 0 ≤ V j := fun j => (h j).2.1
  have hV_le_one : ∀ j, V j ≤ 1 := fun j => (h j).2.2.1
  have hpair_nonneg : 0 ≤ ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k), V i * V j * V k :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hV_nonneg i) (hV_nonneg j)) (hV_nonneg k)
  by_cases hcond : I i = 1 ∧ ∃ j ∈ J, I j = 1
  · rw [ite_eq_left hcond]
    have hdrop : ∑ j ∈ J, (V i * V j - Q i * V j - Q j * V i) ≤ ∑ j ∈ J, V i * V j := by
      refine Finset.sum_le_sum fun j _ => ?_
      nlinarith [hQ_nonneg i, hQ_nonneg j, hV_nonneg i, hV_nonneg j]
    have hfactor1 : ∑ j ∈ J, V i * V j = V i * ∑ j ∈ J, V j := by
      rw [Finset.mul_sum]
    have hfactor2 :
        ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k), V i * V j * V k =
          V i * ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k), V j * V k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hbonf := sum_sub_ordered_pairs_le_one J V (fun j _ => ⟨hV_nonneg j, hV_le_one j⟩)
    nlinarith [hdrop, hfactor1, hfactor2, hbonf, hV_nonneg i, hV_le_one i]
  · rw [ite_eq_right hcond]
    have hfirst_nonpos : ∑ j ∈ J, (V i * V j - Q i * V j - Q j * V i) ≤ 0 := by
      by_cases hIi : I i = 1
      · have hnoJ : ∀ j ∈ J, I j = 0 := by
          intro j hj
          rcases (h j).1 with h0 | h1
          · exact h0
          · exact (hcond ⟨hIi, j, hj, h1⟩).elim
        refine Finset.sum_nonpos fun j hj => ?_
        have hVQ : V j ≤ Q j := by
          have := (h j).2.2.2
          rw [hnoJ j hj, zero_sub, abs_neg, abs_of_nonneg (hV_nonneg j)] at this
          exact this
        nlinarith [hVQ, hV_nonneg i, hV_nonneg j, hQ_nonneg i]
      · have hIi0 : I i = 0 := by
          rcases (h i).1 with h0 | h1
          · exact h0
          · exact (hIi h1).elim
        have hViQ : V i ≤ Q i := by
          have := (h i).2.2.2
          rw [hIi0, zero_sub, abs_neg, abs_of_nonneg (hV_nonneg i)] at this
          exact this
        refine Finset.sum_nonpos fun j _ => ?_
        nlinarith [hViQ, hV_nonneg i, hV_nonneg j, hQ_nonneg j]
    linarith

/-! ### Part 1: Real calculus inequalities -/

lemma theta_cos_le_sin {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    θ * Real.cos θ ≤ Real.sin θ := by
  let f : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) θ, HasDerivAt f (t * Real.sin t) t := by
    intro t _
    have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun s => s * Real.cos s) (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn f (Set.Icc 0 θ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc 0 θ := interior_subset ht
      rw [(hderiv t ht').deriv]
      exact mul_nonneg ht'.1 (Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 (le_trans ht'.2 hπ))
  have hle := hmono (Set.left_mem_Icc.mpr h0) (Set.right_mem_Icc.mpr h0) h0
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at hle
  linarith

lemma vaaler_weight_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) + 1 / Real.pi ∧
      (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) + 1 / Real.pi ≤
        1 / (Real.pi * t) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_pos : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi ht0) (by nlinarith)
  constructor
  · have hθ : (Real.pi * (1 - t)) * Real.cos (Real.pi * (1 - t)) ≤
        Real.sin (Real.pi * (1 - t)) :=
      theta_cos_le_sin (by nlinarith) (by nlinarith)
    have hsin_eq : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
      have : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
      rw [this, Real.sin_pi_sub]
    have hcos_eq : Real.cos (Real.pi * (1 - t)) = -Real.cos (Real.pi * t) := by
      have : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
      rw [this, Real.cos_pi_sub]
    rw [hsin_eq, hcos_eq] at hθ
    have hden : 0 < Real.pi * Real.sin (Real.pi * t) := mul_pos hpi hsin_pos
    have hrew : (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) + 1 / Real.pi =
        (Real.sin (Real.pi * t) + Real.pi * (1 - t) * Real.cos (Real.pi * t)) /
          (Real.pi * Real.sin (Real.pi * t)) := by
      rw [← mul_div_assoc, div_add_div _ _ (ne_of_gt hsin_pos) (ne_of_gt hpi)]
      ring
    rw [hrew]
    exact div_nonneg (by linarith) (le_of_lt hden)
  · have hθ : (Real.pi * t) * Real.cos (Real.pi * t) ≤ Real.sin (Real.pi * t) :=
      theta_cos_le_sin (by nlinarith) (by nlinarith)
    have hcot : Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ≤ 1 / (Real.pi * t) := by
      rw [div_le_div_iff₀ hsin_pos (mul_pos hpi ht0)]
      linarith
    have hmul : (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) ≤
        (1 - t) * (1 / (Real.pi * t)) :=
      mul_le_mul_of_nonneg_left hcot (by linarith)
    have hident : (1 - t) * (1 / (Real.pi * t)) + 1 / Real.pi = 1 / (Real.pi * t) := by
      field_simp [ne_of_gt hpi, ne_of_gt ht0]
      ring
    linarith

lemma cot_antitone_on_Icc {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < Real.pi) :
    Real.cos β / Real.sin β ≤ Real.cos α / Real.sin α := by
  let f : ℝ → ℝ := fun u => Real.cos u / Real.sin u
  have hderiv : ∀ u ∈ Set.Icc α β, HasDerivAt f (-1 / (Real.sin u) ^ 2) u := by
    intro u hu
    have hsin : Real.sin u ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hα hu.1) (lt_of_le_of_lt hu.2 hβ))
    have h := (Real.hasDerivAt_cos u).div (Real.hasDerivAt_sin u) hsin
    convert h using 1
    have hsc := Real.sin_sq_add_cos_sq u
    field_simp [hsin]
    linarith
  have hanti : AntitoneOn f (Set.Icc α β) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc α β)
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hderiv u (interior_subset hu)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  exact hanti (Set.left_mem_Icc.mpr hαβ) (Set.right_mem_Icc.mpr hαβ) hαβ

lemma cos_div_sin_cube_antitone {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < Real.pi) :
    Real.cos β / (Real.sin β) ^ 3 ≤ Real.cos α / (Real.sin α) ^ 3 := by
  let f : ℝ → ℝ := fun u => Real.cos u / (Real.sin u) ^ 3
  have hderiv : ∀ u ∈ Set.Icc α β,
      HasDerivAt f (-(1 + 2 * (Real.cos u) ^ 2) / (Real.sin u) ^ 4) u := by
    intro u hu
    have hsin : Real.sin u ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hα hu.1) (lt_of_le_of_lt hu.2 hβ))
    have hpow : HasDerivAt (fun s => (Real.sin s) ^ 3)
        (3 * (Real.sin u) ^ 2 * Real.cos u) u := by
      have := (Real.hasDerivAt_sin u).pow 3
      convert this using 1
    have h := (Real.hasDerivAt_cos u).div hpow (pow_ne_zero 3 hsin)
    convert h using 1
    have hsc := Real.sin_sq_add_cos_sq u
    field_simp [hsin]
    nlinarith
  have hanti : AntitoneOn f (Set.Icc α β) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc α β)
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hderiv u (interior_subset hu)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (Real.cos u)]) (by positivity)
  exact hanti (Set.left_mem_Icc.mpr hαβ) (Set.right_mem_Icc.mpr hαβ) hαβ

lemma hasDerivAt_sin_sub (m δ : ℝ) :
    HasDerivAt (fun t => Real.sin (m - t)) (-Real.cos (m - δ)) δ := by
  have h1 : HasDerivAt (fun t => m - t) (-1) δ := by
    simpa using (hasDerivAt_id' δ).const_sub m
  have h2 := (Real.hasDerivAt_sin (m - δ)).comp δ h1
  rw [show (fun t => Real.sin (m - t)) = Real.sin ∘ (fun t => m - t) from rfl]
  convert h2 using 1
  ring

lemma hasDerivAt_sin_add (m δ : ℝ) :
    HasDerivAt (fun t => Real.sin (m + t)) (Real.cos (m + δ)) δ := by
  have h1 : HasDerivAt (fun t => m + t) 1 δ := by
    simpa using (hasDerivAt_id' δ).const_add m
  have h2 := (Real.hasDerivAt_sin (m + δ)).comp δ h1
  rw [show (fun t => Real.sin (m + t)) = Real.sin ∘ (fun t => m + t) from rfl]
  convert h2 using 1
  ring

lemma hasDerivAt_cos_sub (m δ : ℝ) :
    HasDerivAt (fun t => Real.cos (m - t)) (Real.sin (m - δ)) δ := by
  have h1 : HasDerivAt (fun t => m - t) (-1) δ := by
    simpa using (hasDerivAt_id' δ).const_sub m
  have h2 := (Real.hasDerivAt_cos (m - δ)).comp δ h1
  rw [show (fun t => Real.cos (m - t)) = Real.cos ∘ (fun t => m - t) from rfl]
  convert h2 using 1
  ring

lemma hasDerivAt_cos_add (m δ : ℝ) :
    HasDerivAt (fun t => Real.cos (m + t)) (-Real.sin (m + δ)) δ := by
  have h1 : HasDerivAt (fun t => m + t) 1 δ := by
    simpa using (hasDerivAt_id' δ).const_add m
  have h2 := (Real.hasDerivAt_cos (m + δ)).comp δ h1
  rw [show (fun t => Real.cos (m + t)) = Real.cos ∘ (fun t => m + t) from rfl]
  convert h2 using 1
  ring

lemma trapezoid_inv_sin_sq {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < Real.pi) :
    Real.cos α / Real.sin α - Real.cos β / Real.sin β ≤
      ((β - α) / 2) * (1 / (Real.sin α) ^ 2 + 1 / (Real.sin β) ^ 2) := by
  let m : ℝ := (α + β) / 2
  let δ₀ : ℝ := (β - α) / 2
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; linarith
  have hsub : ∀ δ ∈ Set.Icc (0 : ℝ) δ₀, 0 < m - δ ∧ m + δ < Real.pi := by
    intro δ hδ
    dsimp only [m, δ₀] at hδ ⊢
    constructor <;> linarith [hδ.1, hδ.2]
  let Ψ : ℝ → ℝ := fun δ =>
    δ * (1 / (Real.sin (m - δ)) ^ 2 + 1 / (Real.sin (m + δ)) ^ 2) -
      (Real.cos (m - δ) / Real.sin (m - δ) - Real.cos (m + δ) / Real.sin (m + δ))
  have hderiv : ∀ δ ∈ Set.Icc (0 : ℝ) δ₀,
      HasDerivAt Ψ
        (2 * δ * (Real.cos (m - δ) / (Real.sin (m - δ)) ^ 3 -
          Real.cos (m + δ) / (Real.sin (m + δ)) ^ 3)) δ := by
    intro δ hδ
    have hb := hsub δ hδ
    have hm1_lt : m - δ < Real.pi := by linarith [hδ.1]
    have hm2_pos : 0 < m + δ := by linarith [hδ.1]
    have hs1 : Real.sin (m - δ) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hb.1 hm1_lt)
    have hs2 : Real.sin (m + δ) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hm2_pos hb.2)
    have hsin1 := hasDerivAt_sin_sub m δ
    have hsin2 := hasDerivAt_sin_add m δ
    have hcos1 := hasDerivAt_cos_sub m δ
    have hcos2 := hasDerivAt_cos_add m δ
    have hinv1 : HasDerivAt (fun t => 1 / (Real.sin (m - t)) ^ 2)
        (2 * Real.cos (m - δ) / (Real.sin (m - δ)) ^ 3) δ := by
      have hsq : HasDerivAt (fun t => (Real.sin (m - t)) ^ 2)
          (2 * Real.sin (m - δ) * (-Real.cos (m - δ))) δ := by
        convert hsin1.pow 2 using 1
        ring
      have h := (hasDerivAt_const δ (1 : ℝ)).div hsq (pow_ne_zero 2 hs1)
      convert h using 1
      field_simp [hs1]
      ring
    have hinv2 : HasDerivAt (fun t => 1 / (Real.sin (m + t)) ^ 2)
        (-2 * Real.cos (m + δ) / (Real.sin (m + δ)) ^ 3) δ := by
      have hsq : HasDerivAt (fun t => (Real.sin (m + t)) ^ 2)
          (2 * Real.sin (m + δ) * Real.cos (m + δ)) δ := by
        convert hsin2.pow 2 using 1
        ring
      have h := (hasDerivAt_const δ (1 : ℝ)).div hsq (pow_ne_zero 2 hs2)
      convert h using 1
      field_simp [hs2]
      ring
    have hcot1 : HasDerivAt (fun t => Real.cos (m - t) / Real.sin (m - t))
        (1 / (Real.sin (m - δ)) ^ 2) δ := by
      have h := hcos1.div hsin1 hs1
      convert h using 1
      have hsc := Real.sin_sq_add_cos_sq (m - δ)
      field_simp [hs1]
      linarith
    have hcot2 : HasDerivAt (fun t => Real.cos (m + t) / Real.sin (m + t))
        (-1 / (Real.sin (m + δ)) ^ 2) δ := by
      have h := hcos2.div hsin2 hs2
      convert h using 1
      have hsc := Real.sin_sq_add_cos_sq (m + δ)
      field_simp [hs2]
      linarith
    have hprod := (hasDerivAt_id' δ).mul (hinv1.add hinv2)
    have htot := hprod.sub (hcot1.sub hcot2)
    have hfun : (fun x => x * (1 / Real.sin (m - x) ^ 2 + 1 / Real.sin (m + x) ^ 2) -
        (Real.cos (m - x) / Real.sin (m - x) - Real.cos (m + x) / Real.sin (m + x))) = Ψ := rfl
    rw [← hfun]
    convert htot using 1
    simp only [Pi.add_apply]
    ring
  have hmono : MonotoneOn Ψ (Set.Icc 0 δ₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 δ₀)
    · exact fun δ hδ => (hderiv δ hδ).continuousAt.continuousWithinAt
    · exact fun δ hδ => (hderiv δ (interior_subset hδ)).differentiableAt.differentiableWithinAt
    · intro δ hδ
      have hδ' := interior_subset hδ
      rw [(hderiv δ hδ').deriv]
      have hb := hsub δ hδ'
      have hanti := cos_div_sin_cube_antitone hb.1 (by linarith [hδ'.1]) hb.2
      exact mul_nonneg (by linarith [hδ'.1]) (by linarith)
  have hle := hmono (Set.left_mem_Icc.mpr (le_of_lt hδ₀))
    (Set.right_mem_Icc.mpr (le_of_lt hδ₀)) (le_of_lt hδ₀)
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hm_sub : m - δ₀ = α := by dsimp only [m, δ₀]; ring
  have hm_add : m + δ₀ = β := by dsimp only [m, δ₀]; ring
  rw [hΨ0] at hle
  simp only [Ψ, hm_sub, hm_add] at hle
  dsimp only [δ₀] at hle
  linarith

lemma midpoint_inv_sin_sq {m δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (hlo : 0 < m - δ₀) (hhi : m + δ₀ < Real.pi) :
    2 * δ₀ / (Real.sin m) ^ 2 ≤
      Real.cos (m - δ₀) / Real.sin (m - δ₀) - Real.cos (m + δ₀) / Real.sin (m + δ₀) := by
  let Φ : ℝ → ℝ := fun δ =>
    Real.cos (m - δ) / Real.sin (m - δ) - Real.cos (m + δ) / Real.sin (m + δ) -
      2 * δ / (Real.sin m) ^ 2
  have hderiv : ∀ δ ∈ Set.Icc (0 : ℝ) δ₀,
      HasDerivAt Φ
        (1 / (Real.sin (m - δ)) ^ 2 + 1 / (Real.sin (m + δ)) ^ 2 - 2 / (Real.sin m) ^ 2) δ := by
    intro δ hδ
    have hm1_pos : 0 < m - δ := by linarith [hδ.2]
    have hm1_lt : m - δ < Real.pi := by linarith [hδ.1, hδ.2]
    have hm2_pos : 0 < m + δ := by linarith [hδ.1, hδ.2]
    have hm2_lt : m + δ < Real.pi := by linarith [hδ.2]
    have hs1 : Real.sin (m - δ) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hm1_pos hm1_lt)
    have hs2 : Real.sin (m + δ) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hm2_pos hm2_lt)
    have hsin1 := hasDerivAt_sin_sub m δ
    have hsin2 := hasDerivAt_sin_add m δ
    have hcos1 := hasDerivAt_cos_sub m δ
    have hcos2 := hasDerivAt_cos_add m δ
    have hcot1 : HasDerivAt (fun t => Real.cos (m - t) / Real.sin (m - t))
        (1 / (Real.sin (m - δ)) ^ 2) δ := by
      have h := hcos1.div hsin1 hs1
      convert h using 1
      have hsc := Real.sin_sq_add_cos_sq (m - δ)
      field_simp [hs1]
      linarith
    have hcot2 : HasDerivAt (fun t => Real.cos (m + t) / Real.sin (m + t))
        (-1 / (Real.sin (m + δ)) ^ 2) δ := by
      have h := hcos2.div hsin2 hs2
      convert h using 1
      have hsc := Real.sin_sq_add_cos_sq (m + δ)
      field_simp [hs2]
      linarith
    have hlin : HasDerivAt (fun t => 2 * t / (Real.sin m) ^ 2) (2 / (Real.sin m) ^ 2) δ := by
      have h := ((hasDerivAt_id' δ).const_mul (2 : ℝ)).div_const ((Real.sin m) ^ 2)
      convert h using 1
      ring
    have htot := (hcot1.sub hcot2).sub hlin
    convert htot using 1
    ring
  have hmono : MonotoneOn Φ (Set.Icc 0 δ₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 δ₀)
    · exact fun δ hδ => (hderiv δ hδ).continuousAt.continuousWithinAt
    · exact fun δ hδ => (hderiv δ (interior_subset hδ)).differentiableAt.differentiableWithinAt
    · intro δ hδ
      have hδ' := interior_subset hδ
      rw [(hderiv δ hδ').deriv]
      have hm_pos : 0 < m := by linarith [hδ'.2]
      have hm_lt : m < Real.pi := by linarith [hδ'.2]
      have hsm : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi hm_pos hm_lt
      have hs1 : 0 < Real.sin (m - δ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hδ'.2]) (by linarith [hδ'.1, hδ'.2])
      have hs2 : 0 < Real.sin (m + δ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hδ'.1, hδ'.2]) (by linarith [hδ'.2])
      have hprod : Real.sin (m - δ) * Real.sin (m + δ) = (Real.sin m) ^ 2 - (Real.sin δ) ^ 2 := by
        rw [Real.sin_sub, Real.sin_add]
        have h1 := Real.sin_sq_add_cos_sq m
        have h2 := Real.sin_sq_add_cos_sq δ
        nlinarith
      have hsum_sq : (Real.sin (m - δ)) ^ 2 + (Real.sin (m + δ)) ^ 2 =
          2 * (Real.sin m) ^ 2 + 2 * (Real.sin δ) ^ 2 - 4 * (Real.sin m) ^ 2 * (Real.sin δ) ^ 2 := by
        rw [Real.sin_sub, Real.sin_add]
        have h1 := Real.sin_sq_add_cos_sq m
        have h2 := Real.sin_sq_add_cos_sq δ
        nlinarith
      have hdiff_pos : 0 < (Real.sin m) ^ 2 - (Real.sin δ) ^ 2 := by
        rw [← hprod]
        exact mul_pos hs1 hs2
      have hsm_le : (Real.sin m) ^ 2 ≤ 1 := Real.sin_sq_le_one m
      have hden_pos : 0 < (Real.sin (m - δ)) ^ 2 * (Real.sin (m + δ)) ^ 2 * (Real.sin m) ^ 2 :=
        by positivity
      rw [div_add_div _ _ (pow_ne_zero 2 (ne_of_gt hs1)) (pow_ne_zero 2 (ne_of_gt hs2)),
        div_sub_div _ _ (mul_ne_zero (pow_ne_zero 2 (ne_of_gt hs1)) (pow_ne_zero 2 (ne_of_gt hs2)))
          (pow_ne_zero 2 (ne_of_gt hsm))]
      refine div_nonneg ?_ (le_of_lt hden_pos)
      have hprod_sq : (Real.sin (m - δ)) ^ 2 * (Real.sin (m + δ)) ^ 2 =
          ((Real.sin m) ^ 2 - (Real.sin δ) ^ 2) ^ 2 := by
        rw [← mul_pow, hprod]
      have hnum : (1 * (Real.sin (m + δ)) ^ 2 + (Real.sin (m - δ)) ^ 2 * 1) * (Real.sin m) ^ 2 -
          (Real.sin (m - δ)) ^ 2 * (Real.sin (m + δ)) ^ 2 * 2 =
          2 * (Real.sin δ) ^ 2 *
            (2 * (Real.sin m) ^ 2 * (1 - (Real.sin m) ^ 2) +
              ((Real.sin m) ^ 2 - (Real.sin δ) ^ 2)) := by
        rw [hprod_sq,
          show 1 * (Real.sin (m + δ)) ^ 2 + (Real.sin (m - δ)) ^ 2 * 1 =
            (Real.sin (m - δ)) ^ 2 + (Real.sin (m + δ)) ^ 2 by ring, hsum_sq]
        ring
      rw [hnum]
      exact mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (by positivity) (by linarith)) (le_of_lt hdiff_pos))
  have hle := hmono (Set.left_mem_Icc.mpr hδ₀) (Set.right_mem_Icc.mpr hδ₀) hδ₀
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  rw [hΦ0] at hle
  simp only [Φ] at hle
  linarith

/-! ### Part 1: Trigonometric & Fejér identities -/

lemma sin_sq_mul_cos_eq_sum (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    (Real.sin ((n : ℝ) * θ)) ^ 2 * Real.cos θ =
      (1 / 2) * Real.sin (2 * (n : ℝ) * θ) * Real.sin θ +
        ∑ m ∈ Finset.Icc 1 (n - 1), Real.sin (2 * (m : ℝ) * θ) * Real.sin θ := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, one_mul, tsub_self]
    have hIcc : Finset.Icc 1 0 = ∅ := rfl
    rw [hIcc, Finset.sum_empty, add_zero, mul_one, Real.sin_two_mul]
    ring
  | succ k hk ih =>
    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    have hIcc_step : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hk_not_mem : k ∉ Finset.Icc 1 (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsub, hIcc_step, Finset.sum_insert hk_not_mem]
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hdiff :
        (Real.sin (((k : ℝ) + 1) * θ)) ^ 2 * Real.cos θ -
          (Real.sin ((k : ℝ) * θ)) ^ 2 * Real.cos θ =
          ((1 / 2) * Real.sin (2 * ((k : ℝ) + 1) * θ) * Real.sin θ +
            Real.sin (2 * (k : ℝ) * θ) * Real.sin θ) -
          (1 / 2) * Real.sin (2 * (k : ℝ) * θ) * Real.sin θ := by
      have h1 : ((k : ℝ) + 1) * θ = (k : ℝ) * θ + θ := by ring
      have h2 : 2 * ((k : ℝ) + 1) * θ = 2 * (k : ℝ) * θ + 2 * θ := by ring
      have h3 : 2 * (k : ℝ) * θ = 2 * ((k : ℝ) * θ) := by ring
      rw [h1, h2, Real.sin_add, Real.sin_add, h3, Real.sin_two_mul ((k : ℝ) * θ),
        Real.cos_two_mul ((k : ℝ) * θ), Real.sin_two_mul θ, Real.cos_two_mul θ]
      have hsc1 := Real.sin_sq_add_cos_sq ((k : ℝ) * θ)
      have hsc2 := Real.sin_sq_add_cos_sq θ
      linear_combination (Real.sin ((k : ℝ) * θ) ^ 2 * Real.cos θ) * hsc2 -
        (Real.sin θ ^ 2 * Real.cos θ) * hsc1
    linarith

lemma geom_norm_sq_eq_fejer (n : ℕ) (y : ℝ) :
    (∑ m ∈ Finset.range n, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ))) *
      (∑ r ∈ Finset.range n, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (y : ℂ)))) =
      ∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
        (((n : ℤ) - (k.natAbs : ℤ) : ℤ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (y : ℂ)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let e : ℤ → ℂ := fun k => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (y : ℂ))
    have he_mul : ∀ a b : ℤ, e a * e b = e (a + b) := by
      intro a b
      simp only [e, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have he_neg : ∀ m : ℕ,
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ))) = e (-(m : ℤ)) := by
      intro m
      simp only [e]
      congr 1
      push_cast
      ring
    have hlhs :
        (∑ m ∈ Finset.range (n + 1), e (m : ℤ)) * (∑ r ∈ Finset.range (n + 1), e (-(r : ℤ))) =
          (∑ m ∈ Finset.range n, e (m : ℤ)) * (∑ r ∈ Finset.range n, e (-(r : ℤ))) +
            ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), e k := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : e (n : ℤ) * ∑ r ∈ Finset.range n, e (-(r : ℤ)) =
          ∑ k ∈ Finset.Icc (1 : ℤ) (n : ℤ), e k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ => (n : ℤ) - (r : ℤ)) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_range] at hr
          rw [Finset.mem_Icc]
          omega
        · intro r1 _ r2 _ h
          omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          refine ⟨(n - k).toNat, ?_, ?_⟩
          · rw [Finset.mem_range]; omega
          · omega
        · intro r _
          rw [he_mul]
          congr 1
      have h2 : (∑ m ∈ Finset.range n, e (m : ℤ)) * e (-(n : ℤ)) =
          ∑ k ∈ Finset.Icc (-(n : ℤ)) (-1 : ℤ), e k := by
        rw [Finset.sum_mul]
        refine Finset.sum_bij (fun m _ => (m : ℤ) - (n : ℤ)) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_range] at hm
          rw [Finset.mem_Icc]
          omega
        · intro m1 _ m2 _ h
          omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          refine ⟨(k + n).toNat, ?_, ?_⟩
          · rw [Finset.mem_range]; omega
          · omega
        · intro m _
          rw [he_mul]
          congr 1
      have h3 : e (n : ℤ) * e (-(n : ℤ)) = e 0 := by
        rw [he_mul]; simp
      have hsplit : ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), e k =
          (∑ k ∈ Finset.Icc (-(n : ℤ)) (-1 : ℤ), e k) + e 0 +
            ∑ k ∈ Finset.Icc (1 : ℤ) (n : ℤ), e k := by
        have hunion1 : Finset.Icc (-(n : ℤ)) (n : ℤ) =
            Finset.Icc (-(n : ℤ)) 0 ∪ Finset.Icc (1 : ℤ) (n : ℤ) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj1 : Disjoint (Finset.Icc (-(n : ℤ)) 0) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_Icc] at hk1 hk2; omega
        have hunion2 : Finset.Icc (-(n : ℤ)) 0 = insert 0 (Finset.Icc (-(n : ℤ)) (-1 : ℤ)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot2 : (0 : ℤ) ∉ Finset.Icc (-(n : ℤ)) (-1 : ℤ) := by
          simp only [Finset.mem_Icc]; omega
        rw [hunion1, Finset.sum_union hdisj1, hunion2, Finset.sum_insert hnot2]
        ring
      linear_combination h1 + h2 + h3 - hsplit
    have hrhs :
        ∑ k ∈ Finset.Icc (1 - ((n + 1 : ℕ) : ℤ)) (((n + 1 : ℕ) : ℤ) - 1),
            ((((n + 1 : ℕ) : ℤ) - (k.natAbs : ℤ) : ℤ) : ℂ) * e k =
          (∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
              (((n : ℤ) - (k.natAbs : ℤ) : ℤ) : ℂ) * e k) +
            ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), e k := by
      have hIcc_eq : Finset.Icc (1 - ((n + 1 : ℕ) : ℤ)) (((n + 1 : ℕ) : ℤ) - 1) =
          Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        congr 1 <;> omega
      rw [hIcc_eq]
      have hsub : Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1) ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      have hext : ∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
            (((n : ℤ) - (k.natAbs : ℤ) : ℤ) : ℂ) * e k =
          ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (((n : ℤ) - (k.natAbs : ℤ) : ℤ) : ℂ) * e k := by
        refine Finset.sum_subset hsub fun k hk hnot => ?_
        simp only [Finset.mem_Icc] at hk hnot
        have hnat : (k.natAbs : ℤ) = (n : ℤ) := by omega
        simp [hnat]
      rw [hext, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    have hcongr1 :
        ∑ m ∈ Finset.range (n + 1),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ)) =
        ∑ m ∈ Finset.range (n + 1), e (m : ℤ) := by
      refine Finset.sum_congr rfl fun m _ => by simp [e]
    have hcongr2 :
        ∑ r ∈ Finset.range (n + 1),
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (y : ℂ))) =
        ∑ r ∈ Finset.range (n + 1), e (-(r : ℤ)) := by
      refine Finset.sum_congr rfl fun r _ => he_neg r
    have hcongr1' :
        ∑ m ∈ Finset.range n,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ)) =
        ∑ m ∈ Finset.range n, e (m : ℤ) := by
      refine Finset.sum_congr rfl fun m _ => by simp [e]
    have hcongr2' :
        ∑ r ∈ Finset.range n,
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (y : ℂ))) =
        ∑ r ∈ Finset.range n, e (-(r : ℤ)) := by
      refine Finset.sum_congr rfl fun r _ => he_neg r
    rw [hcongr1, hcongr2, hlhs, ← hcongr1', ← hcongr2', ih, hrhs]

lemma norm_exp_two_pi_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (2 * (θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * (Real.sin θ) ^ 2 := by
  have hexp : Complex.exp (2 * (θ : ℂ) * Complex.I) =
      ↑(Real.cos (2 * θ)) + ↑(Real.sin (2 * θ)) * Complex.I := by
    have h := Complex.exp_mul_I (2 * (θ : ℂ))
    rw [h]
    push_cast
    rfl
  rw [hexp, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.one_re,
    Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im, Complex.one_im]
  have h1 := Real.sin_sq_add_cos_sq (2 * θ)
  have h2 := Real.cos_two_mul' θ
  have h3 := Real.sin_sq_add_cos_sq θ
  nlinarith

noncomputable def fejerKernel (n : ℕ) (y : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
    ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (y : ℂ))).re

lemma fejerKernel_eq_norm_sq (n : ℕ) (hn : 1 ≤ n) (y : ℝ) :
    fejerKernel n y =
      (1 / ((n : ℝ) ^ 2)) *
        ‖∑ m ∈ Finset.range n,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ))‖ ^ 2 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : ℂ := ∑ m ∈ Finset.range n,
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ))
  have hconj : starRingEnd ℂ S =
      ∑ r ∈ Finset.range n,
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (y : ℂ))) := by
    simp only [S, map_sum, ← Complex.exp_conj]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  have hprod : S * starRingEnd ℂ S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsum := geom_norm_sq_eq_fejer n y
  have hscale :
      ∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
          ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (y : ℂ)) =
        (1 / ((n : ℂ) ^ 2)) *
          ∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
            (((n : ℤ) - (k.natAbs : ℤ) : ℤ) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (y : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Int.cast_sub, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]
    field_simp [hn_ne]
  unfold fejerKernel
  rw [hscale, ← hsum, ← hconj, hprod]
  have : (1 / ((n : ℂ) ^ 2)) * ((‖S‖ ^ 2 : ℝ) : ℂ) =
      (((1 / ((n : ℝ) ^ 2)) * ‖S‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [this, Complex.ofReal_re]

lemma fejerKernel_nonneg (n : ℕ) (hn : 1 ≤ n) (y : ℝ) : 0 ≤ fejerKernel n y := by
  rw [fejerKernel_eq_norm_sq n hn y]
  positivity

lemma fejerKernel_eq_sin_ratio (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hsin : Real.sin (Real.pi * y) ≠ 0) :
    fejerKernel n y =
      (Real.sin (Real.pi * (n : ℝ) * y)) ^ 2 / (((n : ℝ) ^ 2) * (Real.sin (Real.pi * y)) ^ 2) := by
  rw [fejerKernel_eq_norm_sq n hn y]
  let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))
  have hsum_pow :
      ∑ m ∈ Finset.range n,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ)) =
      ∑ m ∈ Finset.range n, z ^ m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [z, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum_pow]
  have hgeom : (∑ m ∈ Finset.range n, z ^ m) * (z - 1) = z ^ n - 1 := geom_sum_mul z n
  have hzn : z ^ n = Complex.exp (2 * ((Real.pi * (n : ℝ) * y : ℝ) : ℂ) * Complex.I) := by
    simp only [z, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hz : z = Complex.exp (2 * ((Real.pi * y : ℝ) : ℂ) * Complex.I) := by
    simp only [z]
    congr 1
    push_cast
    ring
  have hnorm_eq : ‖∑ m ∈ Finset.range n, z ^ m‖ ^ 2 * ‖z - 1‖ ^ 2 = ‖z ^ n - 1‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, hgeom]
  rw [hzn, show ‖z - 1‖ ^ 2 = ‖Complex.exp (2 * ((Real.pi * y : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 by
    rw [hz]] at hnorm_eq
  rw [norm_exp_two_pi_I_sub_one_sq (Real.pi * y),
    norm_exp_two_pi_I_sub_one_sq (Real.pi * (n : ℝ) * y)] at hnorm_eq
  have hsin_sq_ne : (Real.sin (Real.pi * y)) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  have hratio : ‖∑ m ∈ Finset.range n, z ^ m‖ ^ 2 =
      (Real.sin (Real.pi * (n : ℝ) * y)) ^ 2 / (Real.sin (Real.pi * y)) ^ 2 := by
    field_simp [hsin_sq_ne]
    linarith
  rw [hratio]
  ring

lemma sum_fejerKernel_grid (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    ∑ j ∈ Finset.range n, fejerKernel n (x - (j : ℝ) / (n : ℝ)) = 1 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hre :
      ∑ j ∈ Finset.range n, fejerKernel n (x - (j : ℝ) / (n : ℝ)) =
        (∑ j ∈ Finset.range n,
          ∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
            ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                ((x - (j : ℝ) / (n : ℝ) : ℝ) : ℂ))).re := by
    rw [Complex.re_sum]
    rfl
  rw [hre, Finset.sum_comm]
  have hinner :
      ∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
        ∑ j ∈ Finset.range n,
          ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
              ((x - (j : ℝ) / (n : ℝ) : ℝ) : ℂ)) = 1 := by
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp only [Int.natAbs_zero, Nat.cast_zero, zero_div, sub_zero, mul_one, Int.cast_zero,
        mul_zero, zero_mul, Complex.exp_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp [hn_ne]
    · intro k hk hkne
      have hfac :
          ∑ j ∈ Finset.range n,
              ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                  ((x - (j : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
            ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) *
              ∑ j ∈ Finset.range n,
                (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)))) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ))) ^ j =
            ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ))) ^ j) by ring]
        apply congrArg (((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) * ·)
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hfac]
      set ζ : ℂ := Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)))
      have hζn : ζ ^ n = 1 := by
        simp only [ζ, ← Complex.exp_nat_mul]
        have : (n : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ))) =
            ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast
          field_simp [hn_ne]
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      have hζne : ζ ≠ 1 := by
        intro heq
        rw [Complex.exp_eq_one_iff] at heq
        rcases heq with ⟨m, hm⟩
        have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hkm : -(k : ℂ) / (n : ℂ) = (m : ℂ) := by
          apply mul_left_cancel₀ hpi_ne
          have : 2 * (Real.pi : ℂ) * Complex.I * (-(k : ℂ) / (n : ℂ)) =
              -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)) := by ring
          rw [this, hm]
          ring
        have hkm' : -(k : ℂ) = (n : ℂ) * (m : ℂ) := by
          field_simp [hn_ne] at hkm
          exact hkm
        have hkmZ : -k = (n : ℤ) * m := by
          exact_mod_cast hkm'
        simp only [Finset.mem_Icc] at hk
        have hdiv : (n : ℤ) ∣ k := ⟨-m, by linarith⟩
        rcases hdiv with ⟨q, hq⟩
        have hq0 : q = 0 := by nlinarith
        exact hkne (by rw [hq, hq0, mul_zero])
      have hgeom : ∑ j ∈ Finset.range n, ζ ^ j = 0 := by
        have := geom_sum_mul ζ n
        rw [hζn, sub_self] at this
        exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hζne)
      rw [hgeom, mul_zero]
    · intro habs
      exact (habs h0_mem).elim
  rw [hinner, Complex.one_re]

/-! ### Part 1: Explicit Vaaler coefficients `v0`, `q0` (for `a = 0`) -/

noncomputable def q0 (n K : ℕ) (k : ℤ) : ℂ :=
  if k.natAbs < n then
    ((1 / (2 * (n : ℝ)) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
      (1 + Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ))))
  else 0

noncomputable def v0 (n K : ℕ) (k : ℤ) : ℂ :=
  if k = 0 then ((K : ℂ) / (n : ℂ))
  else if k.natAbs < n then
    (((1 / (n : ℝ)) *
        ((1 - (k.natAbs : ℝ) / (n : ℝ)) *
            (Real.cos (Real.pi * (k.natAbs : ℝ) / (n : ℝ)) /
              Real.sin (Real.pi * (k.natAbs : ℝ) / (n : ℝ))) +
          1 / Real.pi) *
        Real.sin (Real.pi * (k.natAbs : ℝ) * ((K : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (Real.pi : ℂ) * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ)))
  else 0

noncomputable def trigPoly (n : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
    c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))).re

lemma q0_zero (n K : ℕ) (hn : 1 ≤ n) : q0 n K 0 = 1 / (n : ℂ) := by
  have h0 : (0 : ℤ).natAbs < n := by simp; omega
  unfold q0
  rw [ite_eq_left h0]
  simp only [Int.natAbs_zero, Nat.cast_zero, zero_div, sub_zero, mul_one, Int.cast_zero,
    mul_zero, zero_mul, neg_zero, Complex.exp_zero]
  push_cast
  ring

lemma v0_zero (n K : ℕ) : v0 n K 0 = (K : ℂ) / (n : ℂ) := by
  simp [v0]

lemma q0_neg (n K : ℕ) (k : ℤ) : q0 n K (-k) = star (q0 n K k) := by
  unfold q0
  rw [Int.natAbs_neg]
  split_ifs with h
  · simp only [Complex.star_def, map_mul, Complex.conj_ofReal, map_add, map_one, ← Complex.exp_conj]
    congr 3
    simp only [map_neg, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_intCast, Int.cast_neg]
    ring
  · simp

lemma v0_neg (n K : ℕ) (k : ℤ) : v0 n K (-k) = star (v0 n K k) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [v0]
  · have hneg0 : -k ≠ 0 := neg_ne_zero.mpr hk0
    unfold v0
    rw [ite_eq_right hneg0, ite_eq_right hk0, Int.natAbs_neg]
    split_ifs with hlt
    · simp only [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 1
      congr 1
      simp only [map_neg, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, Int.cast_neg]
      ring
    · simp

lemma q0_eq_zero_of_le (n K : ℕ) (k : ℤ) (hk : n ≤ k.natAbs) : q0 n K k = 0 := by
  unfold q0
  rw [ite_eq_right (not_lt.mpr hk)]

lemma v0_eq_zero_of_le (n K : ℕ) (k : ℤ) (hk : n ≤ k.natAbs) (hn : 1 ≤ n) : v0 n K k = 0 := by
  have hk0 : k ≠ 0 := by
    intro h; rw [h, Int.natAbs_zero] at hk; omega
  unfold v0
  rw [ite_eq_right hk0, ite_eq_right (not_lt.mpr hk)]

lemma norm_q0_le (n K : ℕ) (hn : 1 ≤ n) (k : ℤ) : ‖q0 n K k‖ ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  unfold q0
  split_ifs with hlt
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcoeff_nonneg : 0 ≤ 1 / (2 * (n : ℝ)) * (1 - (k.natAbs : ℝ) / (n : ℝ)) := by
      have hk_le : (k.natAbs : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hlt
      have : (k.natAbs : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hk_le
      positivity
    rw [abs_of_nonneg hcoeff_nonneg]
    have hcoeff_le : 1 / (2 * (n : ℝ)) * (1 - (k.natAbs : ℝ) / (n : ℝ)) ≤ 1 / (2 * (n : ℝ)) := by
      have h1 : 0 ≤ (k.natAbs : ℝ) / (n : ℝ) := by positivity
      have h2 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
      nlinarith
    have hexp_norm :
        ‖1 + Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
          ((K : ℝ) / (n : ℝ) : ℂ)))‖ ≤ 2 := by
      calc ‖1 + Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
              ((K : ℝ) / (n : ℝ) : ℂ)))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
              ((K : ℝ) / (n : ℝ) : ℂ)))‖ := norm_add_le _ _
        _ = 1 + 1 := by
          rw [norm_one]
          have : -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ)) =
              ((-(2 * Real.pi * (k : ℝ) * ((K : ℝ) / (n : ℝ))) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        _ = 2 := by norm_num
    calc 1 / (2 * (n : ℝ)) * (1 - (k.natAbs : ℝ) / (n : ℝ)) *
          ‖1 + Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
            ((K : ℝ) / (n : ℝ) : ℂ)))‖
        ≤ 1 / (2 * (n : ℝ)) * 2 :=
          mul_le_mul hcoeff_le hexp_norm (norm_nonneg _) (by positivity)
      _ = 1 / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
  · rw [norm_zero]
    positivity

lemma norm_v0_le (n K : ℕ) (k : ℤ) (hk : k ≠ 0) :
    ‖v0 n K k‖ ≤ |Real.sin (Real.pi * (k : ℝ) * ((K : ℝ) / (n : ℝ)))| /
      (Real.pi * (k.natAbs : ℝ)) := by
  unfold v0
  rw [ite_eq_right hk]
  split_ifs with hlt
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hlt)
    have hk_pos : (0 : ℝ) < k.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk)
    have ht0 : 0 < (k.natAbs : ℝ) / (n : ℝ) := div_pos hk_pos hn_pos
    have ht1 : (k.natAbs : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hlt)
    have hwb := vaaler_weight_bounds ht0 ht1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp_norm :
        ‖Complex.exp (-(Complex.I * (Real.pi : ℂ) * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ)))‖ = 1 := by
      have : -(Complex.I * (Real.pi : ℂ) * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ)) =
          ((-(Real.pi * (k : ℝ) * ((K : ℝ) / (n : ℝ))) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one, abs_mul]
    have hw_nonneg :
        0 ≤ 1 / (n : ℝ) * ((1 - (k.natAbs : ℝ) / (n : ℝ)) *
          (Real.cos (Real.pi * (k.natAbs : ℝ) / (n : ℝ)) /
            Real.sin (Real.pi * (k.natAbs : ℝ) / (n : ℝ))) + 1 / Real.pi) := by
      have harg : Real.pi * (k.natAbs : ℝ) / (n : ℝ) = Real.pi * ((k.natAbs : ℝ) / (n : ℝ)) := by
        ring
      rw [harg]
      exact mul_nonneg (by positivity) hwb.1
    have hw_le :
        1 / (n : ℝ) * ((1 - (k.natAbs : ℝ) / (n : ℝ)) *
          (Real.cos (Real.pi * (k.natAbs : ℝ) / (n : ℝ)) /
            Real.sin (Real.pi * (k.natAbs : ℝ) / (n : ℝ))) + 1 / Real.pi) ≤
          1 / (Real.pi * (k.natAbs : ℝ)) := by
      have harg : Real.pi * (k.natAbs : ℝ) / (n : ℝ) = Real.pi * ((k.natAbs : ℝ) / (n : ℝ)) := by
        ring
      rw [harg]
      calc 1 / (n : ℝ) * ((1 - (k.natAbs : ℝ) / (n : ℝ)) *
            (Real.cos (Real.pi * ((k.natAbs : ℝ) / (n : ℝ))) /
              Real.sin (Real.pi * ((k.natAbs : ℝ) / (n : ℝ)))) + 1 / Real.pi)
          ≤ 1 / (n : ℝ) * (1 / (Real.pi * ((k.natAbs : ℝ) / (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left hwb.2 (by positivity)
        _ = 1 / (Real.pi * (k.natAbs : ℝ)) := by
            field_simp [ne_of_gt hn_pos, Real.pi_ne_zero, ne_of_gt hk_pos]
    have hsin_abs :
        |Real.sin (Real.pi * (k.natAbs : ℝ) * ((K : ℝ) / (n : ℝ)))| =
          |Real.sin (Real.pi * (k : ℝ) * ((K : ℝ) / (n : ℝ)))| := by
      rcases Int.natAbs_eq k with hpos | hneg
      · have hk_eq : (k : ℝ) = (k.natAbs : ℝ) := by
          conv_lhs => rw [hpos]
          simp
        rw [hk_eq]
      · have hk_eq : (k : ℝ) = -(k.natAbs : ℝ) := by
          conv_lhs => rw [hneg]
          simp
        rw [hk_eq]
        have : Real.pi * -(k.natAbs : ℝ) * ((K : ℝ) / (n : ℝ)) =
            -(Real.pi * (k.natAbs : ℝ) * ((K : ℝ) / (n : ℝ))) := by ring
        rw [this, Real.sin_neg, abs_neg]
    rw [abs_of_nonneg hw_nonneg, hsin_abs]
    calc (1 / (n : ℝ) * ((1 - (k.natAbs : ℝ) / (n : ℝ)) *
            (Real.cos (Real.pi * (k.natAbs : ℝ) / (n : ℝ)) /
              Real.sin (Real.pi * (k.natAbs : ℝ) / (n : ℝ))) + 1 / Real.pi)) *
            |Real.sin (Real.pi * (k : ℝ) * ((K : ℝ) / (n : ℝ)))|
        ≤ (1 / (Real.pi * (k.natAbs : ℝ))) *
            |Real.sin (Real.pi * (k : ℝ) * ((K : ℝ) / (n : ℝ)))| :=
          mul_le_mul_of_nonneg_right hw_le (abs_nonneg _)
      _ = |Real.sin (Real.pi * (k : ℝ) * ((K : ℝ) / (n : ℝ)))| /
            (Real.pi * (k.natAbs : ℝ)) := by ring
  · rw [norm_zero]
    positivity

lemma trigPoly_periodic (n : ℕ) (c : ℤ → ℂ) (x : ℝ) (m : ℤ) :
    trigPoly n c (x + (m : ℝ)) = trigPoly n c x := by
  unfold trigPoly
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun k _ => ?_
  apply congrArg (c k * ·)
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((x + (m : ℝ) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) +
        ((k * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma trigPoly_continuous (n : ℕ) (c : ℤ → ℂ) : Continuous (trigPoly n c) := by
  unfold trigPoly
  fun_prop

lemma trigPoly_q0_eq (n K : ℕ) (x : ℝ) :
    trigPoly n (q0 n K) x =
      (1 / 2) * (fejerKernel n x + fejerKernel n (x - (K : ℝ) / (n : ℝ))) := by
  have h1 :
      ∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
          q0 n K k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) =
        (1 / 2 : ℂ) *
          ((∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
              ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))) +
            (∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
              ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                  ((x - (K : ℝ) / (n : ℝ) : ℝ) : ℂ)))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k.natAbs < n := by
      simp only [Finset.mem_Icc] at hk; omega
    unfold q0
    rw [ite_eq_left hlt]
    have hexp :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
            ((x - (K : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ))) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    push_cast
    ring
  unfold trigPoly fejerKernel
  rw [h1]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re]

lemma trigPoly_q0_le_half (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K < n) (x : ℝ) :
    trigPoly n (q0 n K) x ≤ 1 / 2 := by
  have hn : 1 ≤ n := by omega
  rw [trigPoly_q0_eq]
  have hsum := sum_fejerKernel_grid n hn x
  have hsub : ({0, K} : Finset ℕ) ⊆ Finset.range n := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    rcases hj with rfl | rfl <;> omega
  have hle : ∑ j ∈ ({0, K} : Finset ℕ), fejerKernel n (x - (j : ℝ) / (n : ℝ)) ≤
      ∑ j ∈ Finset.range n, fejerKernel n (x - (j : ℝ) / (n : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => fejerKernel_nonneg n hn _
  have h0K : (0 : ℕ) ≠ K := by omega
  rw [Finset.sum_pair h0K] at hle
  simp only [Nat.cast_zero, zero_div, sub_zero] at hle
  linarith

lemma trigPoly_q0_comp (n K : ℕ) (hKn : K ≤ n) (x : ℝ) :
    trigPoly n (q0 n (n - K)) (x - (K : ℝ) / (n : ℝ)) = trigPoly n (q0 n K) x := by
  unfold trigPoly
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun k hk => ?_
  have hlt : k.natAbs < n := by simp only [Finset.mem_Icc] at hk; omega
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold q0
  rw [ite_eq_left hlt, ite_eq_left hlt]
  have hcast : ((n - K : ℕ) : ℝ) = (n : ℝ) - (K : ℝ) := Nat.cast_sub hKn
  rw [hcast]
  have hsubC : (((n : ℝ) - (K : ℝ) : ℝ) : ℂ) = (n : ℂ) - (K : ℂ) := by push_cast; rfl
  rw [hsubC]
  have hmul :
      (1 + Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
          (((n : ℂ) - (K : ℂ)) / ((n : ℝ) : ℂ))))) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
          ((x - (K : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
      (1 + Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ)))) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) := by
    have he1 :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
            ((x - (K : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ))) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 :
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
            (((n : ℂ) - (K : ℂ)) / ((n : ℝ) : ℂ)))) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ))) =
        1 := by
      rw [← Complex.exp_add]
      have : -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((n : ℂ) - (K : ℂ)) / ((n : ℝ) : ℂ))) +
          -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ)) =
          ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [hn_ne]; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [he1]
    linear_combination Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) * he2
  rw [mul_assoc, hmul, ← mul_assoc]

lemma neg_one_zpow_eq_natAbs (k : ℤ) : (-1 : ℂ) ^ k = (-1 : ℂ) ^ k.natAbs := by
  rcases Int.natAbs_eq k with hpos | hneg
  · conv_lhs => rw [hpos]
    rw [zpow_natCast]
  · conv_lhs => rw [hneg]
    rw [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv]
    rcases Nat.even_or_odd k.natAbs with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, ← two_mul, pow_mul]; norm_num
    · rw [hm, pow_succ, pow_mul]; norm_num

lemma trigPoly_v0_comp (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K < n) (x : ℝ) :
    trigPoly n (v0 n K) x + trigPoly n (v0 n (n - K)) (x - (K : ℝ) / (n : ℝ)) = 1 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum :
      (∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
          v0 n K k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))) +
        (∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
          v0 n (n - K) k *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
              ((x - (K : ℝ) / (n : ℝ) : ℝ) : ℂ))) = 1 := by
    rw [← Finset.sum_add_distrib]
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp only [v0_zero, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      have hcast : ((n - K : ℕ) : ℂ) = (n : ℂ) - (K : ℂ) := Nat.cast_sub (le_of_lt hKn)
      rw [hcast]
      field_simp [hn_ne]
      ring
    · intro k hk hkne
      have hlt : k.natAbs < n := by simp only [Finset.mem_Icc] at hk; omega
      simp only [v0, ite_eq_right hkne, ite_eq_left hlt]
      have hcastR : ((n - K : ℕ) : ℝ) = (n : ℝ) - (K : ℝ) := Nat.cast_sub (le_of_lt hKn)
      have hsin_comp :
          Real.sin (Real.pi * (k.natAbs : ℝ) * (((n - K : ℕ) : ℝ) / (n : ℝ))) =
            -((-1 : ℝ) ^ k.natAbs) * Real.sin (Real.pi * (k.natAbs : ℝ) * ((K : ℝ) / (n : ℝ))) := by
        rw [hcastR]
        have harg : Real.pi * (k.natAbs : ℝ) * (((n : ℝ) - (K : ℝ)) / (n : ℝ)) =
            (k.natAbs : ℝ) * Real.pi - Real.pi * (k.natAbs : ℝ) * ((K : ℝ) / (n : ℝ)) := by
          have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hnR]
        rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
        ring
      have hexp_comp :
          Complex.exp (-(Complex.I * (Real.pi : ℂ) * (k : ℂ) * (((n - K : ℕ) : ℝ) / (n : ℝ) : ℂ))) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
              ((x - (K : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          ((-1 : ℂ) ^ k.natAbs) *
            (Complex.exp (-(Complex.I * (Real.pi : ℂ) * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        have hsign : Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I)) = (-1 : ℂ) ^ k.natAbs := by
          rw [Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_natAbs]
        rw [← hsign, ← Complex.exp_add]
        have hEq :
            -(Complex.I * (Real.pi : ℂ) * (k : ℂ) * (((n - K : ℕ) : ℝ) / (n : ℝ) : ℂ)) +
              2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((x - (K : ℝ) / (n : ℝ) : ℝ) : ℂ) =
            ((k : ℂ) * ((Real.pi : ℂ) * Complex.I) +
              (-(Complex.I * (Real.pi : ℂ) * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ)) +
                2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))) +
              ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          rw [hcastR]
          push_cast
          field_simp [hn_ne]
          ring
        rw [hEq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hsq : ((-1 : ℂ) ^ k.natAbs) * ((-1 : ℂ) ^ k.natAbs) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [mul_assoc, add_comm, mul_assoc, hexp_comp, hsin_comp]
      set A : ℂ := ((1 / (n : ℝ) *
        ((1 - (k.natAbs : ℝ) / (n : ℝ)) *
            (Real.cos (Real.pi * (k.natAbs : ℝ) / (n : ℝ)) /
              Real.sin (Real.pi * (k.natAbs : ℝ) / (n : ℝ))) +
          1 / Real.pi) : ℝ) : ℂ)
      set S : ℂ := (Real.sin (Real.pi * (k.natAbs : ℝ) * ((K : ℝ) / (n : ℝ))) : ℂ)
      set E : ℂ :=
        Complex.exp (-(Complex.I * (Real.pi : ℂ) * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ))) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))
      have h1 : (((1 / (n : ℝ)) *
            ((1 - (k.natAbs : ℝ) / (n : ℝ)) *
                (Real.cos (Real.pi * (k.natAbs : ℝ) / (n : ℝ)) /
                  Real.sin (Real.pi * (k.natAbs : ℝ) / (n : ℝ))) +
              1 / Real.pi) *
            Real.sin (Real.pi * (k.natAbs : ℝ) * ((K : ℝ) / (n : ℝ))) : ℝ) : ℂ) = A * S := by
        simp [A, S]
      have h2 : (((1 / (n : ℝ)) *
            ((1 - (k.natAbs : ℝ) / (n : ℝ)) *
                (Real.cos (Real.pi * (k.natAbs : ℝ) / (n : ℝ)) /
                  Real.sin (Real.pi * (k.natAbs : ℝ) / (n : ℝ))) +
              1 / Real.pi) *
            (-((-1 : ℝ) ^ k.natAbs) *
              Real.sin (Real.pi * (k.natAbs : ℝ) * ((K : ℝ) / (n : ℝ)))) : ℝ) : ℂ) =
          A * (-((-1 : ℂ) ^ k.natAbs) * S) := by
        simp [A, S]
      rw [h1, h2]
      linear_combination -(A * S * E) * hsq
    · intro habs; exact (habs h0_mem).elim
  unfold trigPoly
  rw [← Complex.add_re, hsum, Complex.one_re]

/-! ### Part 1: Relating `trigPoly n (v0 n K) x` to Fejér + cotangent outside the arc -/

lemma trap_geom_coeff (n K : ℕ) (hK1 : 1 ≤ K) (k : ℤ) (hk0 : k ≠ 0) (hklt : k.natAbs < n) :
    (1 / 2 : ℂ) +
      (∑ j ∈ Finset.Icc 1 (K - 1),
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((j : ℝ) / (n : ℝ) : ℂ)))) +
      (1 / 2 : ℂ) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ))) =
      (((Real.cos (Real.pi * (k.natAbs : ℝ) / (n : ℝ)) /
          Real.sin (Real.pi * (k.natAbs : ℝ) / (n : ℝ))) *
        Real.sin (Real.pi * (k.natAbs : ℝ) * ((K : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (Real.pi : ℂ) * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hklt)
  have hα_pos : 0 < Real.pi * (k.natAbs : ℝ) / (n : ℝ) := by
    have : (0 : ℝ) < k.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk0)
    positivity
  have hα_lt : Real.pi * (k.natAbs : ℝ) / (n : ℝ) < Real.pi := by
    have : (k.natAbs : ℝ) < (n : ℝ) := by exact_mod_cast hklt
    rw [div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  let α : ℝ := Real.pi * (k : ℝ) / (n : ℝ)
  let β : ℝ := Real.pi * (k : ℝ) * ((K : ℝ) / (n : ℝ))
  have hsinα_ne : Real.sin α ≠ 0 := by
    rcases Int.natAbs_eq k with hpos | hneg
    · have hk_eq : (k : ℝ) = (k.natAbs : ℝ) := by
        conv_lhs => rw [hpos]
        simp
      have hα_eq : α = Real.pi * (k.natAbs : ℝ) / (n : ℝ) := by dsimp only [α]; rw [hk_eq]
      rw [hα_eq]; exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt)
    · have hk_eq : (k : ℝ) = -(k.natAbs : ℝ) := by
        conv_lhs => rw [hneg]
        simp
      have hα_eq : α = -(Real.pi * (k.natAbs : ℝ) / (n : ℝ)) := by dsimp only [α]; rw [hk_eq]; ring
      rw [hα_eq, Real.sin_neg]
      exact neg_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt))
  have hcot_sin_eq :
      (Real.cos (Real.pi * (k.natAbs : ℝ) / (n : ℝ)) /
          Real.sin (Real.pi * (k.natAbs : ℝ) / (n : ℝ))) *
        Real.sin (Real.pi * (k.natAbs : ℝ) * ((K : ℝ) / (n : ℝ))) =
      (Real.cos α / Real.sin α) * Real.sin β := by
    rcases Int.natAbs_eq k with hpos | hneg
    · have hk_eq : (k : ℝ) = (k.natAbs : ℝ) := by
        conv_lhs => rw [hpos]
        simp
      dsimp only [α, β]; rw [hk_eq]
    · have hk_eq : (k : ℝ) = -(k.natAbs : ℝ) := by
        conv_lhs => rw [hneg]
        simp
      have h1 : α = -(Real.pi * (k.natAbs : ℝ) / (n : ℝ)) := by dsimp only [α]; rw [hk_eq]; ring
      have h2 : β = -(Real.pi * (k.natAbs : ℝ) * ((K : ℝ) / (n : ℝ))) := by
        dsimp only [β]; rw [hk_eq]; ring
      rw [h1, h2, Real.cos_neg, Real.sin_neg, Real.sin_neg]
      ring
  rw [hcot_sin_eq]
  set ζ : ℂ := Complex.exp (-(2 * (α : ℂ) * Complex.I))
  have hζ_pow : ∀ j : ℕ,
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((j : ℝ) / (n : ℝ) : ℂ))) =
        ζ ^ j := by
    intro j
    simp only [ζ, ← Complex.exp_nat_mul]
    congr 1
    dsimp only [α]
    push_cast
    ring
  rw [hζ_pow K]
  have hsum_congr :
      ∑ j ∈ Finset.Icc 1 (K - 1),
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((j : ℝ) / (n : ℝ) : ℂ))) =
        ∑ j ∈ Finset.Icc 1 (K - 1), ζ ^ j :=
    Finset.sum_congr rfl fun j _ => hζ_pow j
  rw [hsum_congr]
  have htrap_factor :
      (1 / 2 : ℂ) + (∑ j ∈ Finset.Icc 1 (K - 1), ζ ^ j) + (1 / 2 : ℂ) * ζ ^ K =
        ((1 + ζ) / 2) * ∑ j ∈ Finset.range K, ζ ^ j := by
    have h1 : ∑ j ∈ Finset.range K, ζ ^ j = 1 + ∑ j ∈ Finset.Icc 1 (K - 1), ζ ^ j := by
      have hsplit : Finset.range K = insert 0 (Finset.Icc 1 (K - 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0not : (0 : ℕ) ∉ Finset.Icc 1 (K - 1) := by simp
      rw [hsplit, Finset.sum_insert h0not, pow_zero]
    have h2 : ζ * ∑ j ∈ Finset.range K, ζ ^ j = (∑ j ∈ Finset.Icc 1 (K - 1), ζ ^ j) + ζ ^ K := by
      rw [Finset.mul_sum]
      have hshift : ∑ j ∈ Finset.range K, ζ * ζ ^ j = ∑ j ∈ Finset.Icc 1 K, ζ ^ j := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro j1 _ j2 _ h; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          refine ⟨j - 1, ?_, by omega⟩; rw [Finset.mem_range]; omega
        · intro j _; rw [pow_succ']
      rw [hshift]
      have hsplit : Finset.Icc 1 K = insert K (Finset.Icc 1 (K - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hKnot : K ∉ Finset.Icc 1 (K - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hKnot, add_comm]
    linear_combination -((1 / 2 : ℂ) * h1) - ((1 / 2 : ℂ) * h2)
  rw [htrap_factor]
  have hζ_sub_one : ζ - 1 =
      -(2 * Complex.I * (Real.sin α : ℂ)) * Complex.exp (-((α : ℂ) * Complex.I)) := by
    have h1 : ζ = Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp (-((α : ℂ) * Complex.I)) := by
      simp only [ζ, ← Complex.exp_add]; congr 1; ring
    have h2 : (1 : ℂ) = Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-((α : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; simp
    have h3 : Complex.exp (-((α : ℂ) * Complex.I)) - Complex.exp ((α : ℂ) * Complex.I) =
        -(2 * Complex.I * (Real.sin α : ℂ)) := by
      have ha := Complex.exp_mul_I (α : ℂ)
      have hb := Complex.exp_mul_I (-(α : ℂ))
      rw [show -((α : ℂ) * Complex.I) = (-(α : ℂ)) * Complex.I by ring, hb, ha]
      simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      ring
    rw [h1, h2]
    linear_combination Complex.exp (-((α : ℂ) * Complex.I)) * h3
  have hζ_add_one : 1 + ζ =
      (2 * (Real.cos α : ℂ)) * Complex.exp (-((α : ℂ) * Complex.I)) := by
    have h1 : ζ = Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp (-((α : ℂ) * Complex.I)) := by
      simp only [ζ, ← Complex.exp_add]; congr 1; ring
    have h2 : (1 : ℂ) = Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-((α : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; simp
    have h3 : Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-((α : ℂ) * Complex.I)) =
        2 * (Real.cos α : ℂ) := by
      have ha := Complex.exp_mul_I (α : ℂ)
      have hb := Complex.exp_mul_I (-(α : ℂ))
      rw [show -((α : ℂ) * Complex.I) = (-(α : ℂ)) * Complex.I by ring, hb, ha]
      simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
      ring
    rw [h1, h2]
    linear_combination Complex.exp (-((α : ℂ) * Complex.I)) * h3
  have hζK_sub_one : ζ ^ K - 1 =
      -(2 * Complex.I * (Real.sin β : ℂ)) * Complex.exp (-((β : ℂ) * Complex.I)) := by
    have hζK : ζ ^ K = Complex.exp (-(2 * (β : ℂ) * Complex.I)) := by
      simp only [ζ, ← Complex.exp_nat_mul]
      congr 1
      dsimp only [α, β]
      push_cast
      ring
    have h1 : ζ ^ K = Complex.exp (-((β : ℂ) * Complex.I)) * Complex.exp (-((β : ℂ) * Complex.I)) := by
      rw [hζK, ← Complex.exp_add]; congr 1; ring
    have h2 : (1 : ℂ) = Complex.exp ((β : ℂ) * Complex.I) * Complex.exp (-((β : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; simp
    have h3 : Complex.exp (-((β : ℂ) * Complex.I)) - Complex.exp ((β : ℂ) * Complex.I) =
        -(2 * Complex.I * (Real.sin β : ℂ)) := by
      have ha := Complex.exp_mul_I (β : ℂ)
      have hb := Complex.exp_mul_I (-(β : ℂ))
      rw [show -((β : ℂ) * Complex.I) = (-(β : ℂ)) * Complex.I by ring, hb, ha]
      simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      ring
    rw [h1, h2]
    linear_combination Complex.exp (-((β : ℂ) * Complex.I)) * h3
  have hsinC : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinα_ne
  have hζ_sub_ne : ζ - 1 ≠ 0 := by
    rw [hζ_sub_one]
    exact mul_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsinC))
      (Complex.exp_ne_zero _)
  apply mul_right_cancel₀ hζ_sub_ne
  rw [mul_assoc, geom_sum_mul, hζ_add_one, hζK_sub_one, hζ_sub_one]
  have hβ_exp :
      Complex.exp (-(Complex.I * (Real.pi : ℂ) * (k : ℂ) * ((K : ℝ) / (n : ℝ) : ℂ))) =
        Complex.exp (-((β : ℂ) * Complex.I)) := by
    congr 1; dsimp only [β]; push_cast; ring
  rw [hβ_exp]
  simp only [Complex.ofReal_mul, Complex.ofReal_div]
  field_simp [hsinC]

lemma trigPoly_v0_eq_fejer_plus_cot (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K < n) (x : ℝ)
    (hsin0 : Real.sin (Real.pi * x) ≠ 0)
    (hsinL : Real.sin (Real.pi * (x - (K : ℝ) / (n : ℝ))) ≠ 0) :
    trigPoly n (v0 n K) x =
      (1 / 2) * fejerKernel n x +
        (∑ j ∈ Finset.Icc 1 (K - 1), fejerKernel n (x - (j : ℝ) / (n : ℝ))) +
        (1 / 2) * fejerKernel n (x - (K : ℝ) / (n : ℝ)) +
        ((Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 / (Real.pi * (n : ℝ))) *
          (Real.cos (Real.pi * x) / Real.sin (Real.pi * x) -
            Real.cos (Real.pi * (x - (K : ℝ) / (n : ℝ))) /
              Real.sin (Real.pi * (x - (K : ℝ) / (n : ℝ)))) := by
  have hn1 : 1 ≤ n := by omega
  have hnR_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let L : ℝ := (K : ℝ) / (n : ℝ)
  let cTrap : ℤ → ℂ := fun k =>
    if k = 0 then (K : ℂ) / (n : ℂ)
    else if k.natAbs < n then
      ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) *
          (Real.cos (Real.pi * (k.natAbs : ℝ) / (n : ℝ)) /
            Real.sin (Real.pi * (k.natAbs : ℝ) / (n : ℝ))) *
          Real.sin (Real.pi * (k.natAbs : ℝ) * L) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (Real.pi : ℂ) * (k : ℂ) * (L : ℂ)))
    else 0
  let cCot : ℤ → ℂ := fun k =>
    if k = 0 then 0
    else if k.natAbs < n then
      ((1 / (Real.pi * (n : ℝ)) * Real.sin (Real.pi * (k.natAbs : ℝ) * L) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (Real.pi : ℂ) * (k : ℂ) * (L : ℂ)))
    else 0
  have hv_split : ∀ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
      v0 n K k = cTrap k + cCot k := by
    intro k hk
    have hlt : k.natAbs < n := by simp only [Finset.mem_Icc] at hk; omega
    by_cases hk0 : k = 0
    · simp [v0, cTrap, cCot, hk0]
    · simp only [v0, cTrap, cCot, L, ite_eq_right hk0, ite_eq_left hlt]
      push_cast
      ring
  have hpoly_split :
      trigPoly n (v0 n K) x = trigPoly n cTrap x + trigPoly n cCot x := by
    unfold trigPoly
    rw [← Complex.add_re, ← Finset.sum_add_distrib]
    apply congrArg Complex.re
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hv_split k hk, add_mul]
  -- Part A: trigPoly n cTrap x = trapezoidal sum of fejerKernels
  have hA :
      trigPoly n cTrap x =
        (1 / 2) * fejerKernel n x +
          (∑ j ∈ Finset.Icc 1 (K - 1), fejerKernel n (x - (j : ℝ) / (n : ℝ))) +
          (1 / 2) * fejerKernel n (x - L) := by
    have hC :
        ∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
            cTrap k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) =
          (1 / 2 : ℂ) *
            (∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
              ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))) +
          (∑ j ∈ Finset.Icc 1 (K - 1),
            ∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
              ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                  ((x - (j : ℝ) / (n : ℝ) : ℝ) : ℂ))) +
          (1 / 2 : ℂ) *
            (∑ k ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1),
              ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((x - L : ℝ) : ℂ))) := by
      rw [Finset.sum_comm (s := Finset.Icc 1 (K - 1)), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : k.natAbs < n := by simp only [Finset.mem_Icc] at hk; omega
      by_cases hk0 : k = 0
      · subst hk0
        simp only [cTrap, ite_eq_left rfl, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
          mul_one, Int.natAbs_zero, Nat.cast_zero, zero_div, sub_zero, Finset.sum_const,
          Nat.card_Icc, nsmul_eq_mul]
        have hcard : (K - 1 + 1 - 1 : ℕ) = K - 1 := by omega
        rw [hcard]
        have hKcast : ((K - 1 : ℕ) : ℂ) = (K : ℂ) - 1 := Nat.cast_sub hK1
        rw [hKcast]
        push_cast
        ring
      · simp only [cTrap, L, ite_eq_right hk0, ite_eq_left hlt]
        have hfactor_j : ∀ j : ℕ,
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                ((x - (j : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((j : ℝ) / (n : ℝ) : ℂ))) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) := by
          intro j; rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hsum_j :
            ∑ j ∈ Finset.Icc 1 (K - 1),
                ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                    ((x - (j : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
              ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
                (∑ j ∈ Finset.Icc 1 (K - 1),
                  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                    ((j : ℝ) / (n : ℝ) : ℂ)))) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hfactor_j j]; ring
        rw [hsum_j, hfactor_j K]
        have hgeom := trap_geom_coeff n K hK1 k hk0 hlt
        have hrhs :
            (1 / 2 : ℂ) * (((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))) +
              ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
                (∑ j ∈ Finset.Icc 1 (K - 1),
                  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                    ((j : ℝ) / (n : ℝ) : ℂ)))) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) +
              (1 / 2 : ℂ) * (((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
                (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                  ((K : ℝ) / (n : ℝ) : ℂ))) *
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)))) =
            ((1 / (n : ℝ) * (1 - (k.natAbs : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
              ((1 / 2 : ℂ) +
                (∑ j ∈ Finset.Icc 1 (K - 1),
                  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                    ((j : ℝ) / (n : ℝ) : ℂ)))) +
                (1 / 2 : ℂ) *
                  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
                    ((K : ℝ) / (n : ℝ) : ℂ)))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) := by ring
        rw [hrhs, hgeom]
        push_cast
        ring
    unfold trigPoly fejerKernel
    rw [hC, Complex.add_re, Complex.add_re,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    congr 1
    congr 1
    exact Complex.re_sum _ _
  -- Part B: trigPoly n cCot x = cotangent difference
  have hB :
      trigPoly n cCot x =
        ((Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 / (Real.pi * (n : ℝ))) *
          (Real.cos (Real.pi * x) / Real.sin (Real.pi * x) -
            Real.cos (Real.pi * (x - L)) / Real.sin (Real.pi * (x - L))) := by
    have hcot_sin :
        trigPoly n cCot x =
          (1 / (Real.pi * (n : ℝ))) *
            ∑ m ∈ Finset.Icc 1 (n - 1),
              (Real.sin (2 * Real.pi * (m : ℝ) * x) -
                Real.sin (2 * Real.pi * (m : ℝ) * (x - L))) := by
      unfold trigPoly
      rw [Complex.re_sum]
      have hsplit : Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1) =
          insert 0 (Finset.Icc (1 - (n : ℤ)) (-1) ∪ Finset.Icc 1 ((n : ℤ) - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
      have h0not : (0 : ℤ) ∉ Finset.Icc (1 - (n : ℤ)) (-1) ∪ Finset.Icc 1 ((n : ℤ) - 1) := by
        simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc (1 - (n : ℤ)) (-1)) (Finset.Icc 1 ((n : ℤ) - 1)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2; omega
      rw [hsplit, Finset.sum_insert h0not, Finset.sum_union hdisj]
      simp only [cCot, ite_eq_left rfl, zero_mul, Complex.zero_re, zero_add]
      have hneg_sum :
          ∑ k ∈ Finset.Icc (1 - (n : ℤ)) (-1),
              (cCot k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))).re =
            ∑ m ∈ Finset.Icc 1 (n - 1),
              (cCot (m : ℤ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))).re := by
        refine Finset.sum_bij (fun k _ => k.natAbs) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
        · intro m hm; rw [Finset.mem_Icc] at hm
          refine ⟨-(m : ℤ), ?_, by simp⟩
          rw [Finset.mem_Icc]; omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have hkneg : k = -(k.natAbs : ℤ) := by omega
          have hk0 : k ≠ 0 := by omega
          have hlt : k.natAbs < n := by omega
          have hm0 : (k.natAbs : ℤ) ≠ 0 := by omega
          simp only [cCot, ite_eq_right hk0, ite_eq_right hm0, ite_eq_left hlt, Int.natAbs_natCast]
          rw [← Complex.conj_re]
          apply congrArg Complex.re
          simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          conv_lhs => rw [mul_assoc, ← Complex.exp_add]
          conv_rhs => rw [mul_assoc, ← Complex.exp_add]
          apply congrArg (_ * ·)
          apply congrArg Complex.exp
          conv_lhs => rw [hkneg]
          simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            map_natCast, Int.cast_neg, Int.cast_natCast]
          ring
      have hpos_sum :
          ∑ k ∈ Finset.Icc 1 ((n : ℤ) - 1),
              (cCot k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))).re =
            ∑ m ∈ Finset.Icc 1 (n - 1),
              (cCot (m : ℤ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))).re := by
        refine Finset.sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
        · intro m hm; rw [Finset.mem_Icc] at hm
          refine ⟨(m : ℤ), ?_, by simp⟩
          rw [Finset.mem_Icc]; omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have htoNat : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
          have htoNatC : ((k.toNat : ℕ) : ℂ) = (k : ℂ) := by exact_mod_cast htoNat
          rw [htoNat, htoNatC]
      rw [hneg_sum, hpos_sum, ← two_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hm0 : (m : ℤ) ≠ 0 := by omega
      have hmlt : m < n := by omega
      simp only [cCot, ite_eq_right hm0, Int.natAbs_natCast, ite_eq_left hmlt, Int.cast_natCast]
      rw [mul_assoc, ← Complex.exp_add]
      have hphase :
          -(Complex.I * (Real.pi : ℂ) * (m : ℂ) * (L : ℂ)) +
              2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ) =
            (((Real.pi * (m : ℝ) * (2 * x - L) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [hphase, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have htrig :
          2 * (Real.sin (Real.pi * (m : ℝ) * L) * Real.cos (Real.pi * (m : ℝ) * (2 * x - L))) =
            Real.sin (2 * Real.pi * (m : ℝ) * x) -
              Real.sin (2 * Real.pi * (m : ℝ) * (x - L)) := by
        have h1 : 2 * Real.pi * (m : ℝ) * x =
            Real.pi * (m : ℝ) * L + Real.pi * (m : ℝ) * (2 * x - L) := by ring
        have h2 : 2 * Real.pi * (m : ℝ) * (x - L) =
            Real.pi * (m : ℝ) * (2 * x - L) - Real.pi * (m : ℝ) * L := by ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      rw [← htrig]
      ring
    rw [hcot_sin]
    have hid1 := sin_sq_mul_cos_eq_sum n hn1 (Real.pi * x)
    have hid2 := sin_sq_mul_cos_eq_sum n hn1 (Real.pi * (x - L))
    have hdiv1 :
        (Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) =
          (1 / 2) * Real.sin (2 * Real.pi * (n : ℝ) * x) +
            ∑ m ∈ Finset.Icc 1 (n - 1), Real.sin (2 * Real.pi * (m : ℝ) * x) := by
      have hmul := hid1
      have hsum_f :
          ∑ m ∈ Finset.Icc 1 (n - 1), Real.sin (2 * (m : ℝ) * (Real.pi * x)) * Real.sin (Real.pi * x) =
            (∑ m ∈ Finset.Icc 1 (n - 1), Real.sin (2 * Real.pi * (m : ℝ) * x)) * Real.sin (Real.pi * x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by ring_nf
      rw [hsum_f] at hmul
      have harg1 : (n : ℝ) * (Real.pi * x) = Real.pi * (n : ℝ) * x := by ring
      have harg2 : 2 * (n : ℝ) * (Real.pi * x) = 2 * Real.pi * (n : ℝ) * x := by ring
      rw [harg1, harg2] at hmul
      apply mul_right_cancel₀ hsin0
      have hlhs :
          (Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) *
            Real.sin (Real.pi * x) =
          (Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 * Real.cos (Real.pi * x) := by
        rw [mul_assoc, div_mul_cancel₀ _ hsin0]
      rw [hlhs, add_mul, hmul]
    have hdiv2 :
        (Real.sin (Real.pi * (n : ℝ) * (x - L))) ^ 2 *
            (Real.cos (Real.pi * (x - L)) / Real.sin (Real.pi * (x - L))) =
          (1 / 2) * Real.sin (2 * Real.pi * (n : ℝ) * (x - L)) +
            ∑ m ∈ Finset.Icc 1 (n - 1), Real.sin (2 * Real.pi * (m : ℝ) * (x - L)) := by
      have hmul := hid2
      have hsum_f :
          ∑ m ∈ Finset.Icc 1 (n - 1),
              Real.sin (2 * (m : ℝ) * (Real.pi * (x - L))) * Real.sin (Real.pi * (x - L)) =
            (∑ m ∈ Finset.Icc 1 (n - 1), Real.sin (2 * Real.pi * (m : ℝ) * (x - L))) *
              Real.sin (Real.pi * (x - L)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by ring_nf
      rw [hsum_f] at hmul
      have harg1 : (n : ℝ) * (Real.pi * (x - L)) = Real.pi * (n : ℝ) * (x - L) := by ring
      have harg2 : 2 * (n : ℝ) * (Real.pi * (x - L)) = 2 * Real.pi * (n : ℝ) * (x - L) := by ring
      rw [harg1, harg2] at hmul
      apply mul_right_cancel₀ hsinL
      have hlhs :
          (Real.sin (Real.pi * (n : ℝ) * (x - L))) ^ 2 *
              (Real.cos (Real.pi * (x - L)) / Real.sin (Real.pi * (x - L))) *
            Real.sin (Real.pi * (x - L)) =
          (Real.sin (Real.pi * (n : ℝ) * (x - L))) ^ 2 * Real.cos (Real.pi * (x - L)) := by
        rw [mul_assoc, div_mul_cancel₀ _ hsinL]
      rw [hlhs, add_mul, hmul]
    have hsin_sq_shift :
        (Real.sin (Real.pi * (n : ℝ) * (x - L))) ^ 2 = (Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 := by
      have harg : Real.pi * (n : ℝ) * (x - L) = Real.pi * (n : ℝ) * x - (K : ℝ) * Real.pi := by
        simp only [L]; field_simp [hnR_ne]
      rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      have hsq : ((-1 : ℝ) ^ K) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    have hsin_2n_shift :
        Real.sin (2 * Real.pi * (n : ℝ) * (x - L)) = Real.sin (2 * Real.pi * (n : ℝ) * x) := by
      have harg : 2 * Real.pi * (n : ℝ) * (x - L) =
          2 * Real.pi * (n : ℝ) * x - ((2 * K : ℕ) : ℝ) * Real.pi := by
        simp only [L]; push_cast; field_simp [hnR_ne]
      rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      have heven : (-1 : ℝ) ^ (2 * K) = 1 := by rw [pow_mul]; norm_num
      rw [heven]
      ring
    rw [hsin_sq_shift, hsin_2n_shift] at hdiv2
    rw [Finset.sum_sub_distrib]
    have hdiff :
        (∑ m ∈ Finset.Icc 1 (n - 1), Real.sin (2 * Real.pi * (m : ℝ) * x)) -
            (∑ m ∈ Finset.Icc 1 (n - 1), Real.sin (2 * Real.pi * (m : ℝ) * (x - L))) =
          (Real.sin (Real.pi * (n : ℝ) * x)) ^ 2 *
            (Real.cos (Real.pi * x) / Real.sin (Real.pi * x) -
              Real.cos (Real.pi * (x - L)) / Real.sin (Real.pi * (x - L))) := by
      linarith
    rw [hdiff]
    ring
  rw [hpoly_split, hA, hB]


end ClosedArcTrigSandwichAux
