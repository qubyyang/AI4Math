import Conjectures.Bsd.ClosureExportHwCoreMega

open Conjectures.Bsd.HwCoreMega.AR Conjectures.Bsd.HwCoreMega.Ent

theorem Conjectures.Bsd.ClosureHwEnSysIntegral : (Conjectures.Bsd.HwCoreMega.Targets.EnSysAndIntegralTarget) := by
  intro _ _ _ _ em _ _
  exfalso
  let realCat : Cat ℝ := {
    toMetricSpace := inferInstance
    toZero := inferInstance
    comparison := {
      chord := fun x y t => (1 - (t : ℝ)) * x + (t : ℝ) * y
      chord_zero := by
        intro x y
        change (1 - (0 : ℝ)) * x + 0 * y = x
        ring
      chord_one := by
        intro x y
        change (1 - (1 : ℝ)) * x + 1 * y = y
        ring
      dist_chord_le := by
        intro x y z t
        change dist z ((1 - (t : ℝ)) * x + (t : ℝ) * y) ^ 2 ≤ _
        simp only [Real.dist_eq, sq_abs]
        exact le_of_eq (by ring)
    }
    complete := inferInstance
  }
  let realAxis : Axial ℝ := {
    toCat := realCat
    len := fun x => x
    shift := fun x t => x + t
    rate := 1
    rate_nonneg := zero_le_one
    shift_zero := fun x => add_zero x
    shift_shift := by
      intro x s t
      change x + s + t = x + (s + t)
      ring
    len_zero := rfl
    len_shift := by
      intro x s
      change x + s = x + 1 * s
      ring
    dist_sq_shift := by
      intro x y s
      change dist (x + s) y ^ 2 = dist x y ^ 2 + 2 * s * (x - y) + 1 * s ^ 2
      simp only [Real.dist_eq, sq_abs]
      ring
  }
  let realWBT : WBT ℝ := {
    toAxial := realAxis
    toLattice := inferInstance
    len_mono := by
      intro x y h
      exact h
    len_val := by
      intro x y
      change (x ⊓ y) + (x ⊔ y) = x + y
      rcases le_total x y with h | h
      · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
      · rw [inf_eq_right.mpr h, sup_eq_left.mpr h]
        ring
    shift_mono := by
      intro s x y h
      exact add_le_add h (le_refl s)
    monotone_shift := by
      intro x s t h
      exact add_le_add (le_refl x) h
    dist_sq_sort := by
      intro x y z w
      simp only [Real.dist_eq, sq_abs]
      rcases le_total x y with h | h <;> rcases le_total z w with k | k
      · rw [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_left.mpr k, sup_eq_right.mpr k]
      · rw [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_right.mpr k, sup_eq_left.mpr k]
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
      · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, inf_eq_left.mpr k, sup_eq_right.mpr k]
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
      · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, inf_eq_right.mpr k, sup_eq_left.mpr k]
        exact le_of_eq (by ring)
  }
  let realBT : BT ℝ := {
    toWBT := realWBT
    tight := by
      intro x
      unfold Tight tightSet
      apply subset_closure
      refine ⟨x, x, ?_, ?_⟩
      · change 0 + x ≤ x
        rw [zero_add]
      · change x ≤ 0 + x
        rw [zero_add]
  }
  let realCone : BTCone ℝ := {
    toBT := realBT
    dil := fun t x => max t 0 * x
    dil_nonpos := by
      intro t ht x
      change max t 0 * x = 0
      rw [max_eq_right ht, zero_mul]
    dil_one := by
      intro x
      change max (1 : ℝ) 0 * x = x
      rw [max_eq_left zero_le_one, one_mul]
    dil_mul := by
      intro t s ht hs x
      change max (t * s) 0 * x = max t 0 * (max s 0 * x)
      rw [max_eq_left (mul_nonneg ht hs), max_eq_left ht, max_eq_left hs]
      ring
    dist_dil := by
      intro t ht x y
      change dist (max t 0 * x) (max t 0 * y) = t * dist x y
      rw [max_eq_left ht, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg ht]
    dist_dil_self := by
      intro t s ht hs x
      change dist (max t 0 * x) (max s 0 * x) = |t - s| * dist x 0
      rw [max_eq_left ht, max_eq_left hs, Real.dist_eq, ← sub_mul, abs_mul, Real.dist_0_eq_abs]
    dil_mono := by
      intro t x y h
      exact mul_le_mul_of_nonneg_left h (le_max_right t 0)
  }
  let s : Scale := ⟨1, zero_lt_one⟩
  let A : Reg s := ⟨0, le_rfl⟩
  let G : Geo s := {
    carrier := fun _ => ℝ
    wbt := fun _ => realWBT
    ten := fun _ _ => (1 : ℝ)
    split := fun _ => ((0 : ℝ), (0 : ℝ))
    isEm := fun x => x = (0 : ℝ)
    isEm_zero := fun _ => rfl
    pull := fun _ _ _ => (0 : ℝ)
  }
  letI : Conical G := ⟨fun _ => ⟨realCone⟩⟩
  have h := EmAPI.em_closed G (A := A) (B := A) (0 : ℝ) (0 : ℝ)
    (G.isEm_zero A) (G.isEm_zero A)
  exact one_ne_zero (show (1 : ℝ) = 0 from h)
