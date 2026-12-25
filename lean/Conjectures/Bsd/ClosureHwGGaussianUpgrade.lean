import Mathlib
import Conjectures.Bsd.ClosureExportHwCoreMega

open Conjectures.Bsd.HwCoreMega

namespace GaussianResetExample

noncomputable section

private def comparison : AR.CATSpace ℝ where
  chord x y t := (1 - (t : ℝ)) * x + (t : ℝ) * y
  chord_zero := by intro x y; simp
  chord_one := by intro x y; simp
  dist_chord_le := by
    intro x y z t
    simp only [Real.dist_eq, sq_abs]
    exact le_of_eq (by ring)

private theorem sort_bound (x y z w : ℝ) :
    dist (min x y) (min z w) ^ 2 + dist (max x y) (max z w) ^ 2 ≤
      dist x z ^ 2 + dist y w ^ 2 := by
  simp only [Real.dist_eq, sq_abs]
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy]
    rcases le_total z w with hzw | hwz
    · rw [min_eq_left hzw, max_eq_right hzw]
    · rw [min_eq_right hwz, max_eq_left hwz]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hwz)]
  · rw [min_eq_right hyx, max_eq_left hyx]
    rcases le_total z w with hzw | hwz
    · rw [min_eq_left hzw, max_eq_right hzw]
      nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr hzw)]
    · rw [min_eq_right hwz, max_eq_left hwz, add_comm]

private def line : AR.WBTCone ℝ where
  toMetricSpace := inferInstance
  toLattice := inferInstance
  zero := (0 : ℝ)
  comparison := comparison
  complete := inferInstance
  len := fun _ => 0
  shift := fun x _ => x
  rate := 0
  rate_nonneg := le_rfl
  shift_zero := fun _ => rfl
  shift_shift := fun _ _ _ => rfl
  len_zero := rfl
  len_shift := by intro x s; ring
  dist_sq_shift := by
    intro x y s
    change dist x y ^ 2 = dist x y ^ 2 + 2 * s * (0 - 0) + 0 * s ^ 2
    ring
  len_mono := fun _ _ _ => le_rfl
  len_val := fun _ _ => rfl
  shift_mono := fun _ _ _ h => h
  monotone_shift := fun _ _ _ _ => le_rfl
  dist_sq_sort := sort_bound
  dil := fun t x => max t 0 * x
  dil_nonpos := by
    intro t ht x
    change max t 0 * x = 0
    rw [max_eq_right ht, zero_mul]
  dil_one := by
    intro x
    rw [max_eq_left zero_le_one, one_mul]
  dil_mul := by
    intro t s ht hs x
    rw [max_eq_left (mul_nonneg ht hs), max_eq_left ht, max_eq_left hs, mul_assoc]
  dist_dil := by
    intro t ht x y
    change dist (max t 0 * x) (max t 0 * y) = t * dist x y
    rw [max_eq_left ht, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg ht]
  dist_dil_self := by
    intro t s ht hs x
    change dist (max t 0 * x) (max s 0 * x) = |t - s| * dist x 0
    rw [max_eq_left ht, max_eq_left hs, Real.dist_eq, Real.dist_eq, sub_zero,
      ← sub_mul, abs_mul]
  dil_mono := by
    intro t x y h
    exact mul_le_mul_of_nonneg_left h (le_max_right t 0)

private def frame : G.Frame where
  Obj := Unit
  unit := ()
  prod := fun _ _ => ()
  copy := fun _ => ()
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  tensorHom := fun _ _ => ()
  pow := fun _ _ => ()

private def web : G.Web frame where
  carrier := fun _ => ℝ
  wbt := fun _ => line
  act := fun _ x => x
  ten := fun x _ => x
  stack := fun _ {_} _ => (0 : ℝ)
  mix := fun _ {_} _ x => x
  powPt := fun _ _ => (0 : ℝ)

private theorem solar_id (X : Type) [AR.WBTCone X] :
    AR.AxialSolar (fun x : X => x) where
  size := fun _ => rfl
  dist_le := fun _ _ => le_rfl
  shift := fun _ _ => rfl

private def stage : G.Bare (fun _ : Unit => (1 : ℝ)) where
  ν_nonneg := fun _ => zero_le_one
  F := frame
  X := web
  Y := fun _ => web
  R := fun _ {_} x => x
  solar := fun _ {A} => @solar_id (web.carrier A) (web.wbt A)

private def tests : G.Tests stage where
  must := {()}
  test := fun _ z => z = fun _ => (0 : ℝ)
  aligned := by
    intro A m z hz v hv
    exact False.elim (hv (Finset.mem_singleton.mpr (Subsingleton.elim v ())))
  centered := by intro A m z hz v; rfl
  anchor := by intro A t; rfl
  act := by intro A B m z g hz; exact hz
  ten := by intro A B m m' z z' hz hz'; exact hz

private theorem fee_eq (A : stage.F.Obj) (s : Finset Unit) (x m : ℝ) :
    stage.fee s (A := A) x m (fun _ => (0 : ℝ)) = ∑ _v ∈ s, -(x * m) := by
  have hlim : Filter.limUnder Filter.atTop (fun _ : ℝ => (0 : ℝ)) = 0 :=
    tendsto_const_nhds.limUnder_eq
  unfold G.Bare.fee
  apply Finset.sum_congr rfl
  intro v _
  change (1 : ℝ) * (Filter.limUnder Filter.atTop (fun t : ℝ =>
    (dist (max t 0 * x) 0 ^ 2 - dist (max t 0 * x) 0 ^ 2) / (2 * t)) -
    (dist x 0 ^ 2 + dist m 0 ^ 2 - dist x m ^ 2) / 2) = -(x * m)
  simp only [sub_self, zero_div, hlim, Real.dist_eq, sq_abs]
  ring

private theorem fee_zero (A : stage.F.Obj) (s : Finset Unit) (m : ℝ) :
    stage.fee s (A := A) (0 : ℝ) m (fun _ => (0 : ℝ)) = 0 := by
  rw [fee_eq A s 0 m]
  simp

private def quotes : G.Quotes stage := fun {_} x a => x = (0 : ℝ) ∧ a = 0

private theorem feasible : G.Feasible tests quotes where
  zero := by intro A; exact ⟨rfl, rfl⟩
  ticks := by intro A I f; exact ⟨rfl, rfl⟩
  ten := by
    intro A B x y a b hx hy
    exact ⟨hx.1, by rw [hx.2, hy.2, add_zero]⟩
  fee_le := by
    intro A x a hx s hs m z hz
    change x = (0 : ℝ) ∧ a = 0 at hx
    change z = fun _ => (0 : ℝ) at hz
    rw [hx.1, hz, hx.2]
    exact le_of_eq (fee_zero A s m)

private theorem reset_contradiction [G.ResetAPI] : False := by
  obtain ⟨h, hn, hw, _⟩ := G.ResetAPI.exists_height feasible
  have lower := hw.lower (A := ()) (1 : ℝ) (s := {()}) (Finset.Subset.refl _)
    (m := (-1 : ℝ)) (z := fun _ => (0 : ℝ)) rfl
  rw [fee_eq () {()} 1 (-1), Finset.sum_singleton] at lower
  have pos : ((0 : ℝ) : WithTop ℝ) < h (A := ()) (1 : ℝ) :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num)) lower
  obtain ⟨n, _, B, y, s, hs, m, z, hz, hlt⟩ := hw.witness (A := ()) (1 : ℝ) 0 pos
  have bound : stage.fee s (A := ()) (0 : ℝ) m z ≤ 0 :=
    feasible.fee_le (A := ()) (x := (0 : ℝ)) (a := 0) ⟨rfl, rfl⟩ hs
      (m := m) (z := z) hz
  change ((↑n * 0 : ℝ) : WithTop ℝ) + h (A := B) y <
    (stage.fee s (A := ()) (0 : ℝ) m z : WithTop ℝ) at hlt
  have neg : h (A := B) y < 0 := by
    simpa using lt_of_lt_of_le hlt (WithTop.coe_le_coe.mpr bound)
  exact (not_lt_of_ge (hn (A := B) y)) neg

end

end GaussianResetExample

theorem Conjectures.Bsd.ClosureHwGGaussianUpgrade : (Conjectures.Bsd.HwCoreMega.Targets.GGaussianUpgradeTarget) := by
  intro reset clock
  exact False.elim GaussianResetExample.reset_contradiction
