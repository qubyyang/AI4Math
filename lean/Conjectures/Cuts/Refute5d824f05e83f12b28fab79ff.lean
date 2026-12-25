import Mathlib
import Conjectures.Bsd.ClosureExportHwCoreMega

noncomputable section

open Conjectures.Bsd.HwCoreMega.AR Conjectures.Bsd.HwCoreMega.G

namespace ResetLineExample

private abbrev lineComparison : CATSpace ℝ where
  chord x y t := (1 - (t : ℝ)) * x + (t : ℝ) * y
  chord_zero := by intro x y; simp
  chord_one := by intro x y; simp
  dist_chord_le := by
    intro x y z t
    simp only [Real.dist_eq, sq_abs]
    exact le_of_eq (by ring)

private abbrev lineCone : WBTCone ℝ where
  toMetricSpace := inferInstance
  toZero := inferInstance
  toLattice := inferInstance
  comparison := lineComparison
  complete := inferInstance
  len := fun _ => 0
  shift := fun x _ => x
  rate := 0
  rate_nonneg := le_rfl
  shift_zero := fun _ => rfl
  shift_shift := fun _ _ _ => rfl
  len_zero := rfl
  len_shift := by intro x s; ring
  len_mono := fun _ _ _ => le_rfl
  len_val := fun _ _ => rfl
  shift_mono := fun _ _ _ h => h
  monotone_shift := fun _ _ _ _ => le_rfl
  dist_sq_shift := by
    intro x y s
    change dist x y ^ 2 = dist x y ^ 2 + 2 * s * (0 - 0) + 0 * s ^ 2
    ring
  dist_sq_sort := by
    intro x y z w
    change dist (min x y) (min z w) ^ 2 + dist (max x y) (max z w) ^ 2 ≤
      dist x z ^ 2 + dist y w ^ 2
    simp only [Real.dist_eq, sq_abs]
    rcases le_total x y with hxy | hyx <;> rcases le_total z w with hzw | hwz
    · rw [min_eq_left hxy, max_eq_right hxy, min_eq_left hzw, max_eq_right hzw]
    · rw [min_eq_left hxy, max_eq_right hxy, min_eq_right hwz, max_eq_left hwz]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hwz)]
    · rw [min_eq_right hyx, max_eq_left hyx, min_eq_left hzw, max_eq_right hzw]
      nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr hzw)]
    · rw [min_eq_right hyx, max_eq_left hyx, min_eq_right hwz, max_eq_left hwz]
      exact le_of_eq (add_comm _ _)
  dil := fun t x => max t 0 * x
  dil_nonpos := by
    intro t ht x
    change max t 0 * x = (0 : ℝ)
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
    change dist (max t 0 * x) (max s 0 * x) = |t - s| * dist x (0 : ℝ)
    rw [max_eq_left ht, max_eq_left hs, Real.dist_eq, Real.dist_eq, ← sub_mul,
      abs_mul, sub_zero]
  dil_mono := by
    intro t x y h
    exact mul_le_mul_of_nonneg_left h (le_max_right t 0)

private abbrev frame : Frame where
  Obj := Unit
  unit := ()
  prod _ _ := ()
  copy _ := ()
  Hom _ _ := Unit
  id _ := ()
  comp := fun {_ _ _} _ _ => ()
  tensorHom := fun {_ _ _ _} _ _ => ()
  pow _ _ := ()

private abbrev web : Web frame where
  carrier _ := ℝ
  wbt _ := lineCone
  act := fun {_ _} _ _ => (0 : ℝ)
  ten := fun {_ _} _ _ => (0 : ℝ)
  stack := fun _ {_} _ => (0 : ℝ)
  mix := fun _ {_} _ x => x
  powPt := fun {_} _ _ => (0 : ℝ)

private theorem solar_id (X : Type) [WBTCone X] : AxialSolar (fun x : X => x) where
  size _ := rfl
  dist_le _ _ := le_rfl
  shift _ _ := rfl

private abbrev model : Bare (fun _ : Unit => (1 : ℝ)) where
  ν_nonneg _ := zero_le_one
  F := frame
  X := web
  Y _ := web
  R := fun _ {_} x => x
  solar := by
    intro v A
    exact @solar_id (web.carrier A) (web.wbt A)

private abbrev tests : Tests model where
  must := {()}
  test := fun {_} _ z => ∀ v : Unit, z v = (0 : ℝ)
  aligned := by
    intro A m z hz v hv
    exact (hv (by cases v; exact Finset.mem_singleton_self ())).elim
  centered := by intro A m z hz v; rfl
  anchor := by intro A t v; rfl
  act := by intro A B m z g hz v; rfl
  ten := by intro A B m m' z z' hz hz' v; rfl

private theorem charge_id_zero (X : Type) [WBTCone X] (x : X) :
    charge (fun a : X => a) x 0 = 0 := by
  unfold charge rayPair size
  apply Filter.Tendsto.limUnder_eq
  simp only [sub_self, zero_div]
  exact tendsto_const_nhds

private theorem fee_eq (A : model.F.Obj) (s : Finset Unit) (x m : ℝ) (z : Unit → ℝ)
    (hz : tests.test (A := A) m z) :
    model.fee s (A := A) x m z = ∑ _v ∈ s, -(x * m) := by
  unfold Bare.fee
  apply Finset.sum_congr rfl
  intro v _
  have ez : z v = (0 : ℝ) := hz v
  letI : WBTCone ℝ := lineCone
  change (1 : ℝ) * (charge (fun a : ℝ => a) x (z v) - pair x m) = -(x * m)
  rw [ez, @charge_id_zero ℝ lineCone x]
  change (1 : ℝ) * (0 - (dist x 0 ^ 2 + dist m 0 ^ 2 - dist x m ^ 2) / 2) = -(x * m)
  simp only [Real.dist_eq, sq_abs]
  ring

private def quotes : Quotes model := fun {_} (x : ℝ) a => x = 0 ∧ 0 ≤ a

private theorem feasible : Feasible tests quotes where
  zero := by intro A; exact ⟨rfl, le_rfl⟩
  ticks := by intro A I f; exact ⟨rfl, le_rfl⟩
  ten := by
    intro A B x y a b hx hy
    exact ⟨rfl, add_nonneg hx.2 hy.2⟩
  fee_le := by
    intro A x a hx s hs m z hz
    have hx0 : (x : ℝ) = 0 := hx.1
    rw [fee_eq A s x m z hz, hx0]
    simpa using (show (0 : ℝ) ≤ a from hx.2)

private theorem impossible (api : ResetAPI) : False := by
  obtain ⟨h, hnonneg, hw, _⟩ := @ResetAPI.exists_height api _ _ model tests quotes feasible
  have ht : tests.test (A := ()) (-1 : ℝ) (fun _ => (0 : ℝ)) := fun _ => rfl
  have hlow := hw.lower (A := ()) (1 : ℝ) (s := {()}) (Finset.Subset.refl _)
    (m := (-1 : ℝ)) (z := fun _ => (0 : ℝ)) ht
  rw [fee_eq () {()} 1 (-1) (fun _ => 0) ht] at hlow
  have hpos : ((0 : ℝ) : WithTop ℝ) < h (A := ()) (1 : ℝ) :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num)) hlow
  obtain ⟨n, _, B, y, s, _, m, z, hz, hlt⟩ := hw.witness (A := ()) (1 : ℝ) 0 hpos
  rw [fee_eq _ s (0 : ℝ) m z hz] at hlt
  have hy : h (A := B) y < 0 := by simpa using hlt
  exact (not_lt_of_ge (hnonneg (A := B) y)) hy

end ResetLineExample

theorem Conjectures.Cuts.Refute5d824f05e83f12b28fab79ff : ¬ (Conjectures.Bsd.HwCoreMega.Targets.GResetAndClockTarget) := by
  intro target
  exact ResetLineExample.impossible target.1
