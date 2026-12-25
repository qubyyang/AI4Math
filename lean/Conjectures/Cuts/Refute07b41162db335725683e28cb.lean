import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaA

open Conjectures.Bsd.ErUpperMegaA.HeckeWeil.Win
open Conjectures.Bsd.ErUpperMegaA.HeckeWeil.Win.Phys

theorem Conjectures.Cuts.Refute07b41162db335725683e28cb : ¬ (Conjectures.Bsd.ErUpperMegaA.Targets.HeckeWeilFoldedCellCover) := by
  intro cover
  obtain ⟨F, hn, hb, hm, _⟩ := cover (1 / 4) (by norm_num)
  have hzero : (0 : ℝ) ∈ cell := by simp [cell]
  have start_le (i j : Fin F.n) : (F.chart j).a ≤ (F.chart i).a := by
    by_contra! h
    let b := (F.chart i).b
    let t := (F.chart j).a - (F.chart i).a
    have bp : 0 < b := hb i
    have tp : 0 < t := sub_pos.mpr h
    have sp : 0 < b + t := add_pos bp tp
    have yp : 0 < t / (b + t) := div_pos tp sp
    have hy : t / (b + t) ∈ cell :=
      ⟨yp.le, (div_le_iff₀ sp).mpr (by linarith)⟩
    have heq : (F.chart i).lift (b + t) (t / (b + t)) =
        (F.chart j).lift b 0 + (F.chart i).lift t 0 := by
      funext k
      fin_cases k
      · change (b + t) * ((F.chart i).a + b * (t / (b + t))) =
          b * ((F.chart j).a + (F.chart j).b * 0) + t * ((F.chart i).a + b * 0)
        have ha : (F.chart j).a = (F.chart i).a + t := by unfold t; ring
        rw [ha]
        field_simp
        <;> ring
      · rfl
    have hs := F.regularY.1 ((F.chart j).lift b 0) ((F.chart i).lift t 0)
    rw [← heq, F.lifts i sp.le hy, F.lifts j bp.le hzero, F.lifts i tp.le hzero,
      mul_zero, mul_zero, add_zero] at hs
    exact (mul_pos sp yp).not_ge hs
  haveI : Subsingleton (Fin F.n) := by
    constructor
    intro i j
    by_contra hij
    have ha := le_antisymm (start_le i j) (start_le j i)
    let s := (F.chart i).b + (F.chart j).b
    have hs : 0 < s := add_pos (hb i) (hb j)
    have hi : (F.chart j).b / s ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (hb j) hs, (div_lt_iff₀ hs).mpr (by unfold s; linarith [hb i])⟩
    have hj : (F.chart i).b / s ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (hb i) hs, (div_lt_iff₀ hs).mpr (by unfold s; linarith [hb j])⟩
    apply Set.disjoint_left.mp (F.disjoint hij)
      (show (F.chart i).coord ((F.chart j).b / s) ∈ (F.chart i).interval from
        ⟨_, hi, rfl⟩)
    refine ⟨_, hj, ?_⟩
    unfold Cell.coord
    rw [ha]
    ring
  let i : Fin F.n := ⟨0, hn⟩
  rw [Fintype.sum_subsingleton _ i] at hm
  let c := F.chart i
  have endpoint : ∃ y ∈ cell, c.b ≤ 1 + 2 * (c.coord y) ^ 2 := by
    by_cases h : c.b ≤ 1 + 2 * c.a ^ 2
    · exact ⟨0, hzero, by simpa [Cell.coord] using h⟩
    · refine ⟨1, by simp [cell], ?_⟩
      simp only [Cell.coord, mul_one]
      nlinarith [sq_nonneg (2 * c.a + c.b), sq_nonneg (c.b - 1)]
  obtain ⟨y, hy, he⟩ := endpoint
  have hden : 3 * c.b ≤ Real.pi * (1 + (c.coord y) ^ 2) ^ 2 := by
    calc
      _ ≤ 3 * (1 + (c.coord y) ^ 2) ^ 2 := by
        nlinarith [sq_nonneg ((c.coord y) ^ 2)]
      _ ≤ _ := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg _)
  have hmass : F.mass i ≤ 2 / 3 := by
    apply (F.mass_le i y hy).trans
    change |c.b| * (2 / (Real.pi * (1 + (c.coord y) ^ 2) ^ 2)) ≤ 2 / 3
    rw [abs_of_pos (show 0 < c.b from hb i), ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  linarith
