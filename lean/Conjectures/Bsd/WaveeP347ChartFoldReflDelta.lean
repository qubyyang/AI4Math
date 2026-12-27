import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

open Conjectures.Bsd.SeedC03 (QMat)
open Conjectures.Bsd.LowerWaveEV1 (chartFold chartRefl chartDelta)

theorem Conjectures.Bsd.WaveeP347ChartFoldReflDelta : (∀ (g : Conjectures.Bsd.SeedC06.Diagonal.Chart) (i j : ℕ), (g.P i j ≠ 0 → i ∈ g.r ∧ j ∈ g.l ∧ i ∈ g.env) ∧ Conjectures.Bsd.LowerWaveEV1.chartFold g i j = star (g.P j i) + (if i ∈ g.env then (if i = j then 1 else 0) else 0) ∧ Conjectures.Bsd.LowerWaveEV1.chartRefl g i j = star (g.P j i) + (if i ∈ g.env then (if i = j then 1 else 0) else 0) - (if i ∈ g.l then (if i = j then 1 else 0) else 0) ∧ (Conjectures.Bsd.LowerWaveEV1.chartFold g).adj = g.P + Conjectures.Bsd.SeedC03.QMat.diagId g.env ∧ (Conjectures.Bsd.LowerWaveEV1.chartRefl g).adj = g.P + Conjectures.Bsd.SeedC03.QMat.diagId g.env - Conjectures.Bsd.SeedC03.QMat.diagId g.l ∧ Conjectures.Bsd.SeedC03.QMat.Rows (Conjectures.Bsd.LowerWaveEV1.chartFold g) (g.l ∪ g.env) ∧ Conjectures.Bsd.SeedC03.QMat.Cols (Conjectures.Bsd.LowerWaveEV1.chartFold g) (g.r ∪ g.env) ∧ Conjectures.Bsd.SeedC03.QMat.Rows (Conjectures.Bsd.LowerWaveEV1.chartRefl g) (g.l ∪ g.env) ∧ Conjectures.Bsd.SeedC03.QMat.Cols (Conjectures.Bsd.LowerWaveEV1.chartRefl g) (g.l ∪ g.r ∪ g.env) ∧ (i ∈ g.l → Conjectures.Bsd.LowerWaveEV1.chartRefl g i i = -1) ∧ (i ∈ g.env → Conjectures.Bsd.LowerWaveEV1.chartFold g i i = star (g.P i i) + 1) ∧ (i ∈ g.env → Conjectures.Bsd.LowerWaveEV1.chartRefl g i i = star (g.P i i) + 1) ∧ Conjectures.Bsd.LowerWaveEV1.chartDelta g i = Conjectures.Bsd.SeedC03.QMat.unitRow i * Conjectures.Bsd.LowerWaveEV1.chartRefl g ∧ (Conjectures.Bsd.LowerWaveEV1.chartDelta g i) () j = Conjectures.Bsd.LowerWaveEV1.chartRefl g i j ∧ (i ∈ g.l → (Conjectures.Bsd.LowerWaveEV1.chartDelta g i) () i = -1)) := by
  intro g i j
  have foldEntry (a b : ℕ) :
      chartFold g a b = star (g.P b a) +
        (if a ∈ g.env then (if a = b then 1 else 0) else 0) := by
    simp only [chartFold, QMat.add_apply, QMat.adj_apply, QMat.diagId_apply]
    by_cases h : a ∈ g.env <;> simp [h]
  have reflEntry (a b : ℕ) :
      chartRefl g a b = star (g.P b a) +
        (if a ∈ g.env then (if a = b then 1 else 0) else 0) -
        (if a ∈ g.l then (if a = b then 1 else 0) else 0) := by
    simp only [chartRefl, QMat.sub_apply, foldEntry, QMat.diagId_apply]
    by_cases h : a ∈ g.l <;> simp [h]
  have diagAdj (s : Finset ℕ) : (QMat.diagId s).adj = QMat.diagId s := by
    apply QMat.ext
    intro a b
    by_cases hab : a = b
    · subst b
      by_cases ha : a ∈ s <;> simp [QMat.adj_apply, QMat.diagId_apply, ha]
    · simp [QMat.adj_apply, QMat.diagId_apply, hab, Ne.symm hab]
  have foldAdj : (chartFold g).adj = g.P + QMat.diagId g.env := by
    rw [chartFold, QMat.adj_add, QMat.adj_adj, diagAdj]
  have reflAdj :
      (chartRefl g).adj = g.P + QMat.diagId g.env - QMat.diagId g.l := by
    rw [chartRefl, QMat.adj_sub, foldAdj, diagAdj]
  have foldRows : QMat.Rows (chartFold g) (g.l ∪ g.env) := by
    intro a b hn
    by_contra ha
    have hl : a ∉ g.l := fun h => ha (Finset.mem_union.mpr (Or.inl h))
    have he : a ∉ g.env := fun h => ha (Finset.mem_union.mpr (Or.inr h))
    have hp : g.P b a = 0 := not_ne_iff.mp (fun h => hl (g.cols h))
    exact hn (by simp [foldEntry, hp, he])
  have foldCols : QMat.Cols (chartFold g) (g.r ∪ g.env) := by
    intro a b hn
    by_contra hb
    have hr : b ∉ g.r := fun h => hb (Finset.mem_union.mpr (Or.inl h))
    have he : b ∉ g.env := fun h => hb (Finset.mem_union.mpr (Or.inr h))
    have hp : g.P b a = 0 := not_ne_iff.mp (fun h => hr (g.rows h))
    apply hn
    by_cases hab : a = b
    · subst a
      simp [foldEntry, hp, he]
    · simp [foldEntry, hp, hab]
  have reflRows : QMat.Rows (chartRefl g) (g.l ∪ g.env) := by
    intro a b hn
    by_contra ha
    have hl : a ∉ g.l := fun h => ha (Finset.mem_union.mpr (Or.inl h))
    have hf : chartFold g a b = 0 := not_ne_iff.mp (fun h => ha (foldRows h))
    exact hn (by simp [chartRefl, QMat.sub_apply, QMat.diagId_apply, hl, hf])
  have reflCols : QMat.Cols (chartRefl g) (g.l ∪ g.r ∪ g.env) := by
    intro a b hn
    by_contra hb
    have hl : b ∉ g.l := fun h =>
      hb (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h))))
    have hr : b ∉ g.r := fun h =>
      hb (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h))))
    have he : b ∉ g.env := fun h => hb (Finset.mem_union.mpr (Or.inr h))
    have hf : chartFold g a b = 0 := not_ne_iff.mp (fun h =>
      (Finset.mem_union.mp (foldCols h)).elim hr he)
    apply hn
    by_cases hab : a = b
    · subst a
      simp [chartRefl, QMat.sub_apply, QMat.diagId_apply, hf, hl]
    · simp [chartRefl, QMat.sub_apply, QMat.diagId_apply, hf, hab]
  have reflLeft (a : ℕ) (ha : a ∈ g.l) : chartRefl g a a = -1 := by
    have he : a ∉ g.env := Finset.disjoint_left.mp g.disj ha
    have hp : g.P a a = 0 := not_ne_iff.mp (fun h => he (g.sub (g.rows h)))
    simp [reflEntry, hp, ha, he]
  have deltaEntry (a b : ℕ) : chartDelta g a () b = chartRefl g a b := by
    rw [chartDelta, QMat.mul_apply, finsum_eq_single _ a]
    · simp [QMat.unitRow, QMat.single_apply]
    · intro k hk
      simp [QMat.unitRow, QMat.single_apply, hk]
  refine ⟨fun h => ⟨g.rows h, g.cols h, g.sub (g.rows h)⟩,
    foldEntry i j, reflEntry i j, foldAdj, reflAdj, foldRows, foldCols,
    reflRows, reflCols, reflLeft i, ?_, ?_, rfl, deltaEntry i j, ?_⟩
  · intro hi
    simp [foldEntry, hi]
  · intro hi
    have hl : i ∉ g.l := fun h => Finset.disjoint_left.mp g.disj h hi
    simp [reflEntry, hi, hl]
  · intro hi
    exact (deltaEntry i i).trans (reflLeft i hi)
