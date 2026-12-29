import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Compact

open scoped BigOperators Topology
open Filter

theorem Conjectures.LanglandsBridges.ValuationSeparation : (by
  classical
  exact
    ∀ (K : Type) [NormedField K] (X : Type) [TopologicalSpace X] [CompactSpace X]
      (ι : Type) [Fintype ι] (S : Type) (x : S → X) (d : S → ℕ)
      (α : ι → K) (F : ι → X → K),
      (∀ i, α i ≠ 0) →
      Function.Injective (fun i => ‖α i‖) →
      (∀ i, Continuous (F i)) →
      (∀ U : Set X, IsOpen U → U.Nonempty →
        ∀ N : ℕ, ∃ s : S, x s ∈ U ∧ N ≤ d s) →
      (∀ s : S, (∑ i : ι, (α i) ^ (d s) * F i (x s)) = 0) →
      ∀ (i : ι) (y : X), F i y = 0) := by
  classical
  intro K _ X _ _ ι _ S x d α F hα hinj hcont hsample hsum
  have hbounded (i : ι) : ∃ M : ℝ, ∀ z : X, ‖F i z‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_range (hcont i).norm).bddAbove
    exact ⟨M, fun z => hM (Set.mem_range_self z)⟩
  choose B hB using hbounded
  have separate (t : Finset ι) :
      (∀ s : S, (∑ j ∈ t, α j ^ d s * F j (x s)) = 0) →
        ∀ i ∈ t, ∀ y : X, F i y = 0 := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      intro hs
      by_cases ht : t.Nonempty
      · obtain ⟨m, hm, hmax⟩ := t.exists_max_image (fun j => ‖α j‖) ht
        let g (s : S) (j : ι) : K := (α j / α m) ^ d s * F j (x s)
        have hg (s : S) : (∑ j ∈ t, g s j) = 0 := by
          calc
            (∑ j ∈ t, g s j) =
                ∑ j ∈ t, (α j ^ d s * F j (x s)) * (α m ^ d s)⁻¹ := by
              apply Finset.sum_congr rfl
              intro j _
              dsimp [g]
              rw [div_pow, div_eq_mul_inv]
              ac_rfl
            _ = 0 := by rw [← Finset.sum_mul, hs s, zero_mul]
        have hterm (j : ι) (hj : j ∈ t.erase m) :
            Tendsto (fun n : ℕ => ‖α j / α m‖ ^ n * B j) atTop (𝓝 0) := by
          obtain ⟨hne, hjt⟩ := Finset.mem_erase.mp hj
          have hlt : ‖α j‖ < ‖α m‖ :=
            lt_of_le_of_ne (hmax j hjt) (fun he => hne (hinj he))
          have hratio : ‖α j / α m‖ < 1 := by
            rw [norm_div]
            exact (div_lt_one (norm_pos_iff.mpr (hα m))).mpr hlt
          simpa only [zero_mul] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hratio).mul
              (tendsto_const_nhds (x := B j))
        have hlimit :
            Tendsto (fun n : ℕ => ∑ j ∈ t.erase m, ‖α j / α m‖ ^ n * B j)
              atTop (𝓝 0) := by
          simpa only [Finset.sum_const_zero] using tendsto_finsetSum (t.erase m) hterm
        have hbound (s : S) :
            ‖F m (x s)‖ ≤ ∑ j ∈ t.erase m, ‖α j / α m‖ ^ d s * B j := by
          have hmterm : g s m = F m (x s) := by simp [g, hα m]
          have hsplit := t.sum_erase_add (g s) hm
          rw [hg s, hmterm] at hsplit
          let A : K := ∑ j ∈ t.erase m, g s j
          have hvalue : F m (x s) = -A := by
            calc
              F m (x s) = (F m (x s) + A) - A := (add_sub_cancel_right _ _).symm
              _ = -A := by
                rw [add_comm (F m (x s)) A, show A + F m (x s) = 0 from hsplit, zero_sub]
          rw [hvalue, norm_neg]
          calc
            ‖A‖ ≤ ∑ j ∈ t.erase m, ‖g s j‖ := norm_sum_le _ _
            _ ≤ ∑ j ∈ t.erase m, ‖α j / α m‖ ^ d s * B j := by
              apply Finset.sum_le_sum
              intro j _
              change ‖(α j / α m) ^ d s * F j (x s)‖ ≤ _
              rw [norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_left (hB j (x s)) (pow_nonneg (norm_nonneg _) _)
        have hvanish (y : X) : F m y = 0 := by
          by_contra hy
          have hypos : 0 < ‖F m y‖ := norm_pos_iff.mpr hy
          let ε : ℝ := ‖F m y‖ / 2
          let U : Set X := {z | ε < ‖F m z‖}
          have hU : IsOpen U := isOpen_lt continuous_const (hcont m).norm
          have hyU : y ∈ U := half_lt_self hypos
          have hε : 0 < ε := half_pos hypos
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hlimit.eventually_lt_const hε)
          obtain ⟨s, hsU, hNs⟩ := hsample U hU ⟨y, hyU⟩ N
          have hsmall : ‖F m (x s)‖ < ε := (hbound s).trans_lt (hN (d s) hNs)
          exact (not_lt_of_ge hsmall.le) hsU
        have herase (s : S) : (∑ j ∈ t.erase m, α j ^ d s * F j (x s)) = 0 := by
          simpa only [hvanish (x s), mul_zero, add_zero] using
            (t.sum_erase_add (fun j => α j ^ d s * F j (x s)) hm).trans (hs s)
        intro i hi y
        by_cases him : i = m
        · subst i
          exact hvanish y
        · exact ih (t.erase m) (Finset.erase_ssubset hm) herase i
            (Finset.mem_erase.mpr ⟨him, hi⟩) y
      · intro i hi
        exact (ht ⟨i, hi⟩).elim
  intro i y
  exact separate Finset.univ hsum i (Finset.mem_univ i) y
