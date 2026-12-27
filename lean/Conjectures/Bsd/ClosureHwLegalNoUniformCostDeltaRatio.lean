import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwLegalNoUniformDenominatorCaps
import Conjectures.Bsd.ClosureHwLayoutCostBoundAggregateCaps

theorem Conjectures.Bsd.ClosureHwLegalNoUniformCostDeltaRatio : ((∀ R : ℝ, ∃ (L : OAI.NumberTheory.RankCircuits.Assembly.Layout Unit Empty) (S : Set Nat.Primes), L.Legal S ∧ R < (∑ j, ((L.slot j).b * (L.slot j).m)^2) ∧ (L.slot ((), false)).ℓ = Real.sqrt 2 / 20 ∧ (∀ δ C : ℝ, 0 < δ → (∀ j : Unit × Bool, δ ≤ (L.slot j).ℓ) → L.cost ≤ C * (L.d.N : ℝ) → R < C / δ))) := by
  intro R
  let K0 : ℝ := max 1 (R + 1)
  have hK0_one : (1 : ℝ) ≤ K0 := le_max_left 1 (R + 1)
  have hK0_pos : 0 < K0 := lt_of_lt_of_le zero_lt_one hK0_one
  have hK0_ge : R + 1 ≤ K0 := le_max_right 1 (R + 1)
  have hK0_sq : R < K0 ^ 2 := by
    have hKsq_ge : K0 ≤ K0 ^ 2 := by
      nlinarith [mul_nonneg hK0_pos.le (sub_nonneg.mpr hK0_one)]
    linarith
  obtain ⟨L, S, hLegal, -, -, -, hbm, -, -, hℓ, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwLegalNoUniformDenominatorCaps 1 K0 (by norm_num)
  have hx_pos : 0 < (L.slot ((), false)).b * (L.slot ((), false)).m :=
    lt_trans hK0_pos hbm
  have hterm_gt :
      K0 ^ 2 < ((L.slot ((), false)).b * (L.slot ((), false)).m) ^ 2 := by
    have hprod :
        0 < (((L.slot ((), false)).b * (L.slot ((), false)).m) - K0) *
          (((L.slot ((), false)).b * (L.slot ((), false)).m) + K0) :=
      mul_pos (sub_pos.mpr hbm) (add_pos hx_pos hK0_pos)
    nlinarith
  have hterm_le :
      ((L.slot ((), false)).b * (L.slot ((), false)).m) ^ 2 ≤
        ∑ j : Unit × Bool, ((L.slot j).b * (L.slot j).m) ^ 2 := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Unit × Bool)),
        0 ≤ ((L.slot j).b * (L.slot j).m) ^ 2 := by
      intro j hj
      exact sq_nonneg _
    simpa using Finset.single_le_sum hnn (Finset.mem_univ ((), false))
  have hRsum : R < ∑ j : Unit × Bool, ((L.slot j).b * (L.slot j).m) ^ 2 :=
    lt_of_lt_of_le (lt_trans hK0_sq hterm_gt) hterm_le
  have hsum_pos : 0 < ∑ j : Unit × Bool, ((L.slot j).b * (L.slot j).m) ^ 2 := by
    have hlt : K0 ^ 2 < ∑ j : Unit × Bool, ((L.slot j).b * (L.slot j).m) ^ 2 :=
      lt_of_lt_of_le hterm_gt hterm_le
    exact lt_trans (sq_pos_of_pos hK0_pos) hlt
  refine ⟨L, S, hLegal, hRsum, hℓ, ?_⟩
  intro δ C hδ hmin hcost
  have hbound :=
    Conjectures.Bsd.ClosureHwLayoutCostBoundAggregateCaps
      (L := L) (δ := δ) (C := C) hδ hmin hcost
  have hle :
      (∑ j : Unit × Bool, ((L.slot j).b * (L.slot j).m) ^ 2) ≤
        C / (Real.log 200 * δ) := hbound.1
  have hlog : (1 : ℝ) < Real.log 200 := by
    have hexp : Real.exp 1 < (200 : ℝ) :=
      lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h := Real.log_lt_log (Real.exp_pos 1) hexp
    simpa using h
  have hlog_pos : 0 < Real.log 200 := lt_trans zero_lt_one hlog
  have hden_pos : 0 < Real.log 200 * δ := mul_pos hlog_pos hδ
  have hquot_pos : 0 < C / (Real.log 200 * δ) := lt_of_lt_of_le hsum_pos hle
  have hC_pos : 0 < C := by
    by_contra hC
    have hquot_nonpos : C / (Real.log 200 * δ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hC) hden_pos.le
    linarith
  have hfrac_le : C / (Real.log 200 * δ) ≤ C / δ := by
    rw [div_le_iff₀ hden_pos]
    have hcalc : C / δ * (Real.log 200 * δ) = C * Real.log 200 := by
      field_simp [ne_of_gt hδ]
    rw [hcalc]
    have hmul : 0 < C * (Real.log 200 - 1) :=
      mul_pos hC_pos (sub_pos.mpr hlog)
    nlinarith
  calc
    R < ∑ j : Unit × Bool, ((L.slot j).b * (L.slot j).m) ^ 2 := hRsum
    _ ≤ C / (Real.log 200 * δ) := hle
    _ ≤ C / δ := hfrac_le
