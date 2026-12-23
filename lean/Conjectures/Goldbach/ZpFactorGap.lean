import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ZpFactorGap : (by
  classical
  exact ∀ m : ℕ, 2 ≤ m →
    let x := Real.log (m.minFac : ℝ) / Real.log (m:ℝ)
    (m.Prime → x = 1) ∧ (¬ m.Prime → 0 < x ∧ x ≤ 1/2 ∧ (x = 1/2 ↔ m = m.minFac^2))) := by
  intro m hm
  have hlogm_pos : 0 < Real.log (m : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < m)
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 := ne_of_gt hlogm_pos
  refine ⟨?_, ?_⟩
  · intro hp
    simp [hp.minFac_eq, hlogm_ne]
  · intro hnp
    have hm_ne_one : m ≠ 1 := by omega
    have hpf : m.minFac.Prime := Nat.minFac_prime hm_ne_one
    have hp_ge2 : 2 ≤ m.minFac := hpf.two_le
    have hlogp_pos : 0 < Real.log (m.minFac : ℝ) := by
      apply Real.log_pos
      exact_mod_cast (by omega : 1 < m.minFac)
    have hsq_le : m.minFac ^ 2 ≤ m := by
      have h := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
      exact h
    have hsq_pos : (0 : ℝ) < (m.minFac : ℝ) ^ 2 := by
      have : (0 : ℝ) < (m.minFac : ℝ) := by exact_mod_cast (by omega : 0 < m.minFac)
      positivity
    have hlog_sq_le : 2 * Real.log (m.minFac : ℝ) ≤ Real.log (m : ℝ) := by
      have h := Real.log_le_log hsq_pos (by exact_mod_cast hsq_le : (m.minFac : ℝ) ^ 2 ≤ (m : ℝ))
      rw [Real.log_pow] at h
      simpa using h
    refine ⟨div_pos hlogp_pos hlogm_pos, ?_, ?_⟩
    · rw [div_le_iff₀ hlogm_pos]
      linarith
    · constructor
      · intro heq
        rw [div_eq_iff hlogm_ne] at heq
        have hlog_eq : Real.log ((m.minFac : ℝ) ^ 2) = Real.log (m : ℝ) := by
          rw [Real.log_pow]
          push_cast
          linarith
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hreal_eq : (m.minFac : ℝ) ^ 2 = (m : ℝ) :=
          Real.log_injOn_pos (Set.mem_Ioi.mpr hsq_pos) (Set.mem_Ioi.mpr hm_pos) hlog_eq
        exact_mod_cast hreal_eq.symm
      · intro heq
        rw [div_eq_iff hlogm_ne]
        have hlog_eq : Real.log (m : ℝ) = Real.log ((m.minFac : ℝ) ^ 2) := by
          congr 1
          exact_mod_cast heq
        rw [Real.log_pow] at hlog_eq
        push_cast at hlog_eq
        linarith
