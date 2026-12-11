import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.ExploreTatuzawaEffectiveSiegelDichotomyException : (letI := Classical.propDecidable;
∀ (Q_set : Finset ℕ) (q_star : ℕ) (L : ℕ → ℝ) (c_eps ε : ℝ), (∀ q ∈ Q_set, q ≠ q_star → c_eps * (q : ℝ) ^ (-ε) ≤ L q) → let Q_reg := Q_set.erase q_star; let Q_exc := Q_set.filter (fun q => q = q_star); Q_exc.card ≤ 1 ∧ Q_set.card = Q_reg.card + Q_exc.card ∧ c_eps * Finset.sum Q_reg (fun q => (q : ℝ) ^ (-ε)) ≤ Finset.sum Q_reg L) := by
  intro Q_set q_star L c_eps ε hL Q_reg Q_exc
  have hpart12 : Q_exc.card ≤ 1 ∧ Q_set.card = Q_reg.card + Q_exc.card := by
    by_cases hmem : q_star ∈ Q_set
    · have hExc : Q_exc = {q_star} := by
        ext q
        rw [@Finset.mem_filter ℕ (fun q => q = q_star) (fun _ => Classical.propDecidable _)
          Q_set q, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
      have hReg : Q_reg.card + 1 = Q_set.card := by
        convert Finset.card_erase_add_one hmem
      rw [hExc, Finset.card_singleton]
      exact ⟨le_rfl, hReg.symm⟩
    · have hExc : Q_exc = ∅ := by
        ext q
        rw [@Finset.mem_filter ℕ (fun q => q = q_star) (fun _ => Classical.propDecidable _)
          Q_set q]
        simp only [Finset.notMem_empty, iff_false, not_and]
        intro hq heq
        exact hmem (heq ▸ hq)
      have hReg : Q_reg = Q_set := by
        convert Finset.erase_eq_of_notMem hmem
      rw [hExc, hReg, Finset.card_empty, Nat.add_zero]
      exact ⟨Nat.zero_le 1, rfl⟩
  refine ⟨hpart12.1, hpart12.2, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq' := (@Finset.mem_erase ℕ (fun _ _ => Classical.propDecidable _) q q_star Q_set).mp hq
  exact hL q hq'.2 hq'.1
