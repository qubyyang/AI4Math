import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB47SquarefreeErdosKacIntersectionFloor : (letI := Classical.propDecidable;
∀ (N : ℕ) (L C_TK lam eps : ℝ),
  1 ≤ N → 0 < L → 0 < C_TK → 0 < lam → 0 ≤ eps →
  let sqf : Finset ℕ := (Finset.Icc 1 N).filter (fun n => Squarefree n);
  let tail : Finset ℕ := (Finset.Icc 1 N).filter (fun n => lam * Real.sqrt L ≤ |(n.primeFactors.card : ℝ) - L|);
  let good : Finset ℕ := (Finset.Icc 1 N).filter (fun n => Squarefree n ∧ |(n.primeFactors.card : ℝ) - L| < lam * Real.sqrt L);
  ((6 / Real.pi ^ 2 - eps) * (N : ℝ) ≤ (sqf.card : ℝ)) →
  ((tail.card : ℝ) ≤ (C_TK / lam ^ 2) * (N : ℝ)) →
  ((6 / Real.pi ^ 2 - eps - C_TK / lam ^ 2) * (N : ℝ) ≤ (good.card : ℝ)) ∧
  ((eps < (1 : ℝ) / 10 ∧ 2 * C_TK < lam ^ 2) → 0 < (6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ) ∧ (6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ) < (good.card : ℝ))) := by
  intro N L C_TK lam eps hN _hL _hCTK hlam _heps
  dsimp only
  intro hsqf htail
  set sqf : Finset ℕ :=
    @Finset.filter ℕ (fun n => Squarefree n)
      (fun n => Classical.propDecidable (Squarefree n)) (Finset.Icc 1 N)
  set tail : Finset ℕ :=
    @Finset.filter ℕ (fun n => lam * Real.sqrt L ≤ |(n.primeFactors.card : ℝ) - L|)
      (fun n => Classical.propDecidable (lam * Real.sqrt L ≤ |(n.primeFactors.card : ℝ) - L|))
      (Finset.Icc 1 N)
  set good : Finset ℕ :=
    @Finset.filter ℕ (fun n => Squarefree n ∧ |(n.primeFactors.card : ℝ) - L| < lam * Real.sqrt L)
      (fun n => Classical.propDecidable
        (Squarefree n ∧ |(n.primeFactors.card : ℝ) - L| < lam * Real.sqrt L))
      (Finset.Icc 1 N)
  have hsub : sqf ⊆ good ∪ tail := by
    intro n hn
    simp only [sqf, Finset.mem_filter] at hn
    simp only [Finset.mem_union, good, tail, Finset.mem_filter]
    rcases lt_or_ge |(n.primeFactors.card : ℝ) - L| (lam * Real.sqrt L) with hlt | hge
    · exact Or.inl ⟨hn.1, hn.2, hlt⟩
    · exact Or.inr ⟨hn.1, hge⟩
  have hcard_nat : sqf.card ≤ good.card + tail.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le good tail)
  have hcard_real : (sqf.card : ℝ) ≤ (good.card : ℝ) + (tail.card : ℝ) := by
    exact_mod_cast hcard_nat
  have hpart1 : (6 / Real.pi ^ 2 - eps - C_TK / lam ^ 2) * (N : ℝ) ≤ (good.card : ℝ) := by
    have hlin : (6 / Real.pi ^ 2 - eps - C_TK / lam ^ 2) * (N : ℝ) =
        (6 / Real.pi ^ 2 - eps) * (N : ℝ) - (C_TK / lam ^ 2) * (N : ℝ) := by ring
    linarith
  refine ⟨hpart1, ?_⟩
  rintro ⟨heps10, hlam2⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2_lt : Real.pi ^ 2 < 10 := by nlinarith
  have hmargin : (0 : ℝ) < 6 / Real.pi ^ 2 - (3 : ℝ) / 5 := by
    have hdiv : (3 : ℝ) / 5 < 6 / Real.pi ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hctk_lt : C_TK / lam ^ 2 < (1 : ℝ) / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hstrict : (6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ) <
      (6 / Real.pi ^ 2 - eps - C_TK / lam ^ 2) * (N : ℝ) := by
    refine mul_lt_mul_of_pos_right ?_ hNpos
    linarith
  exact ⟨mul_pos hmargin hNpos, lt_of_lt_of_le hstrict hpart1⟩
