import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeVariance : (((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → 2 * ((u.d : ℤ) * (∑ i, (e i) ^ 2) - (∑ i, e i) ^ 2) = ∑ i, ∑ j, (e i - e j) ^ 2 ∧ 0 ≤ (u.d : ℤ) * (∑ i, (e i) ^ 2) - (∑ i, e i) ^ 2 ∧ (∑ i, e i) ^ 2 ≤ (u.d : ℤ) * (∑ i, |e i|) ∧ (∑ i, e i) ^ 2 ≤ (u.d : ℤ) ^ 2) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ((∑ i, e i) ^ 2 = (u.d : ℤ) * (∑ i, (e i) ^ 2) ↔ ∀ i j, e i = e j) ∧ ((∀ i j, e i = e j) → ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ (∀ i, e i = c) ∧ (∑ i, e i) = (u.d : ℤ) * c ∧ |∑ i, e i| = (u.d : ℤ)) ∧ ((∑ i, e i) ^ 2 = (u.d : ℤ) * (∑ i, |e i|) ↔ ∀ i j, e i = e j)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∑ i, ∑ j, |e i - e j|) ≤ ∑ i, ∑ j, (e i - e j) ^ 2 ∧ (∑ i, ∑ j, (e i - e j) ^ 2) ≤ 2 * (∑ i, ∑ j, |e i - e j|) ∧ (∑ i, ∑ j, (e i - e j) ^ 2) ≤ 2 * (u.d : ℤ) * (∑ i, |e i|) ∧ Even (∑ i, ∑ j, (e i - e j) ^ 2)))) := by
  have hvar_eq :
      ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (e : Fin u.d → ℤ),
        2 * ((u.d : ℤ) * (∑ i, (e i) ^ 2) - (∑ i, e i) ^ 2) =
          ∑ i, ∑ j, (e i - e j) ^ 2 := by
    intro u e
    have hexp :
        ∑ i : Fin u.d, ∑ j : Fin u.d, (e i - e j) ^ 2 =
          (∑ i : Fin u.d, ∑ j : Fin u.d, (e i) ^ 2) -
            2 * (∑ i : Fin u.d, ∑ j : Fin u.d, e i * e j) +
            (∑ i : Fin u.d, ∑ j : Fin u.d, (e j) ^ 2) := by
      calc
        ∑ i : Fin u.d, ∑ j : Fin u.d, (e i - e j) ^ 2
            = ∑ i : Fin u.d, ∑ j : Fin u.d, ((e i) ^ 2 - 2 * (e i * e j) + (e j) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = ∑ i : Fin u.d,
              ((∑ j : Fin u.d, (e i) ^ 2) - (∑ j : Fin u.d, 2 * (e i * e j)) +
                (∑ j : Fin u.d, (e j) ^ 2)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ i : Fin u.d, ∑ j : Fin u.d, (e i) ^ 2) -
              (∑ i : Fin u.d, ∑ j : Fin u.d, 2 * (e i * e j)) +
              (∑ i : Fin u.d, ∑ j : Fin u.d, (e j) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ i : Fin u.d, ∑ j : Fin u.d, (e i) ^ 2) -
              2 * (∑ i : Fin u.d, ∑ j : Fin u.d, e i * e j) +
              (∑ i : Fin u.d, ∑ j : Fin u.d, (e j) ^ 2) := by
              have hmul :
                  (∑ i : Fin u.d, ∑ j : Fin u.d, 2 * (e i * e j)) =
                    2 * (∑ i : Fin u.d, ∑ j : Fin u.d, e i * e j) := by
                simp_rw [← Finset.mul_sum]
              rw [hmul]
    have h1 :
        (∑ i : Fin u.d, ∑ j : Fin u.d, (e i) ^ 2) =
          (u.d : ℤ) * ∑ i : Fin u.d, (e i) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have h2 :
        (∑ i : Fin u.d, ∑ j : Fin u.d, (e j) ^ 2) =
          (u.d : ℤ) * ∑ j : Fin u.d, (e j) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 :
        (∑ i : Fin u.d, ∑ j : Fin u.d, e i * e j) = (∑ i : Fin u.d, e i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hexp, h1, h2, h3]
    ring
  have hsq_eq_abs :
      ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ},
        Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e →
          (∑ i, (e i) ^ 2) = (∑ i, |e i|) := by
    intro u e he
    have hval := (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hval i with hi | hi | hi <;> rw [hi] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro u e he
    have hvar := hvar_eq e
    have hsqabs := hsq_eq_abs he
    have habs_le : (∑ i, |e i|) ≤ (u.d : ℤ) := (Conjectures.Bsd.ShaAvArenaEdgeSum.1 he).2.1
    have hnonneg_sum : 0 ≤ ∑ i : Fin u.d, ∑ j : Fin u.d, (e i - e j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (e i - e j)
    have hvar_nn : 0 ≤ (u.d : ℤ) * (∑ i, (e i) ^ 2) - (∑ i, e i) ^ 2 := by omega
    have hsq_le_abs : (∑ i, e i) ^ 2 ≤ (u.d : ℤ) * (∑ i, |e i|) := by
      rw [← hsqabs]
      omega
    have hsq_le_d : (∑ i, e i) ^ 2 ≤ (u.d : ℤ) ^ 2 := by
      calc
        (∑ i, e i) ^ 2 ≤ (u.d : ℤ) * (∑ i, |e i|) := hsq_le_abs
        _ ≤ (u.d : ℤ) * (u.d : ℤ) :=
          mul_le_mul_of_nonneg_left habs_le (Int.natCast_nonneg u.d)
        _ = (u.d : ℤ) ^ 2 := by ring
    exact ⟨hvar, hvar_nn, hsq_le_abs, hsq_le_d⟩
  · intro u e he
    have hvar := hvar_eq e
    have hsqabs := hsq_eq_abs he
    have heq_iff :
        (∑ i, e i) ^ 2 = (u.d : ℤ) * (∑ i, (e i) ^ 2) ↔ ∀ i j, e i = e j := by
      constructor
      · intro h i j
        have hzero : ∑ i' : Fin u.d, ∑ j' : Fin u.d, (e i' - e j') ^ 2 = 0 := by omega
        have hrow : ∑ j' : Fin u.d, (e i - e j') ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
            Finset.sum_nonneg fun j' _ => sq_nonneg (e i' - e j')).mp hzero i (Finset.mem_univ i)
        have hterm : (e i - e j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
            sq_nonneg (e i - e j')).mp hrow j (Finset.mem_univ j)
        have hsub : e i - e j = 0 := sq_eq_zero_iff.mp hterm
        omega
      · intro hconst
        have hzero : ∑ i : Fin u.d, ∑ j : Fin u.d, (e i - e j) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          simp [hconst i j]
        omega
    have hconst_spec :
        (∀ i j, e i = e j) →
          ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ (∀ i, e i = c) ∧
            (∑ i, e i) = (u.d : ℤ) * c ∧ |∑ i, e i| = (u.d : ℤ) := by
      intro hconst
      rcases (Conjectures.Bsd.ShaAvArenaEdgeSum.1 he).2.2.1 with ⟨i0, hi0⟩
      have hsum : (∑ i : Fin u.d, e i) = (u.d : ℤ) * e i0 := by
        calc
          (∑ i : Fin u.d, e i) = ∑ _i : Fin u.d, e i0 :=
            Finset.sum_congr rfl fun i _ => hconst i i0
          _ = (u.d : ℤ) * e i0 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine ⟨e i0, hi0, fun i => hconst i i0, hsum, ?_⟩
      rw [hsum]
      rcases hi0 with hc | hc
      · rw [hc, mul_one, abs_of_nonneg (Int.natCast_nonneg u.d)]
      · rw [hc, mul_neg_one, abs_neg, abs_of_nonneg (Int.natCast_nonneg u.d)]
    have habs_iff :
        (∑ i, e i) ^ 2 = (u.d : ℤ) * (∑ i, |e i|) ↔ ∀ i j, e i = e j := by
      rw [← hsqabs]
      exact heq_iff
    exact ⟨heq_iff, hconst_spec, habs_iff⟩
  · intro u e he
    have hval := (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
    have hvar := hvar_eq e
    have hsqabs := hsq_eq_abs he
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rcases hval i with hi | hi | hi <;> rcases hval j with hj | hj | hj <;> rw [hi, hj] <;> norm_num
    · have hrhs :
          2 * (∑ i : Fin u.d, ∑ j : Fin u.d, |e i - e j|) =
            ∑ i : Fin u.d, ∑ j : Fin u.d, 2 * |e i - e j| := by
        simp_rw [Finset.mul_sum]
      rw [hrhs]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rcases hval i with hi | hi | hi <;> rcases hval j with hj | hj | hj <;> rw [hi, hj] <;> norm_num
    · have hsq_nn : 0 ≤ (∑ i : Fin u.d, e i) ^ 2 := sq_nonneg _
      rw [← hvar, hsqabs]
      linarith
    · refine ⟨(u.d : ℤ) * (∑ i, (e i) ^ 2) - (∑ i, e i) ^ 2, ?_⟩
      rw [← hvar]
      ring
