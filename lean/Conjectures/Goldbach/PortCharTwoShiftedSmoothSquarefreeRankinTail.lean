import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.Basic

open Polynomial Finset UniqueFactorizationMonoid

namespace ShiftedSmoothRankin

variable {K : Type*} [Field K]

private noncomputable def monicCoeffs (n : ℕ) :
    {p : Polynomial K // p.Monic ∧ p.natDegree = n} ≃ (Fin n → K) :=
  (monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv

private lemma factor_monic {f P : Polynomial K} : (by
    classical
    exact P ∈ normalizedFactors f → P.Monic) := by
  classical
  intro h
  apply (normalize_eq_self_iff_monic (ne_zero_of_mem_normalizedFactors h)).1
  exact normalize_normalized_factor P h

private lemma factor_prod_dvd {f : Polynomial K} (hf : f ≠ 0)
    (s : Finset (Polynomial K)) : (by
    classical
    exact (∀ P ∈ s, P ∈ normalizedFactors f) → (∏ P ∈ s, P) ∣ f) := by
  classical
  intro hs
  have hle : s.val ≤ normalizedFactors f :=
    (Multiset.le_iff_subset s.nodup).2 fun P hP => hs P hP
  have hprod := Multiset.prod_dvd_prod_of_le hle
  exact (by simpa only [Finset.prod_eq_multiset_prod, Multiset.map_id'] using hprod :
    (∏ P ∈ s, P) ∣ (normalizedFactors f).prod).trans (prod_normalizedFactors hf).dvd

variable [Fintype K]

private noncomputable def monicLevel (n : ℕ) : Finset (Polynomial K) :=
  Finset.univ.map (((monicCoeffs (K := K) n).symm.toEmbedding).trans
    (Function.Embedding.subtype _))

private lemma mem_monicLevel {n : ℕ} {P : Polynomial K} :
    P ∈ monicLevel n ↔ P.Monic ∧ P.natDegree = n := by
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    exact ha ▸ ((monicCoeffs (K := K) n).symm a).property
  · intro h
    exact Finset.mem_map.mpr ⟨monicCoeffs n ⟨P, h⟩, Finset.mem_univ _, by simp⟩

private lemma card_monicLevel (n : ℕ) :
    (monicLevel (K := K) n).card = Fintype.card K ^ n := by
  simp [monicLevel]

end ShiftedSmoothRankin

open ShiftedSmoothRankin

theorem Conjectures.Goldbach.PortCharTwoShiftedSmoothSquarefreeRankinTail : (by
  classical
  exact
    ∀ (K : Type*) [Field K] [Fintype K] [CharP K 2] (d j₀ D₀ : ℕ) (v : Polynomial K),
      v.natDegree < d → ∀ α : ℝ, 0 < α →
        let q : ℝ := (Fintype.card K : ℝ)
        let M := {f : Polynomial K // f.Monic ∧ f.natDegree = d}
        let support := fun f : Polynomial K => (UniqueFactorizationMonoid.normalizedFactors f).toFinset
        let mult := fun f P : Polynomial K => (UniqueFactorizationMonoid.normalizedFactors f).count P
        let squarefreePart := fun f : Polynomial K =>
          ∏ P ∈ (support f).filter (fun P => mult f P = 1), P
        let smallSquarefreePart := fun f : Polynomial K =>
          ∏ P ∈ (support (squarefreePart f)).filter (fun P => P.natDegree ≤ j₀), P
        (Nat.card {f : M // D₀ < (smallSquarefreePart (f.1 + v)).natDegree} : ℝ) /
          q ^ d ≤ q ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * q ^ (α * (j₀ : ℝ)))) := by
  classical
  intro K _ _ _ d j₀ D₀ v hv α hα q M support mult squarefreePart smallSquarefreePart
  let A (n : ℕ) := monicLevel (K := K) n
  let I := Finset.Icc 1 j₀
  let U := I.biUnion A
  let S (f : M) := (support (squarefreePart (f.1 + v))).filter (fun P => P.natDegree ≤ j₀)
  let m (s : Finset (Polynomial K)) := ∑ P ∈ s, P.natDegree
  let T := U.powerset.filter (fun s => D₀ < m s ∧ m s ≤ d)
  let Bad := {f : M // D₀ < (smallSquarefreePart (f.1 + v)).natDegree}
  let w (P : Polynomial K) := q ^ ((α - 1) * (P.natDegree : ℝ))
  change (Nat.card Bad : ℝ) / q ^ d ≤
    q ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * q ^ (α * (j₀ : ℝ)))
  have hq : 1 ≤ q := by
    dsimp only [q]
    exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos (α := K)))
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hshift (f : M) : (f.1 + v).Monic ∧ (f.1 + v).natDegree = d := by
    have hlt : v.natDegree < f.1.natDegree := by simpa only [f.2.2] using hv
    exact ⟨f.2.1.add_of_left (degree_lt_degree hlt),
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans f.2.2⟩
  have hsq (f : M) : (squarefreePart (f.1 + v)).Monic := by
    apply monic_prod_of_monic
    intro P hP
    exact factor_monic (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1)
  have hsub (f : M) : S f ⊆ U := by
    intro P hP
    obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hP
    obtain ⟨hirr, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff (hsq f).ne_zero).1
      (Multiset.mem_toFinset.mp hmem)
    exact Finset.mem_biUnion.mpr ⟨P.natDegree,
      Finset.mem_Icc.mpr ⟨hm.natDegree_pos_of_not_isUnit hirr.not_isUnit, hle⟩,
      mem_monicLevel.mpr ⟨hm, rfl⟩⟩
  have hmon (s : Finset (Polynomial K)) (hs : s ⊆ U) : (∏ P ∈ s, P).Monic := by
    apply monic_prod_of_monic
    intro P hP
    obtain ⟨n, _, hn⟩ := Finset.mem_biUnion.mp (hs hP)
    exact (mem_monicLevel.mp hn).1
  have hdeg (s : Finset (Polynomial K)) (hs : s ⊆ U) :
      (∏ P ∈ s, P).natDegree = m s := by
    apply natDegree_prod_of_monic
    intro P hP
    obtain ⟨n, _, hn⟩ := Finset.mem_biUnion.mp (hs hP)
    exact (mem_monicLevel.mp hn).1
  have hdvd (f : M) : (∏ P ∈ S f, P) ∣ f.1 + v := by
    have hsmall : (∏ P ∈ S f, P) ∣ squarefreePart (f.1 + v) :=
      factor_prod_dvd (hsq f).ne_zero _ fun P hP =>
        Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1
    exact hsmall.trans (factor_prod_dvd (hshift f).1.ne_zero _ fun P hP =>
      Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1)
  -- Encode each polynomial by its selected factors and the monic quotient.
  have hsT (f : Bad) : S f.1 ∈ T := by
    have hle := Polynomial.natDegree_le_of_dvd (hdvd f.1) (hshift f.1).1.ne_zero
    rw [hdeg _ (hsub f.1), (hshift f.1).2] at hle
    have hlt : D₀ < (∏ P ∈ S f.1, P).natDegree := f.2
    rw [hdeg _ (hsub f.1)] at hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub f.1), hlt, hle⟩
  have hquot (f : Bad) :
      ∃ a : {p : Polynomial K // p.Monic ∧ p.natDegree = d - m (S f.1)},
        f.1.1 + v = (∏ P ∈ S f.1, P) * a.1 := by
    obtain ⟨a, ha⟩ := hdvd f.1
    have hm := hmon _ (hsub f.1)
    have ham : a.Monic := hm.of_mul_monic_left (ha ▸ (hshift f.1).1)
    have hd := (hshift f.1).2
    rw [ha, natDegree_mul hm.ne_zero ham.ne_zero, hdeg _ (hsub f.1)] at hd
    exact ⟨⟨a, ham, by omega⟩, ha⟩
  let encode (f : Bad) : Σ s : ↥T, Fin (d - m s.1) → K :=
    ⟨⟨S f.1, hsT f⟩, monicCoeffs _ (hquot f).choose⟩
  have hinj : Function.Injective encode := by
    intro f g h
    have hpoly : f.1.1 + v = g.1.1 + v := by
      rw [(hquot f).choose_spec, (hquot g).choose_spec]
      simpa only [encode, Equiv.symm_apply_apply] using
        congrArg (fun x : Σ s : ↥T, Fin (d - m s.1) → K =>
          (∏ P ∈ x.1.1, P) * ((monicCoeffs _).symm x.2).1) h
    exact Subtype.ext (Subtype.ext (add_right_cancel hpoly))
  have hcount : Nat.card Bad ≤ ∑ s ∈ T, Fintype.card K ^ (d - m s) := by
    have h := Nat.card_le_card_of_injective encode hinj
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_fun,
      Fintype.card_fin] at h
    exact h.trans_eq (Finset.sum_attach T (fun s => Fintype.card K ^ (d - m s)))
  have hweight (s : Finset (Polynomial K)) :
      (∏ P ∈ s, w P) = q ^ ((α - 1) * (m s : ℝ)) := by
    rw [show (m s : ℝ) = ∑ P ∈ s, (P.natDegree : ℝ) by simp [m, Nat.cast_sum],
      Finset.mul_sum, Real.rpow_sum_of_pos hqpos]
  have hscale (s : Finset (Polynomial K)) (hs : s ∈ T) :
      q ^ (d - m s) ≤ (q ^ d * q ^ (-α * (D₀ : ℝ))) * ∏ P ∈ s, w P := by
    obtain ⟨_, hlt, hle⟩ := Finset.mem_filter.mp hs
    rw [hweight, ← Real.rpow_natCast q d, ← Real.rpow_natCast q (d - m s),
      ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, Nat.cast_sub hle]
    apply Real.rpow_le_rpow_of_exponent_le hq
    have hl : (D₀ : ℝ) ≤ (m s : ℝ) := by exact_mod_cast hlt.le
    nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hl)]
  have hsum : (∑ P ∈ U, w P) ≤ (j₀ : ℝ) * q ^ (α * (j₀ : ℝ)) := by
    have hdisj : (I : Set ℕ).PairwiseDisjoint A := by
      intro n _ k _ hnk
      apply Finset.disjoint_left.mpr
      intro P hn hk
      exact hnk ((mem_monicLevel.mp hn).2.symm.trans (mem_monicLevel.mp hk).2)
    rw [Finset.sum_biUnion hdisj]
    calc
      _ ≤ ∑ n ∈ I, q ^ (α * (j₀ : ℝ)) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.sum_congr rfl (fun P hP => show w P = q ^ ((α - 1) * (n : ℝ)) by
          dsimp [w]
          rw [(mem_monicLevel.mp hP).2])]
        rw [Finset.sum_const, nsmul_eq_mul, card_monicLevel, Nat.cast_pow,
          ← Real.rpow_natCast q n, ← Real.rpow_add hqpos]
        apply Real.rpow_le_rpow_of_exponent_le hq
        rw [show (n : ℝ) + (α - 1) * (n : ℝ) = α * (n : ℝ) by ring]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hn).2) hα.le
      _ = _ := by simp [I, Nat.card_Icc, nsmul_eq_mul]
  have hmoment : (∑ s ∈ U.powerset, ∏ P ∈ s, w P) ≤
      Real.exp ((j₀ : ℝ) * q ^ (α * (j₀ : ℝ))) := by
    rw [← Finset.prod_one_add]
    exact (Real.prod_one_add_le_exp_sum U (f := w) fun _ =>
      Real.rpow_nonneg hqpos.le _).trans
        (Real.exp_le_exp.mpr hsum)
  have hfactor : 0 ≤ q ^ d * q ^ (-α * (D₀ : ℝ)) :=
    mul_nonneg (pow_nonneg hqpos.le _) (Real.rpow_nonneg hqpos.le _)
  apply (div_le_iff₀ (pow_pos hqpos d)).2
  calc
    (Nat.card Bad : ℝ) ≤ ∑ s ∈ T, q ^ (d - m s) := by
      dsimp only [q]
      exact_mod_cast hcount
    _ ≤ ∑ s ∈ T, (q ^ d * q ^ (-α * (D₀ : ℝ))) * ∏ P ∈ s, w P :=
      Finset.sum_le_sum hscale
    _ ≤ (q ^ d * q ^ (-α * (D₀ : ℝ))) * (∑ s ∈ U.powerset, ∏ P ∈ s, w P) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hfactor
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro s _ _
      exact Finset.prod_nonneg fun P _ => Real.rpow_nonneg hqpos.le _
    _ ≤ (q ^ d * q ^ (-α * (D₀ : ℝ))) *
        Real.exp ((j₀ : ℝ) * q ^ (α * (j₀ : ℝ))) :=
      mul_le_mul_of_nonneg_left hmoment hfactor
    _ = _ := by ring
