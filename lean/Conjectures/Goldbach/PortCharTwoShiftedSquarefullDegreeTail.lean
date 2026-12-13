import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PortCharTwoSquarefullTail

open Polynomial

private abbrev MonicDeg (K : Type*) [Field K] (n : ℕ) :=
  {p : Polynomial K // p.Monic ∧ p.natDegree = n}

private noncomputable def monicDegEquivFun (K : Type*) [Field K] (n : ℕ) :
    MonicDeg K n ≃ (Fin n → K) where
  toFun p i := p.1.coeff i.1
  invFun c :=
    ⟨X ^ n + ∑ i : Fin n, C (c i) * X ^ i.1, by
      have hsum_coeff : ∀ k : ℕ, n ≤ k → (∑ i : Fin n, C (c i) * X ^ i.1).coeff k = 0 := by
        intro k hk
        change (Polynomial.lcoeff K k) (∑ i : Fin n, C (c i) * X ^ i.1) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
        have hne : k ≠ i.1 := by omega
        simp [hne]
      have hcoeff_n : (X ^ n + ∑ i : Fin n, C (c i) * X ^ i.1).coeff n = 1 := by
        rw [coeff_add, coeff_X_pow, hsum_coeff n le_rfl]
        simp
      have hdeg_le : (X ^ n + ∑ i : Fin n, C (c i) * X ^ i.1).natDegree ≤ n := by
        refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        rw [coeff_add, coeff_X_pow, hsum_coeff k (by omega)]
        have hne : k ≠ n := by omega
        simp [hne]
      have hdeg_ge : n ≤ (X ^ n + ∑ i : Fin n, C (c i) * X ^ i.1).natDegree :=
        le_natDegree_of_ne_zero (by rw [hcoeff_n]; exact one_ne_zero)
      have hdeg : (X ^ n + ∑ i : Fin n, C (c i) * X ^ i.1).natDegree = n :=
        le_antisymm hdeg_le hdeg_ge
      refine ⟨?_, hdeg⟩
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_n]⟩
  left_inv p := by
    apply Subtype.ext
    ext k
    rw [coeff_add, coeff_X_pow]
    have hsc : (∑ i : Fin n, C (p.1.coeff i.1) * X ^ i.1).coeff k =
        ∑ i : Fin n, (C (p.1.coeff i.1) * X ^ i.1).coeff k := by
      change (Polynomial.lcoeff K k) (∑ i : Fin n, C (p.1.coeff i.1) * X ^ i.1) = _
      rw [map_sum]
      rfl
    rw [hsc]
    by_cases hk : k < n
    · have hne : k ≠ n := by omega
      simp only [hne, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro i _ hi
        have hne' : k ≠ i.1 := fun h => hi (Fin.ext h.symm)
        simp [coeff_C_mul, coeff_X_pow, hne']
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hsum0 : ∑ i : Fin n, (C (p.1.coeff i.1) * X ^ i.1).coeff k = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne' : k ≠ i.1 := by omega
        simp [coeff_C_mul, coeff_X_pow, hne']
      rw [hsum0, add_zero]
      by_cases hkn : k = n
      · subst hkn
        simp only [↓reduceIte]
        have hlc := p.2.1.leadingCoeff
        rw [Polynomial.leadingCoeff, p.2.2] at hlc
        exact hlc.symm
      · simp only [hkn, ↓reduceIte]
        exact (coeff_eq_zero_of_natDegree_lt (by rw [p.2.2]; omega)).symm
  right_inv c := by
    funext i
    dsimp only
    rw [coeff_add, coeff_X_pow]
    have hsc : (∑ j : Fin n, C (c j) * X ^ j.1).coeff i.1 =
        ∑ j : Fin n, (C (c j) * X ^ j.1).coeff i.1 := by
      change (Polynomial.lcoeff K i.1) (∑ j : Fin n, C (c j) * X ^ j.1) = _
      rw [map_sum]
      rfl
    rw [hsc]
    have hne : i.1 ≠ n := by omega
    simp only [hne, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single i]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro j _ hj
      have hne' : i.1 ≠ j.1 := fun h => hj (Fin.ext h.symm)
      simp [coeff_C_mul, coeff_X_pow, hne']
    · intro h
      exact absurd (Finset.mem_univ _) h

private noncomputable instance instFintypeMonicDeg (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    Fintype (MonicDeg K n) :=
  Fintype.ofEquiv (Fin n → K) (monicDegEquivFun K n).symm

private lemma card_monicDeg (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    Fintype.card (MonicDeg K n) = (Fintype.card K) ^ n := by
  rw [Fintype.card_congr (monicDegEquivFun K n), Fintype.card_fun, Fintype.card_fin]

private lemma multiset_prod_eq_finset_prod_count {α : Type*} [CommMonoid α] [DecidableEq α]
    (m : Multiset α) : m.prod = ∏ x ∈ m.toFinset, x ^ m.count x := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase _ _ ha,
        ← Finset.mul_prod_erase _ _ ha, ← mul_assoc]
      congr 1
      · rw [Multiset.count_cons_self, pow_succ']
      · refine Finset.prod_congr rfl fun x hx => ?_
        have hne : x ≠ a := (Finset.mem_erase.mp hx).1
        rw [Multiset.count_cons_of_ne hne]
    · rw [Finset.prod_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (fun h => ha (Multiset.mem_toFinset.mpr h)), pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      rw [Multiset.count_cons_of_ne hne]

private lemma squarefull_factorization {K : Type*} [Field K] [DecidableEq K]
    (g : Polynomial K) (hg : g.Monic) :
    let support := (UniqueFactorizationMonoid.normalizedFactors g).toFinset
    let mult := fun P : Polynomial K => (UniqueFactorizationMonoid.normalizedFactors g).count P
    let sqf := ∏ P ∈ support.filter (fun P => 2 ≤ mult P), P ^ mult P
    ∃ A B C : Polynomial K, A.Monic ∧ B.Monic ∧ C.Monic ∧
      sqf = A ^ 2 * B ^ 3 ∧ g = A ^ 2 * B ^ 3 * C := by
  intro support mult sqf
  have hg0 : g ≠ 0 := hg.ne_zero
  have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors g).prod = g := by
    have h := Polynomial.leadingCoeff_mul_prod_normalizedFactors g
    rw [hg.leadingCoeff, map_one, one_mul] at h
    exact h
  have hmem_monic : ∀ P ∈ support, P.Monic := by
    intro P hP
    have hP' : P ∈ UniqueFactorizationMonoid.normalizedFactors g := Multiset.mem_toFinset.mp hP
    exact ((Polynomial.mem_normalizedFactors_iff hg0).mp hP').2.1
  have hprod_finset : ∏ P ∈ support, P ^ mult P = g := by
    rw [← hprod_eq]
    exact (multiset_prod_eq_finset_prod_count _).symm
  let S₂ := support.filter (fun P => 2 ≤ mult P)
  let S₁ := support.filter (fun P => ¬ 2 ≤ mult P)
  have hsplit : sqf * (∏ P ∈ S₁, P ^ mult P) = g := by
    rw [← hprod_finset]
    exact Finset.prod_filter_mul_prod_filter_not support (fun P => 2 ≤ mult P) (fun P => P ^ mult P)
  let A : Polynomial K := ∏ P ∈ S₂, P ^ ((mult P - 3 * (mult P % 2)) / 2)
  let B : Polynomial K := ∏ P ∈ S₂, P ^ (mult P % 2)
  let C : Polynomial K := ∏ P ∈ S₁, P ^ mult P
  have hA_monic : A.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun P hP =>
      (hmem_monic P (Finset.mem_filter.mp hP).1).pow _
  have hB_monic : B.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun P hP =>
      (hmem_monic P (Finset.mem_filter.mp hP).1).pow _
  have hC_monic : C.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun P hP =>
      (hmem_monic P (Finset.mem_filter.mp hP).1).pow _
  have hAB : sqf = A ^ 2 * B ^ 3 := by
    dsimp only [sqf, A, B, S₂]
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P hP => ?_
    have hge2 : 2 ≤ mult P := (Finset.mem_filter.mp hP).2
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  refine ⟨A, B, C, hA_monic, hB_monic, hC_monic, hAB, ?_⟩
  rw [← hAB, hsplit]

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hle1 : (1 - r) * ∑ k ∈ Finset.range n, r ^ k ≤ 1 := by
    rw [hmul]
    have : 0 ≤ r ^ n := pow_nonneg hr0 n
    linarith
  rw [← le_div_iff₀' hpos, one_div] at hle1
  exact hle1

end PortCharTwoSquarefullTail

theorem Conjectures.Goldbach.PortCharTwoShiftedSquarefullDegreeTail : (by
  classical
  exact
    ∀ (K : Type*) [Field K] [Fintype K] [CharP K 2] (d hstar : ℕ) (v : Polynomial K),
      v.natDegree < d →
        let q : ℝ := (Fintype.card K : ℝ)
        let M := {f : Polynomial K // f.Monic ∧ f.natDegree = d}
        let support := fun f : Polynomial K => (UniqueFactorizationMonoid.normalizedFactors f).toFinset
        let mult := fun f P : Polynomial K => (UniqueFactorizationMonoid.normalizedFactors f).count P
        let squarefull := fun f : Polynomial K =>
          ∏ P ∈ (support f).filter (fun P => 2 ≤ mult f P), P ^ mult f P
        (Nat.card {f : M // hstar < (squarefull (f.1 + v)).natDegree} : ℝ) /
          q ^ d ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * q ^ (-(hstar : ℝ) / 2)) := by
  classical
  intro K _ _ _ d hstar v hv q M support mult squarefull
  have hq_ge2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (by omega : 0 < Fintype.card K)
  have hq_gt1 : (1 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast (by omega : 1 < Fintype.card K)
  have hshift_monic : ∀ f : M, (f.1 + v).Monic ∧ (f.1 + v).natDegree = d := by
    intro f
    have hvlt : v.natDegree < f.1.natDegree := by rw [f.2.2]; exact hv
    refine ⟨?_, ?_⟩
    · rw [Polynomial.Monic, add_comm, Polynomial.leadingCoeff_add_of_degree_lt
        (Polynomial.degree_lt_degree hvlt)]
      exact f.2.1.leadingCoeff
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hvlt, f.2.2]
  have hshift_sub_monic : ∀ f : M, (f.1 - v).Monic ∧ (f.1 - v).natDegree = d := by
    intro f
    have hneg_deg : (-v).natDegree = v.natDegree := Polynomial.natDegree_neg v
    have hvlt : (-v).natDegree < f.1.natDegree := by rw [hneg_deg, f.2.2]; exact hv
    rw [sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.Monic, add_comm, Polynomial.leadingCoeff_add_of_degree_lt
        (Polynomial.degree_lt_degree hvlt)]
      exact f.2.1.leadingCoeff
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hvlt, f.2.2]
  let eShift : {f : M // hstar < (squarefull (f.1 + v)).natDegree} ≃
      {g : M // hstar < (squarefull g.1).natDegree} :=
    { toFun := fun f => ⟨⟨f.1.1 + v, hshift_monic f.1⟩, f.2⟩
      invFun := fun g => ⟨⟨g.1.1 - v, hshift_sub_monic g.1⟩, by simpa [sub_add_cancel] using g.2⟩
      left_inv := fun f => by apply Subtype.ext; apply Subtype.ext; simp
      right_inv := fun g => by apply Subtype.ext; apply Subtype.ext; simp }
  rw [Nat.card_congr eShift]
  have hcard_eq : Nat.card {g : M // hstar < (squarefull g.1).natDegree} =
      (Finset.univ.filter (fun g : M => hstar < (squarefull g.1).natDegree)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_eq]
  let Good : Finset M := Finset.univ.filter (fun g : M => hstar < (squarefull g.1).natDegree)
  let Idx : Finset (ℕ × ℕ) := (Finset.Icc (hstar + 1) d) ×ˢ (Finset.range (d + 1))
  let fiber : ℕ × ℕ → Finset M := fun hb =>
    if hcond : 3 * hb.2 ≤ hb.1 ∧ (hb.1 - 3 * hb.2) % 2 = 0 ∧ hb.1 ≤ d then
      let a := (hb.1 - 3 * hb.2) / 2
      (Finset.univ : Finset (PortCharTwoSquarefullTail.MonicDeg K a ×
          PortCharTwoSquarefullTail.MonicDeg K hb.2 ×
          PortCharTwoSquarefullTail.MonicDeg K (d - hb.1))).image
        (fun t => ⟨t.1.1 ^ 2 * t.2.1.1 ^ 3 * t.2.2.1, by
          have hm1 : (t.1.1 ^ 2).Monic := t.1.2.1.pow 2
          have hm2 : (t.2.1.1 ^ 3).Monic := t.2.1.2.1.pow 3
          have hm12 : (t.1.1 ^ 2 * t.2.1.1 ^ 3).Monic := hm1.mul hm2
          have hm : (t.1.1 ^ 2 * t.2.1.1 ^ 3 * t.2.2.1).Monic := hm12.mul t.2.2.2.1
          refine ⟨hm, ?_⟩
          rw [hm12.natDegree_mul t.2.2.2.1, hm1.natDegree_mul hm2,
            t.1.2.1.natDegree_pow, t.2.1.2.1.natDegree_pow,
            t.1.2.2, t.2.1.2.2, t.2.2.2.2]
          dsimp only [a]
          omega⟩)
    else ∅
  have hGood_sub : Good ⊆ Idx.biUnion fiber := by
    intro g hg
    have hgt : hstar < (squarefull g.1).natDegree := (Finset.mem_filter.mp hg).2
    obtain ⟨A, B, C, hAm, hBm, hCm, hsqf, hg_eq⟩ :=
      PortCharTwoSquarefullTail.squarefull_factorization g.1 g.2.1
    have hsqf' : squarefull g.1 = A ^ 2 * B ^ 3 := by
      convert hsqf using 1
    set h := (squarefull g.1).natDegree
    set a := A.natDegree
    set b := B.natDegree
    set c := C.natDegree
    have hA2m : (A ^ 2).Monic := hAm.pow 2
    have hB3m : (B ^ 3).Monic := hBm.pow 3
    have hABm : (A ^ 2 * B ^ 3).Monic := hA2m.mul hB3m
    have hh_eq : h = 2 * a + 3 * b := by
      dsimp only [h]
      rw [hsqf', hA2m.natDegree_mul hB3m, hAm.natDegree_pow, hBm.natDegree_pow]
    have hd_eq : d = h + c := by
      rw [← g.2.2, hg_eq, hABm.natDegree_mul hCm, ← hsqf']
    have hcond : 3 * b ≤ h ∧ (h - 3 * b) % 2 = 0 ∧ h ≤ d := by omega
    have hmem_idx : (h, b) ∈ Idx := by
      simp only [Idx, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      omega
    refine Finset.mem_biUnion.mpr ⟨(h, b), hmem_idx, ?_⟩
    simp only [fiber, hcond, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
    have ha_eq : a = (h - 3 * b) / 2 := by omega
    have hc_eq : c = d - h := by omega
    refine ⟨(⟨A, hAm, ha_eq⟩, ⟨B, hBm, rfl⟩, ⟨C, hCm, hc_eq⟩), ?_⟩
    apply Subtype.ext
    exact hg_eq.symm
  let r : ℝ := q ^ (-(1 / 2 : ℝ))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (by norm_num)
  have hr_sq : r ^ 2 = q⁻¹ := by
    dsimp only [r]
    rw [← Real.rpow_natCast (q ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hq_pos.le]
    norm_num
    exact Real.rpow_neg_one q
  have hfiber_card : ∀ hb ∈ Idx, ((fiber hb).card : ℝ) / q ^ d ≤ r ^ hb.1 * r ^ hb.2 := by
    intro hb _
    by_cases hcond : 3 * hb.2 ≤ hb.1 ∧ (hb.1 - 3 * hb.2) % 2 = 0 ∧ hb.1 ≤ d
    · set a := (hb.1 - 3 * hb.2) / 2
      have hcard_nat : (fiber hb).card ≤
          (Fintype.card K) ^ a * (Fintype.card K) ^ hb.2 * (Fintype.card K) ^ (d - hb.1) := by
        dsimp only [fiber]
        rw [dite_eq_left hcond]
        calc _ ≤ (Finset.univ : Finset (PortCharTwoSquarefullTail.MonicDeg K a ×
                PortCharTwoSquarefullTail.MonicDeg K hb.2 ×
                PortCharTwoSquarefullTail.MonicDeg K (d - hb.1))).card := Finset.card_image_le
          _ = (Fintype.card K) ^ a * (Fintype.card K) ^ hb.2 * (Fintype.card K) ^ (d - hb.1) := by
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
                PortCharTwoSquarefullTail.card_monicDeg,
                PortCharTwoSquarefullTail.card_monicDeg,
                PortCharTwoSquarefullTail.card_monicDeg]
              ring
      have hcard_real : ((fiber hb).card : ℝ) ≤ q ^ (a + hb.2 + (d - hb.1)) := by
        have h1 : ((fiber hb).card : ℝ) ≤ q ^ a * q ^ hb.2 * q ^ (d - hb.1) := by
          dsimp only [q]
          exact_mod_cast hcard_nat
        simpa [pow_add] using h1
      have hexp : a + hb.2 + (d - hb.1) + (a + 2 * hb.2) = d := by omega
      have hdiv_eq : q ^ (a + hb.2 + (d - hb.1)) / q ^ d = r ^ hb.1 * r ^ hb.2 := by
        have h1 : q ^ d = q ^ (a + hb.2 + (d - hb.1)) * q ^ (a + 2 * hb.2) := by
          rw [← pow_add, hexp]
        rw [h1, div_mul_eq_div_div, div_self (pow_ne_zero _ hq_pos.ne'), one_div,
          ← inv_pow, ← hr_sq, ← pow_mul]
        have h2 : 2 * (a + 2 * hb.2) = hb.1 + hb.2 := by omega
        rw [h2, pow_add]
      calc ((fiber hb).card : ℝ) / q ^ d
          ≤ q ^ (a + hb.2 + (d - hb.1)) / q ^ d :=
            div_le_div_of_nonneg_right hcard_real (by positivity)
        _ = r ^ hb.1 * r ^ hb.2 := hdiv_eq
    · simp only [fiber, hcond, ↓reduceDIte, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  have hGood_le : (Good.card : ℝ) / q ^ d ≤ ∑ hb ∈ Idx, r ^ hb.1 * r ^ hb.2 := by
    have hnat : Good.card ≤ ∑ hb ∈ Idx, (fiber hb).card :=
      le_trans (Finset.card_le_card hGood_sub) Finset.card_biUnion_le
    have hreal : (Good.card : ℝ) ≤ ∑ hb ∈ Idx, ((fiber hb).card : ℝ) := by exact_mod_cast hnat
    calc (Good.card : ℝ) / q ^ d
        ≤ (∑ hb ∈ Idx, ((fiber hb).card : ℝ)) / q ^ d :=
          div_le_div_of_nonneg_right hreal (by positivity)
      _ = ∑ hb ∈ Idx, ((fiber hb).card : ℝ) / q ^ d := Finset.sum_div _ _ _
      _ ≤ ∑ hb ∈ Idx, r ^ hb.1 * r ^ hb.2 := Finset.sum_le_sum hfiber_card
  have hsum_prod : (∑ hb ∈ Idx, r ^ hb.1 * r ^ hb.2) =
      (∑ h ∈ Finset.Icc (hstar + 1) d, r ^ h) * (∑ b ∈ Finset.range (d + 1), r ^ b) := by
    dsimp only [Idx]
    rw [Finset.sum_product, Finset.sum_mul_sum]
  have hsum_h : (∑ h ∈ Finset.Icc (hstar + 1) d, r ^ h) ≤ r ^ hstar * (1 - r)⁻¹ := by
    have hsub_img : Finset.Icc (hstar + 1) d ⊆ (Finset.range (d + 1)).image (fun k => hstar + k) := by
      intro h hh
      rw [Finset.mem_Icc] at hh
      exact Finset.mem_image.mpr ⟨h - hstar, Finset.mem_range.mpr (by omega), by omega⟩
    have hinj : Set.InjOn (fun k => hstar + k) (Finset.range (d + 1) : Set ℕ) := by
      intro a _ b _ hab
      dsimp only at hab
      omega
    calc ∑ h ∈ Finset.Icc (hstar + 1) d, r ^ h
        ≤ ∑ h ∈ (Finset.range (d + 1)).image (fun k => hstar + k), r ^ h :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => by positivity
      _ = ∑ k ∈ Finset.range (d + 1), r ^ (hstar + k) := Finset.sum_image hinj
      _ = r ^ hstar * ∑ k ∈ Finset.range (d + 1), r ^ k := by
          simp_rw [pow_add, ← Finset.mul_sum]
      _ ≤ r ^ hstar * (1 - r)⁻¹ :=
          mul_le_mul_of_nonneg_left (PortCharTwoSquarefullTail.geom_sum_le_inv hr_pos.le hr_lt1 _)
            (by positivity)
  have hsum_b : (∑ b ∈ Finset.range (d + 1), r ^ b) ≤ (1 - r)⁻¹ :=
    PortCharTwoSquarefullTail.geom_sum_le_inv hr_pos.le hr_lt1 _
  have hr_hstar : r ^ hstar = q ^ (-(hstar : ℝ) / 2) := by
    dsimp only [r]
    rw [← Real.rpow_natCast (q ^ (-(1 / 2 : ℝ))) hstar, ← Real.rpow_mul hq_pos.le]
    congr 1
    ring
  calc (Good.card : ℝ) / q ^ d
      ≤ ∑ hb ∈ Idx, r ^ hb.1 * r ^ hb.2 := hGood_le
    _ = (∑ h ∈ Finset.Icc (hstar + 1) d, r ^ h) * (∑ b ∈ Finset.range (d + 1), r ^ b) := hsum_prod
    _ ≤ (r ^ hstar * (1 - r)⁻¹) * (1 - r)⁻¹ :=
        mul_le_mul hsum_h hsum_b (Finset.sum_nonneg fun _ _ => by positivity)
          (mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hr_lt1.le)))
    _ = (1 - r)⁻¹ ^ 2 * r ^ hstar := by ring
    _ = (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * q ^ (-(hstar : ℝ) / 2) := by rw [hr_hstar]
