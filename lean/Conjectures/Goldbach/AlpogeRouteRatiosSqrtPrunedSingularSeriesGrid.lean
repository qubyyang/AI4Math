import Conjectures.Goldbach.AlpogeRouteRatiosPrincipalPositiveDivisorBudget
import Conjectures.Goldbach.AlpogeRouteRatiosPrincipalResidueSelectorEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosPrincipalWeightedDivisorReindex
import Mathlib.Tactic

open Finset PositiveDivisors

namespace PrunedGridNormalization

noncomputable def C (q : ℕ) : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p ∧ ¬ p ∣ q then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private def eligible (q p : ℕ) : Prop := p.Prime ∧ 2 < p ∧ ¬ p ∣ q

private instance (q p : ℕ) : Decidable (eligible q p) :=
  inferInstanceAs (Decidable (p.Prime ∧ 2 < p ∧ ¬ p ∣ q))

private noncomputable def localTerm (q p : ℕ) : ℝ :=
  if eligible q p then (1 / ((p : ℝ) - 2)) / (p : ℝ) else 0

private theorem localBounds (q p : ℕ) : 0 ≤ localTerm q p ∧ localTerm q p ≤ f p := by
  by_cases h : eligible q p
  · have hg : Good p := ⟨h.1, h.2.1⟩
    have hp : (2 : ℝ) < p := by exact_mod_cast h.2.1
    simp only [localTerm, f, b, ite_eq_left h, ite_eq_left hg]
    exact ⟨by positivity, div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (by linarith)) (Nat.cast_nonneg _)⟩
  · rw [localTerm, ite_eq_right h]
    exact ⟨le_rfl, f_nonneg p⟩

private abbrev PrimeSets (q : ℕ) := {s : Finset ℕ // ∀ p ∈ s, eligible q p}

private def decode {q : ℕ} (s : PrimeSets q) : ℕ := r s.val

private theorem factors {q : ℕ} (s : PrimeSets q) : (decode s).primeFactors = s.val :=
  Nat.primeFactors_prod fun p hp => (s.property p hp).1

private theorem decode_injective (q : ℕ) : Function.Injective (@decode q) := by
  intro s t h
  apply Subtype.ext
  rw [← factors s, ← factors t, h]

private theorem decode_odd {q : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, eligible q p) : Odd (r s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r]
  | insert p t hpt ih =>
    have hp := hs p (mem_insert_self _ _)
    rw [r, prod_insert hpt]
    exact (hp.1.odd_of_ne_two hp.2.1.ne').mul (ih fun d hd => hs d (mem_insert_of_mem hd))

private theorem decode_coprime {q : ℕ} (s : PrimeSets q) : (decode s).Coprime q := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  exact (s.property p hp).1.coprime_iff_not_dvd.mpr (s.property p hp).2.2

private theorem decode_term {q : ℕ} (s : PrimeSets q) :
    (if (decode s).Coprime q then a (decode s) / (decode s : ℝ) else 0) =
      ∏ p ∈ s.val, localTerm q p := by
  have hsq := Nat.squarefree_prod_primeFactors (decode s)
  rw [factors] at hsq
  rw [ite_eq_left (decode_coprime s), a, ite_eq_left ⟨decode_odd s.val s.property, hsq⟩, factors]
  change (∏ p ∈ s.val, 1 / ((p : ℝ) - 2)) / ((∏ p ∈ s.val, p : ℕ) : ℝ) = _
  rw [Nat.cast_prod, ← prod_div_distrib]
  exact prod_congr rfl fun p hp => (ite_eq_left (s.property p hp)).symm

theorem normalized (q : ℕ) :
    Summable (fun d : ℕ => if d.Coprime q then a d / (d : ℝ) else 0) ∧
      C q * (∑' d : ℕ, if d.Coprime q then a d / (d : ℝ) else 0) = 1 ∧
      0 ≤ C q ∧ C q ≤ 1 := by
  classical
  have hl : Summable (localTerm q) := summable_of_sum_le (c := 1)
    (fun p => (localBounds q p).1) (fun s =>
      (sum_le_sum fun p _ => (localBounds q p).2).trans (sum_f s))
  let g := fun s : Finset ℕ => ∏ p ∈ s, localTerm q p
  have hg : Summable g := summable_finsetProd_of_summable_nonneg (fun p => (localBounds q p).1) hl
  let z := ∑' s, g s
  have hz : 1 ≤ z := by
    have he : g ∅ = 1 := by simp [g]
    rw [← he]
    exact hg.le_tsum (∅ : Finset ℕ) (fun t _ => prod_nonneg fun p _ => (localBounds q p).1)
  have hzpos : 0 < z := zero_lt_one.trans_le hz
  have hs : HasSum (fun s : PrimeSets q => g s.val) z := by
    refine (Subtype.val_injective.hasSum_iff (g := fun s : PrimeSets q => s.val) (f := g) ?_).mpr
      hg.hasSum
    intro s h
    have hh : ¬ ∀ p ∈ s, eligible q p := fun hs => h ⟨⟨s, hs⟩, rfl⟩
    push Not at hh
    obtain ⟨p, hp, hb⟩ := hh
    exact prod_eq_zero hp (by simp [localTerm, hb])
  have ha : HasSum (fun d : ℕ => if d.Coprime q then a d / (d : ℝ) else 0) z := by
    apply ((decode_injective q).hasSum_iff
      (f := fun d : ℕ => if d.Coprime q then a d / (d : ℝ) else 0) ?_).mp
    · exact hs.congr_fun decode_term
    · intro d hd
      by_cases hc : d.Coprime q
      · by_cases h : Odd d ∧ Squarefree d
        · exfalso
          apply hd
          refine ⟨⟨d.primeFactors, fun p hp => ?_⟩, Nat.prod_primeFactors_of_squarefree h.2⟩
          have hg' := good_of_odd h.1 hp
          refine ⟨hg'.1, hg'.2, fun hpq => ?_⟩
          exact (Nat.Prime.not_coprime_iff_dvd.mpr
            ⟨p, hg'.1, (Nat.mem_primeFactors.mp hp).2.1, hpq⟩) hc
        · simp [a, h]
      · simp [hc]
  have hprod : HasProd (fun p => 1 + localTerm q p) z :=
    hasProd_one_add_of_hasSum_prod hg.hasSum
  have hc : HasProd (fun p : ℕ =>
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ q then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) z⁻¹ := by
    apply (hprod.inv₀ hzpos.ne').congr_fun
    intro p
    by_cases h : eligible q p
    · have hp : (2 : ℝ) < p := by exact_mod_cast h.2.1
      rw [ite_eq_left (show p.Prime ∧ 2 < p ∧ ¬ p ∣ q from h), localTerm, ite_eq_left h]
      have hpos : 0 < 1 + (1 / ((p : ℝ) - 2)) / (p : ℝ) := by positivity
      field_simp [hpos.ne', show (p : ℝ) - 1 ≠ 0 by linarith,
        show (p : ℝ) - 2 ≠ 0 by linarith, show (p : ℝ) ≠ 0 by linarith]
      ring
    · simp only [ite_eq_right (show ¬(p.Prime ∧ 2 < p ∧ ¬ p ∣ q) from h), localTerm, ite_eq_right h, add_zero,
        inv_one]
  have hC : C q = z⁻¹ := hc.tprod_eq
  exact ⟨ha.summable, by rw [hC, ha.tsum_eq, inv_mul_cancel₀ hzpos.ne'],
    by rw [hC]; positivity, by rw [hC]; exact (inv_le_one₀ hzpos).mpr hz⟩

end PrunedGridNormalization

/- Adapted from the Goldbach project's SqrtPole.compare in
AlpogeRouteRatiosSqrtPrincipalPoleArithmetic/Compare.lean (Apache-2.0),
verified commit c6e8ea0f46fb74a38005946f10b577b3300dc520.
The split uses the natural floor of a real cutoff and allows a variable spacing. -/

namespace PrunedGridBudget

open Finset

theorem compare (a T : ℕ → ℝ) (y b E J C : ℝ) (hy : 1 ≤ y)
    (hb : 0 < b) (hb2 : b ≤ 2)
    (hE : 0 ≤ E) (hJ : 0 ≤ J) (hJE : J ≤ E) (ha : ∀ d, 0 ≤ a d) (ha0 : a 0 = 0)
    (hs : Summable (fun d : ℕ => a d / (d : ℝ)))
    (hC : 0 ≤ C) (hC1 : C ≤ 1) (heuler : C * (∑' d : ℕ, a d / (d : ℝ)) = 1)
    (hp : (∑ d ∈ Icc 1 ⌊y⌋₊, a d) ≤ 3 * (1 + Real.log (⌊y⌋₊ : ℝ)))
    (ht : (∑' d : ℕ, if ⌊y⌋₊ < d then a d / (d : ℝ) else 0) ≤ 6 / (⌊y⌋₊ : ℝ))
    (hT : ∀ d > 0, 0 ≤ T d ∧ T d ≤ E * y / (b * d))
    (herr : ∀ d > 0, |T d - J * y / (b * d)| ≤ E) :
    Summable (fun d => a d * T d) ∧
      |b * C * (∑' d, a d * T d) - y * J| ≤ 20 * E * (1 + Real.log y) := by
  classical
  let M := ⌊y⌋₊
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hM : 1 ≤ M := Nat.floor_pos.mpr hy
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (Nat.succ_le_iff.mp hM)
  have hMy : (M : ℝ) ≤ y := Nat.floor_le hy0.le
  have hyM : y ≤ 2 * (M : ℝ) := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hyM' : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
    linarith
  let model := fun d : ℕ => J * y / (b * d)
  let L := fun d : ℕ => if d ∈ Icc 1 M then a d else 0
  let U := fun d : ℕ => if M < d then a d / (d : ℝ) else 0
  have hL : HasSum L (∑ d ∈ Icc 1 M, a d) := by
    have he : (∑ d ∈ Icc 1 M, L d) = ∑ d ∈ Icc 1 M, a d :=
      sum_congr rfl fun d hd => ite_eq_left hd
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero (fun d hd => ite_eq_right hd)
  have hU : Summable U := by
    apply Summable.of_nonneg_of_le _ _ hs
    · intro d
      dsimp [U]
      split_ifs <;> first | exact div_nonneg (ha _) (Nat.cast_nonneg _) | rfl
    · intro d
      dsimp [U]
      split_ifs <;> first | exact div_nonneg (ha _) (Nat.cast_nonneg _) | rfl
  have hmain : HasSum (fun d => a d * model d) ((J * y / b) * (∑' d : ℕ, a d / (d : ℝ))) := by
    apply (hs.hasSum.mul_left (J * y / b)).congr_fun
    intro d
    simp only [model, div_eq_mul_inv, mul_inv_rev]
    ring
  let err := fun d => a d * (T d - model d)
  have hbound (d : ℕ) : ‖err d‖ ≤ E * L d + (E * y / b) * U d := by
    dsimp only [err]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha d)]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [L, U, ha0]
    by_cases hlow : d ≤ M
    · simp only [L, U, mem_Icc.mpr ⟨hd, hlow⟩, ite_true, not_lt_of_ge hlow, ite_false, mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left (herr d hd) (ha d)).trans_eq (mul_comm _ _)
    · have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
      have hm0 : 0 ≤ model d := by dsimp [model]; positivity
      have hme : model d ≤ E * y / (b * d) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJE hy0.le) (by positivity)
      have hdiff : |T d - model d| ≤ E * y / (b * d) := abs_le.mpr
        ⟨by linarith only [hme, (hT d hd).1], by linarith only [hm0, (hT d hd).2]⟩
      have hout : d ∉ Icc 1 M := fun h => hlow (mem_Icc.mp h).2
      simp only [L, U, hout, ite_false, lt_of_not_ge hlow, ite_true, mul_zero, zero_add]
      exact (mul_le_mul_of_nonneg_left hdiff (ha d)).trans_eq (by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring)
  have hlarge : (E * y / b) * (∑' d, U d) ≤ 12 * E / b := by
    calc
      _ ≤ (E * y / b) * (6 / (M : ℝ)) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (6 * E / b) * (y / (M : ℝ)) := by ring
      _ ≤ (6 * E / b) * 2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hM0).mpr hyM) (by positivity)
      _ = _ := by ring
  have hsmall : E * (∑ d ∈ Icc 1 M, a d) ≤ 3 * E * (1 + Real.log y) := by
    have hl : Real.log (M : ℝ) ≤ Real.log y := Real.log_le_log hM0 hMy
    calc
      _ ≤ E * (3 * (1 + Real.log (M : ℝ))) := mul_le_mul_of_nonneg_left hp hE
      _ ≤ E * (3 * (1 + Real.log y)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hl]) hE
      _ = _ := by ring
  have hmajor := (hL.mul_left E).add (hU.hasSum.mul_left (E * y / b))
  have herror := Summable.of_norm_bounded hmajor.summable hbound
  have hnorm := tsum_of_norm_bounded hmajor hbound
  rw [Real.norm_eq_abs] at hnorm
  have hsum := (herror.hasSum.add hmain).congr_fun (g := fun d => a d * T d)
    (fun d => by dsimp only [Pi.add_apply, err]; ring)
  have hmainVal : b * C * ((J * y / b) * (∑' d : ℕ, a d / (d : ℝ))) = y * J := by
    calc
      _ = (y * J) * (C * (∑' d : ℕ, a d / (d : ℝ))) := by
        field_simp

      _ = _ := by rw [heuler, mul_one]
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq, mul_add, hmainVal, add_sub_cancel_right, abs_mul,
    abs_of_nonneg (mul_nonneg hb.le hC)]
  have hlog : 0 ≤ Real.log y := Real.log_nonneg hy
  calc
    _ ≤ b * |(∑' d, err d)| :=
      mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hC1 hb.le) (abs_nonneg _)
    _ ≤ b * (3 * E * (1 + Real.log y) + 12 * E / b) :=
      mul_le_mul_of_nonneg_left (hnorm.trans (add_le_add hsmall hlarge)) hb.le
    _ = b * (3 * E * (1 + Real.log y)) + 12 * E := by
      rw [mul_add, mul_div_cancel₀ _ hb.ne']
    _ ≤ 2 * (3 * E * (1 + Real.log y)) + 12 * E :=
      by exact add_le_add (mul_le_mul_of_nonneg_right hb2 (by positivity)) le_rfl
    _ ≤ _ := by nlinarith only [hE, mul_nonneg hE hlog]

end PrunedGridBudget

set_option maxHeartbeats 4000000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let a := fun d : ℕ =>
      if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, (1 : ℝ)/((p : ℝ)-2) else 0
    let C := fun q : ℕ => ∏' p : ℕ,
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ q then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun (q h : ℕ) =>
      let b : ℕ := if Even q then 1 else 2
      if b ∣ h then (b : ℝ)*C q*(∑ d ∈ (h/b).divisors.filter (fun d => d.Coprime q), a d)
      else 0
    let F : ℝ → ℝ := fun u => (Real.pi/8)*u^2*(w u).re
    ∀ (q : ℕ), 1 ≤ q → ∀ y : ℝ, 1 ≤ y →
      Summable (fun h : ℕ => SS q h*F ((h : ℝ)/y)) ∧
      |(∑' h : ℕ, SS q h*F ((h : ℝ)/y)) -
        y*(∫ u in Set.Ioi (0 : ℝ), F u)| ≤ 20*Real.exp 20*(1+Real.log y)) := by
  classical
  intro sinc w a C SS F q hq y hy
  let b : ℕ := if Even q then 1 else 2
  let c : ℝ := PrunedGridNormalization.C q
  let a' : ℕ → ℝ := fun d => if d.Coprime q then PositiveDivisors.a d else 0
  let δ : ℕ → ℝ := fun d => (b : ℝ) * (d : ℝ) / y
  let T : ℕ → ℝ := fun d => SqrtResidue.grid (δ d)
  let f : ℕ → ℝ := fun n => SqrtResidue.F ((↑(b*n) : ℝ) / y)
  let E : ℝ := Real.exp 20
  let I : ℝ := SqrtResidue.I
  have hF (u : ℝ) : F u = SqrtResidue.F u := by
    simp only [F, w, Complex.ofReal_re, SqrtResidue.F, SelectorDraft.w, SelectorDraft.sinc, sinc]
  have hb : 0 < b := by dsimp [b]; split <;> decide
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hb₂ : (b : ℝ) ≤ 2 := by dsimp [b]; split <;> norm_num
  have hy' : 0 < y := by linarith
  have hδ (d : ℕ) (hd : 0 < d) : 0 < δ d := by dsimp [δ]; positivity
  have ha (d : ℕ) : 0 ≤ a' d := by
    dsimp [a']
    split
    · exact PositiveDivisors.a_nonneg d
    · rfl
  have ha₀ : a' 0 = 0 := by simp [a', PositiveDivisors.a]
  have hsf (d k : ℕ) : f (d*(k+1)) = SqrtResidue.F (((k:ℝ)+1)*δ d) := by
    dsimp only [f, δ]
    congr 1
    push_cast
    ring
  have hfast (d : ℕ) (hd : 0 < d) : T d ≤ E*y/((b : ℝ)*(d : ℝ)) := by
    have h := SqrtResidue.grid_fast (hδ d hd)
    change T d ≤ 2*E/(19*δ d) at h
    refine h.trans ?_
    have he : E*y/((b : ℝ)*(d : ℝ)) = E/δ d := by dsimp [δ]; field_simp
    rw [he]
    calc
      _ = (2*E/19)/δ d := by ring
      _ ≤ E/δ d := by
        apply div_le_div_of_nonneg_right _ (hδ d hd).le
        have hE : 0 ≤ E := Real.exp_nonneg _
        linarith only [hE]
  have herror (d : ℕ) (hd : 0 < d) : |T d-I*y/((b : ℝ)*(d : ℝ))| ≤ E := by
    have he : I*y/((b : ℝ)*(d : ℝ)) = I/δ d := by dsimp [δ]; field_simp
    rw [he]
    exact (SqrtResidue.grid_est (hδ d hd)).2
  obtain ⟨haS, hcS, hc0, hc1⟩ := PrunedGridNormalization.normalized q
  have hAfun (d : ℕ) : (if d.Coprime q then PositiveDivisors.a d/(d:ℝ) else 0) = a' d/(d:ℝ) := by
    dsimp [a']; split <;> simp
  simp_rw [hAfun] at haS hcS
  have hsub (n : ℕ) : a' n ≤ PositiveDivisors.a n := by
    dsimp [a']
    split
    · rfl
    · exact PositiveDivisors.a_nonneg n
  have hpre (M : ℕ) (hM : 1 ≤ M) :
      (∑ d ∈ Finset.Icc 1 M, a' d) ≤ 3*(1+Real.log (M : ℝ)) :=
    (Finset.sum_le_sum fun d _ => hsub d).trans (PositiveDivisors.estimates M hM).1
  have htail (M : ℕ) (hM : 1 ≤ M) :
      (∑' d : ℕ, if M < d then a' d/(d:ℝ) else 0) ≤ 6/(M:ℝ) := by
    have hsum : Summable (fun d : ℕ => PositiveDivisors.a d/(d:ℝ)) := PositiveDivisors.euler.1
    have hsum' := hsum.indicator {d : ℕ | M < d}
    have hsum₁ := haS.indicator {d : ℕ | M < d}
    have hdom := hsum₁.tsum_le_tsum (fun d => by
      by_cases h : M < d
      · simpa [Set.indicator, h] using div_le_div_of_nonneg_right (hsub d) (Nat.cast_nonneg d)
      · simp [Set.indicator, h]) hsum'
    exact (by simpa only [Set.indicator, Set.mem_ofPred_eq] using hdom :
      (∑' d : ℕ, if M < d then a' d/(d:ℝ) else 0) ≤
      ∑' d : ℕ, if M < d then PositiveDivisors.a d/(d:ℝ) else 0).trans
      (PositiveDivisors.estimates M hM).2
  have hfloor : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).mpr hy
  have hcmp := PrunedGridBudget.compare a' T y (b : ℝ) E I c hy hbR hb₂
    (Real.exp_nonneg 20) SqrtResidue.I_nonneg SqrtResidue.I_le ha ha₀ haS hc0 hc1 hcS
    (hpre _ hfloor) (htail _ hfloor) (fun d hd => ⟨SqrtResidue.grid_nonneg _, hfast d hd⟩) herror
  have hrows (d : ℕ) (hd : 1 ≤ d) :
      Summable (fun k : ℕ => f (d*(k+1))) ∧
        (∑' k : ℕ, f (d*(k+1))) ≤ (E*y/(b:ℝ))/(d:ℝ) := by
    simp_rw [hsf]
    have h := hfast d (by omega)
    have he : E*y/((b:ℝ)*(d:ℝ)) = (E*y/(b:ℝ))/(d:ℝ) := by ring
    rw [he] at h
    exact ⟨(SqrtResidue.grid_est (hδ d (by omega))).1, h⟩
  obtain ⟨hS, hS'⟩ := Conjectures.Goldbach.AlpogeRouteRatiosPrincipalWeightedDivisorReindex
    a' f (E*y/(b:ℝ)) (by dsimp [E]; positivity) ha (fun n => SqrtResidue.F_nonneg _) haS hrows
  simp_rw [hsf] at hS'
  change (∑' n : ℕ, f n * ∑ d ∈ n.divisors, a' d) = (∑' d : ℕ, a' (d+1)*T (d+1)) at hS'
  have hshift : (∑' d : ℕ, a' (d+1)*T (d+1)) = ∑' d : ℕ, a' d*T d := by
    have hs := hcmp.1.sum_add_tsum_nat_add 1
    simpa [ha₀] using hs
  have hsum : HasSum (fun h : ℕ => SS q h*F ((h:ℝ)/y))
      ((b:ℝ)*c*(∑' d : ℕ, a' d*T d)) := by
    let g : ℕ → ℕ := fun n => b*n
    have hginj : Function.Injective g := fun _ _ he => Nat.eq_of_mul_eq_mul_left hb he
    apply (hginj.hasSum_iff (f := fun h => SS q h*F ((h:ℝ)/y)) ?_).mp
    · rw [← hshift, ← hS']
      apply (hS.hasSum.mul_left ((b:ℝ)*c)).congr_fun
      intro n
      have hbn : b ∣ b*n := dvd_mul_right _ _
      have hdiv : b*n/b = n := Nat.mul_div_cancel_left n hb
      have hsum_eq : (∑ d ∈ n.divisors.filter (fun d => d.Coprime q), a d) =
          ∑ d ∈ n.divisors, a' d := by
        rw [Finset.sum_filter]
        rfl
      simp only [g, hF]
      change (if b ∣ b*n then (b:ℝ)*c*(∑ d ∈ (b*n/b).divisors.filter (fun d => d.Coprime q), a d)
        else 0) * SqrtResidue.F ((↑(b*n):ℝ)/y) = _
      rw [ite_eq_left hbn, hdiv, hsum_eq]
      dsimp only [f]
      ring
    · intro h hne
      have hnd : ¬ b ∣ h := by
        rintro ⟨n, hn⟩
        exact hne ⟨n, hn.symm⟩
      change (if b ∣ h then _ else 0) * F ((h:ℝ)/y) = 0
      rw [ite_eq_right hnd, zero_mul]
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  simp_rw [hF]
  exact hcmp.2
