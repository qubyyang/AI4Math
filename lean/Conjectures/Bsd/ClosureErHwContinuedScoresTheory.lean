import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB

/- Adapted from the local continued-scores, Euler product, half-plane primitive
   and Laplace lemmas in Conjectures.Bsd. The tent expansion below works
   directly with the infinite sum used by Window.kernel. -/
namespace ErHwScoresProof

section
private theorem ClosureLaplaceTsum : (by classical exact ∀ {ι : Type*} [Countable ι] {s w : ℝ} (hs : 1 < s) (f : ι → ℝ → ℝ) (b v : ι → ℝ), (∀ i : ι, Continuous (f i) ∧ MeasureTheory.IntegrableOn (fun x : ℝ => f i x * Real.exp (-s * x)) (Set.Ioi 0) ∧ (∫ x in Set.Ioi (0 : ℝ), f i x * Real.exp (-s * x)) = v i / s ^ 2) → Summable b → (∀ i : ι, ∀ x : ℝ, |f i x| ≤ b i * Real.exp |x|) → HasSum v w → Continuous (fun x : ℝ => ∑' i : ι, f i x) ∧ MeasureTheory.IntegrableOn (fun x : ℝ => (∑' i : ι, f i x) * Real.exp (-s * x)) (Set.Ioi 0) ∧ (∫ x in Set.Ioi (0 : ℝ), (∑' i : ι, f i x) * Real.exp (-s * x)) = w / s ^ 2) := by
  classical
  intro ι _ s w hs f b v hf hb hdom hv
  have hb_nonneg : ∀ i : ι, 0 ≤ b i := by
    intro i
    have h0 := hdom i 0
    simp only [abs_zero, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hcont_div : Continuous (fun x : ℝ => ∑' i : ι, f i x / Real.exp |x|) := by
    refine continuous_tsum (fun i => (hf i).1.div (Real.continuous_exp.comp continuous_abs)
      (fun x => Real.exp_ne_zero _)) hb ?_
    intro i x
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos |x|)]
    exact (div_le_iff₀ (Real.exp_pos |x|)).mpr (hdom i x)
  have hcont : Continuous (fun x : ℝ => ∑' i : ι, f i x) := by
    have heq : (fun x : ℝ => ∑' i : ι, f i x) =
        (fun x : ℝ => (∑' i : ι, f i x / Real.exp |x|) * Real.exp |x|) := by
      ext x
      rw [tsum_div_const, div_mul_cancel₀ _ (Real.exp_ne_zero _)]
    rw [heq]
    exact hcont_div.mul (Real.continuous_exp.comp continuous_abs)
  have hsum_f : ∀ x : ℝ, Summable (fun i : ι => f i x) := by
    intro x
    refine Summable.of_norm_bounded (hb.mul_right (Real.exp |x|)) (fun i => ?_)
    rw [Real.norm_eq_abs]
    exact hdom i x
  have hexp_int : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp ((1 - s) * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hB_int : MeasureTheory.IntegrableOn
      (fun x : ℝ => ∑' i : ι, b i * Real.exp ((1 - s) * x)) (Set.Ioi 0) := by
    have heq : (fun x : ℝ => ∑' i : ι, b i * Real.exp ((1 - s) * x)) =
        (fun x : ℝ => (∑' i : ι, b i) * Real.exp ((1 - s) * x)) := by
      ext x
      exact tsum_mul_right
    rw [heq]
    exact hexp_int.const_mul (∑' i : ι, b i)
  have hterm_bound : ∀ i : ι, ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖f i x * Real.exp (-s * x)‖ ≤ b i * Real.exp ((1 - s) * x) := by
    intro i x hx
    have hx0 : 0 < x := hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |f i x| * Real.exp (-s * x)
          ≤ (b i * Real.exp |x|) * Real.exp (-s * x) :=
            mul_le_mul_of_nonneg_right (hdom i x) (Real.exp_pos _).le
      _ = b i * Real.exp ((1 - s) * x) := by
            rw [abs_of_pos hx0, mul_assoc, ← Real.exp_add]
            congr 2
            ring
  have htot_bound : ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖(∑' i : ι, f i x) * Real.exp (-s * x)‖ ≤ ∑' i : ι, b i * Real.exp ((1 - s) * x) := by
    intro x hx
    have hx0 : 0 < x := hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hnorm_sum : Summable (fun i : ι => ‖f i x‖) := (hsum_f x).norm
    have hts : |∑' i : ι, f i x| ≤ ∑' i : ι, b i * Real.exp |x| := by
      calc
        |∑' i : ι, f i x| = ‖∑' i : ι, f i x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' i : ι, ‖f i x‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' i : ι, b i * Real.exp |x| :=
            Summable.tsum_le_tsum (fun i => by rw [Real.norm_eq_abs]; exact hdom i x)
              hnorm_sum (hb.mul_right (Real.exp |x|))
    calc
      |∑' i : ι, f i x| * Real.exp (-s * x)
          ≤ (∑' i : ι, b i * Real.exp |x|) * Real.exp (-s * x) :=
            mul_le_mul_of_nonneg_right hts (Real.exp_pos _).le
      _ = (∑' i : ι, b i) * Real.exp |x| * Real.exp (-s * x) := by rw [tsum_mul_right]
      _ = (∑' i : ι, b i) * Real.exp ((1 - s) * x) := by
            rw [abs_of_pos hx0, mul_assoc, ← Real.exp_add]
            congr 2
            ring
      _ = ∑' i : ι, b i * Real.exp ((1 - s) * x) := tsum_mul_right.symm
  have hint : MeasureTheory.IntegrableOn
      (fun x : ℝ => (∑' i : ι, f i x) * Real.exp (-s * x)) (Set.Ioi 0) := by
    refine hB_int.mono' ?_ ?_
    · exact (hcont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi htot_bound
  have hhas : HasSum (fun i : ι => ∫ x in Set.Ioi (0 : ℝ), f i x * Real.exp (-s * x))
      (∫ x in Set.Ioi (0 : ℝ), (∑' i : ι, f i x) * Real.exp (-s * x)) := by
    have h1 := MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun i x => f i x * Real.exp (-s * x))
      (bound := fun i x => b i * Real.exp ((1 - s) * x))
      (fun i => ((hf i).1.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (fun i => MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (hterm_bound i))
      (Filter.Eventually.of_forall fun x => hb.mul_right (Real.exp ((1 - s) * x)))
      hB_int
      (Filter.Eventually.of_forall fun x => by
        have hfx := (hsum_f x).hasSum
        exact hfx.mul_right (Real.exp (-s * x)))
    exact h1
  have hhas_eq : HasSum (fun i : ι => v i / s ^ 2)
      (∫ x in Set.Ioi (0 : ℝ), (∑' i : ι, f i x) * Real.exp (-s * x)) := by
    convert hhas using 1
    ext i
    exact ((hf i).2.2).symm
  have hhas_v : HasSum (fun i : ι => v i / s ^ 2) (w / s ^ 2) := hv.div_const (s ^ 2)
  exact ⟨hcont, hint, hhas_eq.unique hhas_v⟩
end

section
open MeasureTheory
namespace Ramps

lemma bound (a y x : ℝ) : |a*max (x-y) 0| ≤ (|a| * Real.exp (-y))*Real.exp x := by
  rw [abs_mul, abs_of_nonneg (le_max_right (x-y) 0), mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show -y+x = x-y by ring]
  exact max_le (by linarith [Real.add_one_le_exp (x-y)]) (Real.exp_pos _).le

lemma lap (a y s : ℝ) (hy : 0 ≤ y) (hs : 1 < s) :
    (∫ x in Set.Ioi (0:ℝ), a*max (x-y) 0 * Real.exp (-s*x)) =
      a*Real.exp (-s*y) / s^2 := by
  let g := (Set.Ioi (0:ℝ)).indicator (fun x => x * Real.exp (-(s*x)))
  have he : (∫ x, g x) = 1 / s^2 := by
    unfold g
    rw [integral_indicator measurableSet_Ioi]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (show (0:ℝ) < 2 by norm_num) (show 0 < s by linarith)
    norm_num [Real.Gamma_nat_eq_factorial,Real.Gamma_add_one] at h
    simpa [one_div] using h
  have eq (x) : (Set.Ioi (0:ℝ)).indicator (fun t => a * max (t-y) 0 * Real.exp (-s*t)) x =
      a*Real.exp (-s*y) * g (x-y) := by
    by_cases h : 0 < x-y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (show 0 < x by linarith)),max_eq_left h.le]
      unfold g
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h)]
      rw [show -s*x = -s*y + -(s*(x-y)) by ring,Real.exp_add]; ring
    unfold g
    rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp h),mul_zero]
    simp [Set.indicator,max_eq_right (le_of_not_gt h)]
  rw [← integral_indicator measurableSet_Ioi]
  simp_rw [eq]
  rw [integral_const_mul,integral_sub_right_eq_self,he]
  ring

end Ramps

private theorem ClosureRampSeriesLaplace : (by
  classical
  exact
    ∀ {ι : Type*} [Countable ι] (a y : ι → ℝ),
      (∀ i, 0 ≤ y i) → Summable (fun i => |a i| * Real.exp (-y i)) →
      ∀ s : ℝ, 1 < s →
        let T : ℝ → ℝ := fun x => ∑' i, a i * max (x - y i) 0
        Continuous T ∧
        MeasureTheory.IntegrableOn (fun x => T x * Real.exp (-s * x)) (Set.Ioi 0) ∧
        (∫ x in Set.Ioi (0 : ℝ), T x * Real.exp (-s * x)) =
          (∑' i, a i * Real.exp (-s * y i)) / s ^ 2) := by
  intro ι _ a y hy ha s hs T
  have hsum : Summable fun i => a i * Real.exp (-s*y i) := by
    refine Summable.of_norm_bounded ha fun i => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hy i])) (abs_nonneg _)
  apply ClosureLaplaceTsum hs
    (fun i x => a i * max (x-y i) 0) _ _ _ ha _ hsum.hasSum
  · intro i
    refine ⟨by fun_prop,?_,Ramps.lap _ _ _ (hy i) hs⟩
    apply Integrable.mono' ((integrableOn_exp_mul_Ioi
      (show 1-s < 0 by linarith) 0).integrable.const_mul (|a i| * Real.exp (-y i)))
      (Continuous.aestronglyMeasurable (by fun_prop))
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (Ramps.bound (a i) (y i) x) (Real.exp_pos (-s*x)).le
    rw [mul_assoc (|a i| * _),← Real.exp_add,show x + -s*x = (1-s)*x by ring] at h
    exact h
  · intro i x
    exact (Ramps.bound _ _ _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (le_abs_self _)) (by positivity))
end

section
private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
  rw [Real.log_rpow hxpos] at h1
  linarith

private theorem ClosureSummableCorrection : (by
  classical
  exact
    ∀ (S : Set Nat.Primes) (a : Nat.Primes × ℕ+ → ℝ) (h : Nat.Primes → ℕ → ℝ),
      Sᶜ.Finite → (∀ q, |a q| ≤ 2) →
      (∀ᶠ p : Nat.Primes in Filter.cofinite, ∀ k : ℕ+, k.val ≤ 2 → a (p,k) = h p k.val) →
      let u : Nat.Primes × ℕ+ → ℝ := fun q =>
        Real.log (q.1.val : ℝ) * Real.exp (-((q.2.val : ℝ) * Real.log (q.1.val : ℝ)) / 2)
      let K : Nat.Primes × ℕ+ → ℝ := fun q =>
        if q.1 ∈ S ∧ q.2.val ≤ 2 then u q * h q.1 q.2.val else 0
      Summable (fun q => |K q - u q * a q|)) := by
  classical
  intro S a h hSc ha hagree u K
  let f : Nat.Primes × ℕ+ → ℝ := fun q => |K q - u q * a q|
  let f₁ : Nat.Primes × ℕ+ → ℝ := fun q => if q.2.val ≤ 2 then f q else 0
  let f₂ : Nat.Primes × ℕ+ → ℝ := fun q => if q.2.val ≤ 2 then 0 else f q
  have hsplit : f = fun q => f₁ q + f₂ q := by
    ext q
    by_cases hq : q.2.val ≤ 2 <;> simp [f₁, f₂, hq]
  rw [show (fun q => |K q - u q * a q|) = fun q => f₁ q + f₂ q from hsplit]
  refine Summable.add ?_ ?_
  · refine summable_of_ne_finset_zero (s := ?_) ?_
    · have hbad_p : ({p : Nat.Primes | ¬(p ∈ S ∧ ∀ k : ℕ+, k.val ≤ 2 → a (p, k) = h p k.val)}).Finite := by
        have h1 : ({p : Nat.Primes | ¬(∀ k : ℕ+, k.val ≤ 2 → a (p, k) = h p k.val)}).Finite := by
          simpa [Filter.eventually_cofinite] using hagree
        refine (hSc.union h1).subset ?_
        intro p hp
        simp only [Set.mem_setOf_eq, not_and] at hp
        by_cases hpS : p ∈ S
        · exact Or.inr (hp hpS)
        · exact Or.inl hpS
      have hbad_k : ({k : ℕ+ | k.val ≤ 2}).Finite :=
        Set.Finite.preimage Subtype.val_injective.injOn (Set.finite_le_nat 2)
      exact (hbad_p.prod hbad_k).toFinset
    · intro q hq
      simp only [Set.Finite.mem_toFinset, Set.mem_prod, Set.mem_ofPred_eq] at hq
      by_cases hk : q.2.val ≤ 2
      · simp only [f₁, hk, ↓reduceIte, f]
        have hp_ok : q.1 ∈ S ∧ ∀ k : ℕ+, k.val ≤ 2 → a (q.1, k) = h q.1 k.val := by
          by_contra hbad
          exact hq ⟨hbad, hk⟩
        simp only [K, hp_ok.1, hk, and_self, ↓reduceIte, ← hp_ok.2 q.2 hk, sub_self, abs_zero]
      · simp [f₁, hk]
  · let g_p : Nat.Primes → ℝ := fun p => 8 * (p.val : ℝ) ^ (-(5 : ℝ) / 4)
    let g_k : ℕ+ → ℝ := fun k => (Real.exp (-(Real.log 2) / 2)) ^ (k.val - 3)
    have hsum_p : Summable g_p := by
      have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      have hsub : Summable (fun p : Nat.Primes => ((p.val : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
        hnat.comp_injective Subtype.val_injective
      refine (hsub.mul_left 8).congr fun p => ?_
      have hppos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
      simp only [g_p]
      rw [neg_div, Real.rpow_neg hppos.le]
    have hsum_k : Summable g_k := by
      let r : ℝ := Real.exp (-(Real.log 2) / 2)
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := by
        rw [Real.exp_lt_one_iff]
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        linarith
      have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
      have hshift : Summable (fun n : ℕ => r ^ (n - 3)) := by
        refine (summable_nat_add_iff 3).mp ?_
        simpa using hgeom
      exact hshift.comp_injective Subtype.val_injective
    have hprod : Summable (fun q : Nat.Primes × ℕ+ => g_p q.1 * g_k q.2) :=
      Summable.mul_of_nonneg hsum_p hsum_k (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_nonneg_of_le (fun q => by by_cases hk : q.2.val ≤ 2 <;> simp [f₂, f, hk]) ?_ hprod
    intro q
    by_cases hk : q.2.val ≤ 2
    · simp only [f₂, hk, ↓reduceIte]
      positivity
    · simp only [f₂, hk, ↓reduceIte, f, K, and_false, ↓reduceIte, zero_sub, abs_neg]
      have hk3 : 3 ≤ q.2.val := by omega
      have hp2 : (2 : ℝ) ≤ (q.1.val : ℝ) := Nat.cast_le.mpr q.1.prop.two_le
      have hppos : (0 : ℝ) < (q.1.val : ℝ) := by linarith
      have hlog_nonneg : 0 ≤ Real.log (q.1.val : ℝ) := Real.log_nonneg (by linarith)
      have hu_nonneg : 0 ≤ u q := mul_nonneg hlog_nonneg (Real.exp_pos _).le
      rw [abs_mul, abs_of_nonneg hu_nonneg]
      have hlog_bd : Real.log (q.1.val : ℝ) ≤ 4 * (q.1.val : ℝ) ^ ((1 : ℝ) / 4) :=
        log_le_four_rpow_quarter (by linarith)
      have hexp_split : Real.exp (-((q.2.val : ℝ) * Real.log (q.1.val : ℝ)) / 2) =
          (q.1.val : ℝ) ^ (-(3 : ℝ) / 2) *
          (Real.exp (-(Real.log (q.1.val : ℝ)) / 2)) ^ (q.2.val - 3) := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hppos, ← Real.exp_add]
        congr 1
        have hcast : ((q.2.val - 3 : ℕ) : ℝ) = (q.2.val : ℝ) - 3 := Nat.cast_sub hk3
        rw [hcast]
        ring
      have hexp_le : (Real.exp (-(Real.log (q.1.val : ℝ)) / 2)) ^ (q.2.val - 3) ≤ g_k q.2 := by
        refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
        refine Real.exp_le_exp.mpr ?_
        have hlog2 : Real.log 2 ≤ Real.log (q.1.val : ℝ) := Real.log_le_log (by norm_num) hp2
        linarith
      have hrpow_comb : (q.1.val : ℝ) ^ ((1 : ℝ) / 4) * (q.1.val : ℝ) ^ (-(3 : ℝ) / 2) =
          (q.1.val : ℝ) ^ (-(5 : ℝ) / 4) := by
        rw [← Real.rpow_add hppos]
        congr 1; norm_num
      calc u q * |a q|
          ≤ u q * 2 := mul_le_mul_of_nonneg_left (ha q) hu_nonneg
        _ = 2 * Real.log (q.1.val : ℝ) *
            ((q.1.val : ℝ) ^ (-(3 : ℝ) / 2) *
              (Real.exp (-(Real.log (q.1.val : ℝ)) / 2)) ^ (q.2.val - 3)) := by
            simp only [u, hexp_split]; ring
        _ ≤ 2 * (4 * (q.1.val : ℝ) ^ ((1 : ℝ) / 4)) *
            ((q.1.val : ℝ) ^ (-(3 : ℝ) / 2) * g_k q.2) := by
            have h1 : 2 * Real.log (q.1.val : ℝ) ≤ 2 * (4 * (q.1.val : ℝ) ^ ((1 : ℝ) / 4)) := by linarith
            have h2 : (q.1.val : ℝ) ^ (-(3 : ℝ) / 2) * (Real.exp (-(Real.log (q.1.val : ℝ)) / 2)) ^ (q.2.val - 3) ≤
                (q.1.val : ℝ) ^ (-(3 : ℝ) / 2) * g_k q.2 :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = g_p q.1 * g_k q.2 := by
            simp only [g_p]
            have : 2 * (4 * (q.1.val : ℝ) ^ ((1 : ℝ) / 4)) * ((q.1.val : ℝ) ^ (-(3 : ℝ) / 2) * g_k q.2) =
                8 * ((q.1.val : ℝ) ^ ((1 : ℝ) / 4) * (q.1.val : ℝ) ^ (-(3 : ℝ) / 2)) * g_k q.2 := by ring
            rw [this, hrpow_comb]
end

section
open Filter

private theorem PortErLaplaceEstimateTransfer : (by
  classical
  exact
    ∀ (L : ℂ → ℂ) (Z A M : ℝ → ℝ) (r : ℕ), ContinuousAt Z 0 → ContinuousAt M 0 → 0 < M 0 →
     (∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re = Z x - A x / M x) →
     (∀ d : ℝ, d < r → ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), d * M 0 < -x * A x) →
     ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), c < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x) := by
  classical
  intro L Z A M r hZ hM hM0 heq hA c hc
  obtain ⟨d, hcd, hdr⟩ : ∃ d : ℝ, c < d ∧ d < (r : ℝ) :=
    ⟨(c + (r : ℝ)) / 2, by linarith, by linarith⟩
  have hxZ : Tendsto (fun x : ℝ => x * Z x) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have hx : Tendsto (fun x : ℝ => x) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) :=
      (tendsto_id (x := nhds (0 : ℝ))).mono_left nhdsWithin_le_nhds
    have hZt : Tendsto Z (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Z 0)) :=
      (show Tendsto Z (nhds (0 : ℝ)) (nhds (Z 0)) from hZ).mono_left nhdsWithin_le_nhds
    have h := hx.mul hZt
    simpa using h
  have hT : Tendsto (fun x : ℝ => x * Z x + d * M 0 / M x)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds d) := by
    have hMt : Tendsto M (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (M 0)) :=
      (show Tendsto M (nhds (0 : ℝ)) (nhds (M 0)) from hM).mono_left nhdsWithin_le_nhds
    have hdiv : Tendsto (fun x : ℝ => d * M 0 / M x)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d * M 0 / M 0)) :=
      (tendsto_const_nhds (x := d * M 0)).div hMt hM0.ne'
    have h := hxZ.add hdiv
    have hd : d * M 0 / M 0 = d := mul_div_cancel_right₀ d hM0.ne'
    rw [hd] at h
    simpa using h
  have hpos : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), c < x * Z x + d * M 0 / M x :=
    hT.eventually (Ioi_mem_nhds hcd)
  have hMpos : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < M x := by
    have h := (show Tendsto M (nhds (0 : ℝ)) (nhds (M 0)) from hM).eventually (Ioi_mem_nhds hM0)
    exact h.filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hA d hdr, heq, hMpos] with x hx hAd heqhd hMx
  have hstep : x * Z x + d * M 0 / M x < x * Z x + (-x * A x) / M x := by
    have hq := div_lt_div_of_pos_right hAd hMx
    linarith
  have heq2 : x * Z x + (-x * A x) / M x = x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re := by
    rw [heqhd]
    field_simp [hMx.ne']
    ring
  calc c < x * Z x + d * M 0 / M x := hx
    _ < x * Z x + (-x * A x) / M x := hstep
    _ = x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re := heq2
end

section
open Set Metric Complex

namespace ERHalfplane

-- An exhaustion by discs tangent to the imaginary axis. Normalize all
-- local primitives at 1 so that uniqueness applies on every overlap.
private theorem primitive (f : ℂ → ℂ) (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
    (b : ℂ) :
    ∃ G : ℂ → ℂ, G 1 = b ∧ ∀ z : ℂ, 0 < z.re → HasDerivAt G (f z) z := by
  let U := fun r : ℝ => ball (r : ℂ) r
  have pos (r : ℝ) {z : ℂ} (hz : z ∈ U r) : 0 < z.re := by
    have h := mem_ball.mp hz
    rw [dist_comm, dist_eq_norm] at h
    have h' := (re_le_norm ((r : ℂ) - z)).trans_lt h
    rw [sub_re, ofReal_re] at h'
    linarith
  have localPrim (r : ℝ) :
      ∃ g : ℂ → ℂ, g 1 = b ∧ ∀ z ∈ U r, HasDerivAt g (f z) z := by
    have hd : DifferentiableOn ℂ f (ball (r : ℂ) r) :=
      fun z hz => (hf z (pos r hz)).differentiableWithinAt
    exact hd.isExactOn_ball.with_val_at 1 b
  choose g norm derivs using localPrim
  let ρ := fun z : ℂ => (z.re ^ 2 + z.im ^ 2) / z.re + 1
  have big (z : ℂ) (hz : 0 < z.re) : 1 ≤ ρ z := by
    dsimp [ρ]
    exact le_add_of_nonneg_left (by positivity)
  have inside (z : ℂ) (hz : 0 < z.re) : z ∈ U (ρ z) := by
    have hr : 0 < ρ z := lt_of_lt_of_le zero_lt_one (big z hz)
    rw [show U (ρ z) = ball (ρ z : ℂ) (ρ z) from rfl, mem_ball,
      Complex.dist_eq_re_im, ofReal_re, ofReal_im, sub_zero, Real.sqrt_lt' hr]
    have hmul : (ρ z - 1) * z.re = z.re ^ 2 + z.im ^ 2 := by
      dsimp [ρ]
      rw [add_sub_cancel_right, div_mul_cancel₀ _ hz.ne']
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have base (r : ℝ) (hr : 1 ≤ r) : (1 : ℂ) ∈ U r := by
    have hp : 0 < r := by linarith
    change (1 : ℂ) ∈ ball (r : ℂ) r
    rw [mem_ball, Complex.dist_eq_re_im, one_re, one_im, ofReal_re,
      ofReal_im, Real.sqrt_lt' hp]
    nlinarith
  refine ⟨fun z => g (ρ z) z, norm _, ?_⟩
  intro z hz
  apply (derivs _ z (inside z hz)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.eventually_mem (inside z hz)] with w hw
  have hw' := pos _ hw
  have ho : IsOpen (U (ρ w) ∩ U (ρ z)) := isOpen_ball.inter isOpen_ball
  have hc : Convex ℝ (U (ρ w) ∩ U (ρ z)) := (convex_ball _ _).inter (convex_ball _ _)
  have heq : EqOn (g (ρ w)) (g (ρ z)) (U (ρ w) ∩ U (ρ z)) :=
    ho.eqOn_of_deriv_eq hc.isPreconnected
      (fun x hx => (derivs _ x hx.1).differentiableAt.differentiableWithinAt)
      (fun x hx => (derivs _ x hx.2).differentiableAt.differentiableWithinAt)
      (fun x hx => (derivs _ x hx.1).deriv.trans (derivs _ x hx.2).deriv.symm)
      (show (1 : ℂ) ∈ U (ρ w) ∩ U (ρ z) from ⟨base _ (big w hw'), base _ (big z hz)⟩)
      ((norm _).trans (norm _).symm)
  exact heq ⟨inside w hw', hw⟩

end ERHalfplane

private theorem ClosureErContinuedGlue : (by
  classical
  exact
    ∀ (E : WeierstrassCurve ℚ) (S : Set Nat.Primes) (bad D pitch : ℂ → ℂ),
        let lf : ℂ → Nat.Primes → ℂ := fun s p =>
          (letI : Fact p.val.Prime := ⟨p.property⟩
           ((E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)).eval₂
              (Int.castRingHom ℂ) ((p.val : ℂ) ^ (-s)))⁻¹
        Sᶜ.Finite →
        (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ bad s ∧ bad s ≠ 0) →
        (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ pitch s) →
        (∀ s : ℂ, 1/2 < s.re → HasDerivAt D (-pitch s) s) →
        (∀ s : ℂ, 1/2 < s.re → HasProd (lf (1+s)) (bad (1+s) * Complex.exp (D s))) →
        ∃ L : ℂ → ℂ, (∀ s : ℂ, 3/2 < s.re → HasProd (lf s) (L s)) ∧
          (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s) ∧
          (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
          ∀ s : ℂ, 0 < s.re → logDeriv L (1+s) = logDeriv bad (1+s) - pitch s) := by
  intro E S bad D pitch lf _hS hbad hpitch hD hprod
  obtain ⟨G, hG1, hG⟩ := ERHalfplane.primitive (fun z => -pitch z)
    (fun z hz => (hpitch z hz).neg) (D 1)
  -- The supplied primitive and the extended primitive have the same
  -- derivative on the original half-plane and agree at the base point.
  have hGD : EqOn G D {s : ℂ | 1/2 < s.re} := by
    have ho : IsOpen {s : ℂ | 1/2 < s.re} := isOpen_lt continuous_const continuous_re
    have hc : Convex ℝ {s : ℂ | 1/2 < s.re} := convex_halfSpace_gt reCLM.isLinear _
    have dG (s : ℂ) (hs : s ∈ {s : ℂ | 1/2 < s.re}) : HasDerivAt G (-pitch s) s :=
      hG s (lt_trans (by norm_num : (0 : ℝ) < 1/2) hs)
    exact ho.eqOn_of_deriv_eq hc.isPreconnected
      (fun z hz => (dG z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (dG z hz).deriv.trans (hD z hz).deriv.symm)
      (show (1 : ℂ) ∈ {s : ℂ | 1/2 < s.re} by simp; norm_num) hG1
  let F := fun z : ℂ => Complex.exp (G (z - 1))
  have dF (z : ℂ) (hz : 1 < z.re) : HasDerivAt F (F z * (-pitch (z - 1))) z := by
    have h : 0 < (z - 1).re := by simpa using hz
    exact ((hG (z-1) h).comp_sub_const z 1).cexp
  refine ⟨bad * F, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h : 1 / 2 < (z - 1).re := by rw [sub_re,one_re]; linarith
    have e : (1 : ℂ) + (z - 1) = z := by ring
    have t := hprod (z - 1) h
    rw [e, ← hGD h] at t
    exact t
  · intro z hz
    exact (hbad z hz.le).1.differentiableAt.mul (dF z hz).differentiableAt
  · intro z hz
    exact mul_ne_zero (hbad z hz.le).2 (Complex.exp_ne_zero _)
  · intro s hs
    have h : 1 < (1 + s).re := by simpa using hs
    have hn : F (1+s) ≠ 0 := Complex.exp_ne_zero _
    rw [logDeriv_mul _ (hbad _ h.le).2 hn (hbad _ h.le).1.differentiableAt
      (dF _ h).differentiableAt, logDeriv_apply F, (dF _ h).deriv,
      mul_div_cancel_left₀ _ hn, add_sub_cancel_left, sub_eq_add_neg]
end

section
namespace BsdErEulerAnglesProdAux

private lemma hasSum_pnat_neg_log {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ+ => z ^ (k : ℕ) / (k : ℂ)) (-Complex.log (1 - z)) := by
  have h0 : HasSum (fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) (-Complex.log (1 - z)) := by
    simpa [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' hz
  let e : ℕ+ ≃ ℕ :=
    { toFun := fun k => k.val - 1
      invFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
      left_inv := fun k => Subtype.ext (Nat.sub_add_cancel k.pos)
      right_inv := fun n => Nat.add_sub_cancel n 1 }
  have heq : (fun k : ℕ+ => z ^ (k : ℕ) / (k : ℂ)) =
      (fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) ∘ e := by
    ext k
    change z ^ (k.val) / (k.val : ℂ) = z ^ ((k.val - 1) + 1) / (((k.val - 1) + 1 : ℕ) : ℂ)
    rw [Nat.sub_add_cancel k.pos]
  rw [heq]
  exact (e.hasSum_iff).mpr h0

private lemma hasProd_cexp_of_hasSum {ι : Type*} {g : ι → ℂ} {L : ℂ} (hg : HasSum g L) :
    HasProd (fun i => Complex.exp (g i)) (Complex.exp L) := by
  rw [HasProd]
  have h1 : Filter.Tendsto (fun t : Finset ι => Complex.exp (∑ i ∈ t, g i))
      Filter.atTop (nhds (Complex.exp L)) :=
    (Complex.continuous_exp.tendsto L).comp hg
  refine h1.congr fun t => ?_
  exact Complex.exp_sum t g

private lemma two_mul_cos_eq_exp (x : ℝ) :
    (2 : ℂ) * ((Real.cos x : ℝ) : ℂ) =
      Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-(Complex.I * (x : ℂ))) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := mul_comm _ _
  have h2 : -(x : ℂ) * Complex.I = -(Complex.I * (x : ℂ)) := by ring
  rw [h1, h2]
  ring

private lemma factor_identity {p : ℕ} (hp : p.Prime) (θ : ℝ) (s : ℂ) (hs : 1 / 2 < s.re) :
    let w := Complex.exp (-(s + 1 / 2) * ((Real.log (p : ℝ) : ℝ) : ℂ))
    1 - ((2 * Real.sqrt p * Real.cos θ : ℝ) : ℂ) * (p : ℂ) ^ (-(1 + s)) +
        (p : ℂ) * ((p : ℂ) ^ (-(1 + s))) ^ 2 =
      (1 - Complex.exp (Complex.I * (θ : ℂ)) * w) *
        (1 - Complex.exp (-(Complex.I * (θ : ℂ))) * w) ∧
    ‖w‖ ≤ (2 : ℝ)⁻¹ ∧
    ‖w‖ = (p : ℝ) ^ (-(s.re + 1 / 2)) := by
  intro w
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlog_eq : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) :=
    (Complex.ofReal_log hp_pos.le).symm
  have hcpow : (p : ℂ) ^ (-(1 + s)) =
      Complex.exp (-(1 + s) * ((Real.log (p : ℝ) : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hp_ne, hlog_eq, mul_comm]
  have hsqrt : ((Real.sqrt (p : ℝ) : ℝ) : ℂ) =
      Complex.exp ((1 / 2 : ℂ) * ((Real.log (p : ℝ) : ℝ) : ℂ)) := by
    have h1 : Real.sqrt (p : ℝ) = Real.exp ((1 / 2 : ℝ) * Real.log (p : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [h1, Complex.ofReal_exp]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hp_exp : (p : ℂ) = Complex.exp ((Real.log (p : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hp_pos, Complex.ofReal_natCast]
  have hsw : ((Real.sqrt (p : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-(1 + s)) = w := by
    rw [hsqrt, hcpow, ← Complex.exp_add]
    dsimp only [w]
    congr 1; ring
  have hpw2 : (p : ℂ) * ((p : ℂ) ^ (-(1 + s))) ^ 2 = w ^ 2 := by
    rw [hcpow]
    conv_lhs => arg 1; rw [hp_exp]
    rw [sq, sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hcos := two_mul_cos_eq_exp θ
  have hexp_mul : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hnorm_w : ‖w‖ = (p : ℝ) ^ (-(s.re + 1 / 2)) := by
    dsimp only [w]
    rw [Complex.norm_exp, Real.rpow_def_of_pos hp_pos]
    congr 1
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofNat_re]
    ring
  have hnorm_le : ‖w‖ ≤ (2 : ℝ)⁻¹ := by
    rw [hnorm_w]
    have h2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    calc (p : ℝ) ^ (-(s.re + 1 / 2))
        ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (p : ℝ)⁻¹ := Real.rpow_neg_one (p : ℝ)
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2le
  refine ⟨?_, hnorm_le, hnorm_w⟩
  have hterm1 : ((2 * Real.sqrt p * Real.cos θ : ℝ) : ℂ) * (p : ℂ) ^ (-(1 + s)) =
      ((2 : ℂ) * ((Real.cos θ : ℝ) : ℂ)) * w := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    calc (2 : ℂ) * ((Real.sqrt (p : ℝ) : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) * (p : ℂ) ^ (-(1 + s))
        = ((2 : ℂ) * ((Real.cos θ : ℝ) : ℂ)) * (((Real.sqrt (p : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-(1 + s))) := by ring
      _ = ((2 : ℂ) * ((Real.cos θ : ℝ) : ℂ)) * w := by rw [hsw]
  rw [hterm1, hpw2, hcos]
  linear_combination -w ^ 2 * hexp_mul

private lemma cos_exp_term_eq (p : ℕ) (θ : ℝ) (s : ℂ) (k : ℕ+) :
    let w := Complex.exp (-(s + 1 / 2) * ((Real.log (p : ℝ) : ℝ) : ℂ))
    (Complex.exp (Complex.I * (θ : ℂ)) * w) ^ (k : ℕ) / (k : ℂ) +
        (Complex.exp (-(Complex.I * (θ : ℂ))) * w) ^ (k : ℕ) / (k : ℂ) =
      (((2 * Real.cos (k.val * θ) / k.val : ℝ) : ℂ)) *
        Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ)) := by
  intro w
  have hw_k : w ^ (k : ℕ) = Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ)) := by
    dsimp only [w]
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  rw [mul_pow, mul_pow, hw_k, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hcos_k : Complex.exp ((k.val : ℂ) * (Complex.I * (θ : ℂ))) +
      Complex.exp ((k.val : ℂ) * -(Complex.I * (θ : ℂ))) =
      (2 : ℂ) * ((Real.cos ((k.val : ℝ) * θ) : ℝ) : ℂ) := by
    rw [two_mul_cos_eq_exp ((k.val : ℝ) * θ)]
    congr 2 <;> (rw [Complex.ofReal_mul, Complex.ofReal_natCast]; ring)
  rw [Complex.ofReal_div, Complex.ofReal_mul (2 : ℝ), Complex.ofReal_ofNat, Complex.ofReal_natCast]
  calc Complex.exp ((k.val : ℂ) * (Complex.I * (θ : ℂ))) *
          Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ)) / (k.val : ℂ) +
        Complex.exp ((k.val : ℂ) * -(Complex.I * (θ : ℂ))) *
          Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ)) / (k.val : ℂ)
      = (Complex.exp ((k.val : ℂ) * (Complex.I * (θ : ℂ))) +
          Complex.exp ((k.val : ℂ) * -(Complex.I * (θ : ℂ)))) / (k.val : ℂ) *
          Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ)) := by ring
    _ = (2 : ℂ) * ((Real.cos ((k.val : ℝ) * θ) : ℝ) : ℂ) / (k.val : ℂ) *
          Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ)) := by rw [hcos_k]

private lemma local_exp_eq {p : ℕ} (hp : p.Prime) (θ : ℝ) (s : ℂ) (hs : 1 / 2 < s.re) :
    let den := 1 - ((2 * Real.sqrt p * Real.cos θ : ℝ) : ℂ) * (p : ℂ) ^ (-(1 + s)) +
        (p : ℂ) * ((p : ℂ) ^ (-(1 + s))) ^ 2
    let term : ℕ+ → ℂ := fun k =>
      (((2 * Real.cos (k.val * θ) / k.val : ℝ) : ℂ)) *
        Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p : ℝ) : ℂ))
    den⁻¹ = Complex.exp (∑' k : ℕ+, term k) := by
  intro den term
  set w := Complex.exp (-(s + 1 / 2) * ((Real.log (p : ℝ) : ℝ) : ℂ))
  obtain ⟨hfac, hw_le, _⟩ := factor_identity hp θ s hs
  set z₁ := Complex.exp (Complex.I * (θ : ℂ)) * w
  set z₂ := Complex.exp (-(Complex.I * (θ : ℂ))) * w
  have hz₁_norm : ‖z₁‖ < 1 := by
    dsimp only [z₁]
    rw [norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
    linarith
  have hz₂_norm : ‖z₂‖ < 1 := by
    dsimp only [z₂]
    rw [norm_mul, show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by simp [mul_comm],
      Complex.norm_exp_ofReal_mul_I, one_mul]
    linarith
  have hsum_add := (hasSum_pnat_neg_log hz₁_norm).add (hasSum_pnat_neg_log hz₂_norm)
  have hterm_eq : (fun k : ℕ+ => z₁ ^ (k : ℕ) / (k : ℂ) + z₂ ^ (k : ℕ) / (k : ℂ)) = term := by
    ext k
    exact cos_exp_term_eq p θ s k
  rw [hterm_eq] at hsum_add
  rw [hsum_add.tsum_eq, Complex.exp_add, Complex.exp_neg, Complex.exp_neg]
  have hne₁ : 1 - z₁ ≠ 0 := by
    intro h0
    have : z₁ = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hz₁_norm
    linarith
  have hne₂ : 1 - z₂ ≠ 0 := by
    intro h0
    have : z₂ = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hz₂_norm
    linarith
  rw [Complex.exp_log hne₁, Complex.exp_log hne₂, ← mul_inv, ← hfac]

private lemma summable_double_angle (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (s : ℂ) (hs : 1 / 2 < s.re) :
    letI := Classical.decPred (· ∈ S)
    Summable (fun q : Nat.Primes × ℕ+ =>
      (((if q.1 ∈ S then (2 * Real.cos (q.2.val * θ q.1)) / q.2.val else 0) : ℝ) : ℂ) *
      Complex.exp (-(s + 1 / 2) * ((q.2.val * Real.log q.1.val : ℝ) : ℂ))) := by
  classical
  let F : Nat.Primes × ℕ+ → ℂ := fun q =>
    (((if q.1 ∈ S then (2 * Real.cos (q.2.val * θ q.1)) / q.2.val else 0) : ℝ) : ℂ) *
    Complex.exp (-(s + 1 / 2) * ((q.2.val * Real.log q.1.val : ℝ) : ℂ))
  let B : Nat.Primes × ℕ+ → ℝ := fun q =>
    2 * ((q.1.val : ℝ) ^ (-(s.re + 1 / 2))) ^ q.2.val
  have hnorm_le : ∀ q : Nat.Primes × ℕ+, ‖F q‖ ≤ B q := by
    intro ⟨p, k⟩
    dsimp only [F, B]
    have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
    have hexp_norm : ‖Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p.val : ℝ) : ℂ))‖ =
        ((p.val : ℝ) ^ (-(s.re + 1 / 2))) ^ k.val := by
      rw [Complex.norm_exp, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Real.rpow_def_of_pos hp_pos]
      congr 1
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.one_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofNat_re]
      ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_norm]
    have hpow_nn : 0 ≤ ((p.val : ℝ) ^ (-(s.re + 1 / 2))) ^ k.val := by positivity
    refine mul_le_mul_of_nonneg_right ?_ hpow_nn
    by_cases hpS : p ∈ S
    · rw [if_pos hpS]
      have hk1 : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast k.pos
      have hcos : |Real.cos (k.val * θ p)| ≤ 1 := Real.abs_cos_le_one _
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos (by linarith : (0 : ℝ) < k.val)]
      calc 2 * |Real.cos (k.val * θ p)| / (k.val : ℝ)
          ≤ 2 * 1 / 1 := div_le_div₀ (by norm_num) (by linarith) one_pos hk1
        _ = 2 := by norm_num
    · rw [if_neg hpS]
      norm_num
  have hB_nn : ∀ q, 0 ≤ B q := fun q => by dsimp only [B]; positivity
  have hB_row : ∀ p : Nat.Primes,
      Summable (fun k : ℕ+ => B (p, k)) ∧ (∑' k : ℕ+, B (p, k)) ≤ 4 * (p.val : ℝ) ^ (-(s.re + 1 / 2)) := by
    intro p
    set r : ℝ := (p.val : ℝ) ^ (-(s.re + 1 / 2))
    have hr_nn : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hr_le : r ≤ 1 / 2 := by
      have h2le : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
      calc (p.val : ℝ) ^ (-(s.re + 1 / 2))
          ≤ (p.val : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (p.val : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2le
        _ = 1 / 2 := by norm_num
    have hgeom : HasSum (fun n : ℕ => 2 * r * r ^ n) (2 * r * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr_nn (by linarith)).mul_left (2 * r)
    let e : ℕ+ ≃ ℕ :=
      { toFun := fun k => k.val - 1
        invFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
        left_inv := fun k => Subtype.ext (Nat.sub_add_cancel k.pos)
        right_inv := fun n => Nat.add_sub_cancel n 1 }
    have hrow_hs : HasSum (fun k : ℕ+ => B (p, k)) (2 * r * (1 - r)⁻¹) := by
      have heq : (fun k : ℕ+ => B (p, k)) = (fun n : ℕ => 2 * r * r ^ n) ∘ e := by
        ext k
        change 2 * r ^ k.val = 2 * r * r ^ (k.val - 1)
        have hsucc : k.val = (k.val - 1) + 1 := (Nat.sub_add_cancel k.pos).symm
        conv_lhs => rw [hsucc, pow_succ']
        ring
      rw [heq]
      exact (e.hasSum_iff).mpr hgeom
    refine ⟨hrow_hs.summable, ?_⟩
    rw [hrow_hs.tsum_eq]
    have hinv : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc 2 * r * (1 - r)⁻¹ ≤ 2 * r * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 4 * r := by ring
  have houter_dom : Summable (fun p : Nat.Primes => 4 * (p.val : ℝ) ^ (-(s.re + 1 / 2))) := by
    have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ (s.re + 1 / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hsub : Summable (fun p : Nat.Primes => ((p.val : ℝ) ^ (s.re + 1 / 2))⁻¹) :=
      hnat.comp_injective Subtype.val_injective
    have heq : (fun p : Nat.Primes => 4 * (p.val : ℝ) ^ (-(s.re + 1 / 2))) =
        fun p : Nat.Primes => 4 * ((p.val : ℝ) ^ (s.re + 1 / 2))⁻¹ := by
      ext p; rw [Real.rpow_neg (Nat.cast_nonneg _)]
    rw [heq]
    exact hsub.mul_left 4
  have houter : Summable (fun p : Nat.Primes => ∑' k : ℕ+, B (p, k)) :=
    Summable.of_nonneg_of_le (fun p => tsum_nonneg fun k => hB_nn (p, k))
      (fun p => (hB_row p).2) houter_dom
  have hB_sum : Summable B :=
    (summable_prod_of_nonneg hB_nn).mpr ⟨fun p => (hB_row p).1, houter⟩
  exact Summable.of_norm_bounded hB_sum hnorm_le

end BsdErEulerAnglesProdAux

open BsdErEulerAnglesProdAux

private theorem ClosureErEulerAnglesProd : (by
  classical
  exact
    ∀ (E : WeierstrassCurve ℚ) (S : Set Nat.Primes) (θ : Nat.Primes → ℝ),
        let den : ℂ → Nat.Primes → ℂ := fun s p =>
          (letI : Fact p.val.Prime := ⟨p.property⟩
           ((E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)).eval₂
              (Int.castRingHom ℂ) ((p.val : ℂ) ^ (-s)))
        let lf : ℂ → Nat.Primes → ℂ := fun s p => (den s p)⁻¹
        (∀ p : Nat.Primes, p ∈ S → ∀ s : ℂ,
          den s p = 1 - ((2 * Real.sqrt p.val * Real.cos (θ p) : ℝ) : ℂ) * (p.val : ℂ) ^ (-s)
            + (p.val : ℂ) * ((p.val : ℂ) ^ (-s))^2) →
        ∀ (hS : Sᶜ.Finite), ∀ s : ℂ, 1/2 < s.re →
          HasProd (lf (1+s))
            ((∏ p ∈ hS.toFinset, lf (1+s) p) *
             Complex.exp (∑' q : Nat.Primes × ℕ+,
                (((if q.1 ∈ S then (2 * Real.cos (q.2.val * θ q.1)) / q.2.val else 0) : ℝ) : ℂ) *
                Complex.exp (-(s + 1/2) * ((q.2.val * Real.log q.1.val : ℝ) : ℂ))))) := by
  classical
  intro E S θ den lf hden hS s hs
  let F : Nat.Primes × ℕ+ → ℂ := fun q =>
    (((if q.1 ∈ S then (2 * Real.cos (q.2.val * θ q.1)) / q.2.val else 0) : ℝ) : ℂ) *
    Complex.exp (-(s + 1 / 2) * ((q.2.val * Real.log q.1.val : ℝ) : ℂ))
  have hF_sum : Summable F := summable_double_angle S θ s hs
  let g : Nat.Primes → ℂ := fun p => ∑' k : ℕ+, F (p, k)
  have hmk_inj : ∀ p : Nat.Primes, Function.Injective (fun k : ℕ+ => (p, k)) :=
    fun _ _ _ h => (Prod.mk.inj h).2
  have hg_sum : Summable g := by
    have hnorm : Summable (fun q : Nat.Primes × ℕ+ => ‖F q‖) := hF_sum.norm
    have houter : Summable (fun p : Nat.Primes => ∑' k : ℕ+, ‖F (p, k)‖) :=
      ((summable_prod_of_nonneg (fun q => norm_nonneg (F q))).mp hnorm).2
    refine Summable.of_norm_bounded houter fun p => ?_
    exact norm_tsum_le_tsum_norm (hnorm.comp_injective (hmk_inj p))
  have hg_hasSum : HasSum g (∑' q : Nat.Primes × ℕ+, F q) := by
    have heq : (∑' q : Nat.Primes × ℕ+, F q) = ∑' p : Nat.Primes, g p :=
      hF_sum.tsum_prod' (fun p => hF_sum.comp_injective (hmk_inj p))
    rw [heq]
    exact hg_sum.hasSum
  have hprod_exp : HasProd (fun p : Nat.Primes => Complex.exp (g p))
      (Complex.exp (∑' q : Nat.Primes × ℕ+, F q)) :=
    hasProd_cexp_of_hasSum hg_hasSum
  have hexp_eq_lf : ∀ p : Nat.Primes, p ∈ S → Complex.exp (g p) = lf (1 + s) p := by
    intro p hpS
    have hden_p := hden p hpS (1 + s)
    dsimp only [lf, g, F]
    rw [hden_p]
    have hterm_eq : (fun k : ℕ+ =>
        (((if p ∈ S then (2 * Real.cos (k.val * θ p)) / k.val else 0) : ℝ) : ℂ) *
        Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p.val : ℝ) : ℂ))) =
        (fun k : ℕ+ =>
        (((2 * Real.cos (k.val * θ p) / k.val : ℝ) : ℂ)) *
        Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p.val : ℝ) : ℂ))) := by
      ext k; simp [hpS]
    rw [hterm_eq]
    exact (local_exp_eq p.property (θ p) s hs).symm
  have hexp_eq_one : ∀ p : Nat.Primes, p ∉ S → Complex.exp (g p) = 1 := by
    intro p hpS
    dsimp only [g, F]
    have hzero : (fun k : ℕ+ =>
        (((if p ∈ S then (2 * Real.cos (k.val * θ p)) / k.val else 0) : ℝ) : ℂ) *
        Complex.exp (-(s + 1 / 2) * ((k.val * Real.log p.val : ℝ) : ℂ))) = fun _ => 0 := by
      ext k; simp [hpS]
    rw [hzero, tsum_zero, Complex.exp_zero]
  rw [HasProd] at hprod_exp ⊢
  have htend : Filter.Tendsto
      (fun t : Finset Nat.Primes => (∏ p ∈ hS.toFinset, lf (1 + s) p) * (∏ p ∈ t, Complex.exp (g p)))
      Filter.atTop
      (nhds ((∏ p ∈ hS.toFinset, lf (1 + s) p) * Complex.exp (∑' q : Nat.Primes × ℕ+, F q))) :=
    hprod_exp.const_mul (∏ p ∈ hS.toFinset, lf (1 + s) p)
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop hS.toFinset] with t ht
  have hcompl_eq : ∏ p ∈ t \ hS.toFinset, Complex.exp (g p) = ∏ p ∈ t \ hS.toFinset, lf (1 + s) p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_not : p ∉ hS.toFinset := (Finset.mem_sdiff.mp hp).2
    have hpS : p ∈ S := by
      by_contra hns
      exact hp_not (hS.mem_toFinset.mpr hns)
    exact hexp_eq_lf p hpS
  have hfin_one : ∏ p ∈ hS.toFinset, Complex.exp (g p) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    exact hexp_eq_one p (hS.mem_toFinset.mp hp)
  have h1 : (∏ p ∈ t \ hS.toFinset, Complex.exp (g p)) * (∏ p ∈ hS.toFinset, Complex.exp (g p)) =
      ∏ p ∈ t, Complex.exp (g p) := Finset.prod_sdiff ht
  have h2 : (∏ p ∈ t \ hS.toFinset, lf (1 + s) p) * (∏ p ∈ hS.toFinset, lf (1 + s) p) =
      ∏ p ∈ t, lf (1 + s) p := Finset.prod_sdiff ht
  rw [← h1, hfin_one, mul_one, hcompl_eq, mul_comm, h2]
end

open Set Filter
open scoped Topology

namespace ContinuedLaplaceAux

theorem halfplane_eq_of_real {f g : ℂ → ℂ}
    (hf : ∀ z : ℂ, 1 / 2 < z.re → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, 1 / 2 < z.re → DifferentiableAt ℂ g z)
    (hEq : ∀ t : ℝ, 1 < t → f (t : ℂ) = g (t : ℂ))
    {z : ℂ} (hz : 1 / 2 < z.re) : f z = g z := by
  let S : Set ℂ := {w | 1 / 2 < w.re}
  have hS : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected S := (convex_halfSpace_gt Complex.reCLM.isLinear _).isPreconnected
  have hF : AnalyticOnNhd ℂ f S :=
    (show DifferentiableOn ℂ f S from fun w hw => (hf w hw).differentiableWithinAt).analyticOnNhd hS
  have hG : AnalyticOnNhd ℂ g S :=
    (show DifferentiableOn ℂ g S from fun w hw => (hg w hw).differentiableWithinAt).analyticOnNhd hS
  have hbase : (2 : ℂ) ∈ S := by change (1 / 2 : ℝ) < (2 : ℂ).re; norm_num
  have hcl : (2 : ℂ) ∈ closure ({w : ℂ | f w = g w} \ {(2 : ℂ)}) := by
    refine Metric.mem_closure_iff.mpr ?_
    intro ε hε
    let t : ℝ := 2 + ε / 2
    have ht : 2 < t := by dsimp [t]; linarith
    refine ⟨(t : ℂ), ⟨hEq t (by linarith), ?_⟩, ?_⟩
    · intro hm
      have h := congrArg Complex.re (mem_singleton_iff.mp hm)
      norm_num at h
      linarith
    · rw [dist_eq_norm, show (2 : ℂ) - (t : ℂ) = ((2 - t : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.le)]
      dsimp [t]
      linarith
  have hFreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), f w = g w :=
    mem_closure_ne_iff_frequently_within.mp hcl
  exact hF.eqOn_of_preconnected_of_frequently_eq hG hconn hbase hFreq hz

end ContinuedLaplaceAux


open Set Filter MeasureTheory
open scoped Topology

namespace ContinuedLaplaceAux

noncomputable def CLap (K : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (K x : ℂ)

private theorem integrable_shifted_pow_exp (a : ℝ) (ha : 0 < a) (m : ℕ) :
    IntegrableOn (fun x : ℝ => (x + 1)^m * Real.exp (-a * (x + 1))) (Ioi (0 : ℝ)) := by
  let T : ℝ → ℝ := fun t => t^m * Real.exp (-a * t)
  have hT : IntegrableOn T (Ioi (0 : ℝ)) := by
    simpa [T, Real.rpow_natCast] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (m : ℝ)) (b := a)
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) (by norm_num) ha)
  have hT1 : IntegrableOn T (Ioi (1 : ℝ)) :=
    hT.mono_set (Ioi_subset_Ioi (by norm_num))
  have hemb : MeasurableEmbedding (fun t : ℝ => t + 1) :=
    (Homeomorph.addRight (1 : ℝ)).isClosedEmbedding.measurableEmbedding
  have hpre : (fun t : ℝ => t + 1) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  have h := ((measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage hemb).2 hT1
  rw [hpre] at h
  exact h

theorem differentiableAt_cLap (K : ℝ → ℝ) (hK : Continuous K)
    (hpoly : ∃ C : ℝ, ∃ n : ℕ, 0 < C ∧ ∀ x, 0 ≤ x → |K x| ≤ C * (1 + x)^n)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (CLap K) z := by
  rcases hpoly with ⟨C, n, hC, hn⟩
  let μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let a := z.re / 2
  have ha : 0 < a := by dsimp [a]; linarith
  let s := {w : ℂ | a < w.re}
  have hzs : z ∈ s := by change a < z.re; dsimp [a]; linarith
  have hs : s ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hzs
  let F : ℂ → ℝ → ℂ := fun w x => Complex.exp (-w * (x : ℂ)) * (K x : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w x => Complex.exp (-w * (x : ℂ)) * (-(x : ℂ)) * (K x : ℂ)
  let B : ℝ → ℝ := fun x => (C * Real.exp a) * ((x + 1)^(n+1) * Real.exp (-a * (x + 1)))
  have hB : Integrable B μ :=
    (show Integrable (fun x : ℝ => (x + 1)^(n+1) * Real.exp (-a * (x + 1))) μ from
      integrable_shifted_pow_exp a ha (n+1)).const_mul (C * Real.exp a)
  have hBeq (x : ℝ) : B x = Real.exp (-a*x) * (C * (1+x)^(n+1)) := by
    dsimp only [B]
    rw [show -a * (x+1) = -a*x - a by ring, Real.exp_sub]
    field_simp [Real.exp_ne_zero]
    ring
  have hFn (w : ℂ) : Continuous (F w) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp hK)
  have hF'n (w : ℂ) : Continuous (F' w) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.neg)).mul (Complex.continuous_ofReal.comp hK)
  have hae : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hexp (w : ℂ) (x : ℝ) :
      ‖Complex.exp (-w * (x : ℂ))‖ = Real.exp (-w.re*x) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hexp_le (w : ℂ) (hw : w ∈ s) (x : ℝ) (hx : 0 ≤ x) :
      ‖Complex.exp (-w * (x : ℂ))‖ ≤ Real.exp (-a*x) := by
    rw [hexp]
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right (show a ≤ w.re from hw.le) hx)
  have hscale (x : ℝ) (hx : 0 ≤ x) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1+x) :
      t * |K x| ≤ C * (1+x)^(n+1) := by
    calc
      t * |K x| ≤ t * (C * (1+x)^n) := mul_le_mul_of_nonneg_left (hn x hx) ht
      _ ≤ (1+x) * (C * (1+x)^n) := mul_le_mul_of_nonneg_right ht' (by positivity)
      _ = C * (1+x)^(n+1) := by rw [pow_succ]; ring
  have hFi : Integrable (F z) μ := by
    refine hB.mono' (hFn z).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [hBeq, show ‖F z x‖ =
       ‖Complex.exp (-z * (x : ℂ))‖ * |K x| by simp [F, Complex.norm_real, Real.norm_eq_abs]]
    exact mul_le_mul (hexp_le z hzs x hx.le)
      (by simpa only [one_mul] using hscale x hx.le 1 zero_le_one (by linarith))
      (abs_nonneg _) (Real.exp_pos _).le
  have hbnd : ∀ᵐ x ∂μ, ∀ w ∈ s, ‖F' w x‖ ≤ B x := by
    filter_upwards [hae] with x hx w hw
    rw [hBeq, show ‖F' w x‖ =
       ‖Complex.exp (-w*(x:ℂ))‖ * (x * |K x|) by
      simp [F', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, mul_assoc]]
    exact mul_le_mul (hexp_le w hw x hx.le)
      (hscale x hx.le x hx.le (by linarith)) (by positivity) (Real.exp_pos _).le
  have hder (w : ℂ) (x : ℝ) : HasDerivAt (F · x) (F' w x) w := by
    simpa [F, F', neg_mul] using
      (((hasDerivAt_id w).neg.mul_const (x : ℂ)).cexp.mul_const (K x : ℂ))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (bound := B) hs
    (Eventually.of_forall fun w => (hFn w).aestronglyMeasurable)
    hFi (hF'n z).aestronglyMeasurable hbnd hB
    (Eventually.of_forall fun x w _ => hder w x)
  exact h.2.differentiableAt

theorem cLap_ofReal (K : ℝ → ℝ) (σ : ℝ) :
    CLap K (σ : ℂ) = ((∫ x in Ioi (0:ℝ), Real.exp (-σ*x) * K x) : ℝ) := by
  unfold CLap
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp [Complex.ofReal_mul, Complex.ofReal_neg]

theorem cLap_ofReal_re (K : ℝ → ℝ) (σ : ℝ) :
    (CLap K (σ : ℂ)).re = ∫ x in Ioi (0:ℝ), Real.exp (-σ*x) * K x := by
  rw [cLap_ofReal, Complex.ofReal_re]

end ContinuedLaplaceAux


open Polynomial Filter Topology MeasureTheory
open scoped BigOperators Classical Topology Polynomial
noncomputable section
namespace ContinuedScoresLocal

/- The finite-place factor lemma is adapted from the Apache-2.0 OpenAI/math source
   at 25d68c071b4859f800ddbe07a3d51f37830104d2, as ported in
   Conjectures.Bsd.LfunctionRational.Part60. Changes: local names and independent
   lifting of the elementary point bound. See the repository license. -/
open WeierstrassCurve.Affine in
private theorem point_card_bound {K : Type*} [Field K] [Finite K] (W : WeierstrassCurve K) :
    0 < Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 2 * Nat.card K + 1 := by
  classical
  let pts := {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
  rw [Nat.card_congr (nonsingularPointEquiv _)]
  change 0 < Nat.card (Option pts) ∧ Nat.card (Option pts) ≤ _
  let y₀ (x : K) := Classical.epsilon (W.toAffine.Equation x)
  let f : pts → Bool × K := fun ⟨(x,y),_⟩ => (decide (y = y₀ x), x)
  have hy (x y : K) (h : W.toAffine.Equation x y) (hne : y ≠ y₀ x) :
      y = W.toAffine.negY x (y₀ x) := by
    by_contra! h'
    exact hne (Y_eq_of_Y_ne h (Classical.epsilon_spec ⟨y,h⟩) rfl h')
  have inj : Function.Injective f := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ he
    simp only [f, Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨he,rfl⟩ := he
    have : y = y' := by
      by_cases hy' : y' = y₀ x
      · exact (he.mpr hy').trans hy'.symm
      · exact (hy x y h.1 (mt he.mp hy')).trans (hy x y' h'.1 hy').symm
    subst y'
    rfl
  let := Fintype.ofFinite K
  refine ⟨Nat.card_pos, ?_⟩
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f inj

abbrev pFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local instance (p : Nat.Primes) : Fact p.val.Prime := pFact p

def lp (E : WeierstrassCurve ℚ) (p : Nat.Primes) : ℤ[X] :=
  (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)

def basePow (p : Nat.Primes) (s : ℂ) : ℂ := (p.val : ℂ) ^ (-s)

def den (E : WeierstrassCurve ℚ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  (lp E p).eval₂ (Int.castRingHom ℂ) (basePow p s)

lemma res_card (p : Nat.Primes) : Nat.card (IsLocalRing.ResidueField (PadicInt p.val)) = p.val :=
  (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)


private lemma quad {p a : ℝ} {z : ℂ} (hp : 1 < p) (ha : |a| ≤ p) (hz : ‖z‖ ≤ p⁻¹) :
    1 - (a:ℂ)*z + p*z^2 ≠ 0 := by
  intro e
  have hr := congrArg Complex.re e
  have hi := congrArg Complex.im e
  simp [pow_two] at hr hi
  have h₁ := Complex.abs_re_le_norm z
  by_cases him : z.im = 0
  · rw [him] at hr
    have hzre : |z.re| ≤ p⁻¹ := h₁.trans hz
    have hprod : a * z.re ≤ 1 := by
      have h0 : |a| * |z.re| ≤ p * p⁻¹ := mul_le_mul ha hzre (abs_nonneg _) (by linarith)
      rw [mul_inv_cancel₀ (by linarith)] at h0
      exact (le_abs_self _).trans (by rwa [abs_mul])
    have hz0 : z.re ≠ 0 := by intro h0; rw [h0] at hr; norm_num at hr
    have hsq : 0 < p * (z.re * z.re) := mul_pos (by linarith) (mul_self_pos.mpr hz0)
    linarith
  have hr' : 2*p*z.re = a := mul_right_cancel₀ him (by linarith)
  have hs : ‖z‖^2 = z.re*z.re + z.im*z.im := by rw [Complex.sq_norm]; rfl
  have hnorm : p*‖z‖^2 = 1 := by rw [← hr'] at hr; nlinarith
  have hle : p*‖z‖ ≤ 1 := by
    rw [← mul_inv_cancel₀ (show p ≠ 0 by linarith)]
    exact mul_le_mul_of_nonneg_left hz (by linarith)
  have : ‖z‖ < 1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
  rw [sq, ← mul_assoc] at hnorm
  exact (not_le_of_gt this) (hnorm ▸ (mul_le_of_le_one_left (norm_nonneg _) hle))


lemma den_ne (E : WeierstrassCurve ℚ) (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    den E p s ≠ 0 := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hz : ‖basePow p s‖ ≤ (p.val : ℝ)⁻¹ := by
    rw [basePow, Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp.le (neg_le_neg hs)
  have hz1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
  unfold den lp WeierstrassCurve.localPolynomial
  rw [res_card]
  split
  · let W := ((E.baseChange (Padic p.val)).minimal (PadicInt p.val)).reduction (PadicInt p.val)
    have : Finite (IsLocalRing.ResidueField (PadicInt p.val)) :=
      Nat.finite_of_card_ne_zero ((res_card p).symm ▸ p.property.ne_zero)
    have h := point_card_bound W
    rw [res_card] at h
    have ha : |(p.val : ℝ) + 1 - Nat.card W.toAffine.Point| ≤ p.val := by
      have h1 : (1 : ℝ) ≤ Nat.card W.toAffine.Point := by exact_mod_cast h.1
      have h2 : (Nat.card W.toAffine.Point : ℝ) ≤ 2 * p.val + 1 := by exact_mod_cast h.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [W, eval₂_mul] using quad hp ha hz

  · split
    · rw [eval₂_sub, eval₂_one, eval₂_X]
      intro h
      rw [← sub_eq_zero.mp h] at hz1
      simp at hz1
    split
    · rw [eval₂_add, eval₂_one, eval₂_X]
      intro h
      rw [eq_neg_of_add_eq_zero_right h] at hz1
      simp at hz1
    · simp

lemma basePow_eq (p : Nat.Primes) (s : ℂ) :
    basePow p s = Complex.exp ((Real.log p.val : ℂ) * -s) := by
  rw [basePow, Complex.cpow_def_of_ne_zero (by exact_mod_cast p.property.ne_zero),
    Complex.ofReal_log (by positivity), Complex.ofReal_natCast]

def factor (E : WeierstrassCurve ℚ) (s : ℂ) (p : Nat.Primes) : ℂ := (den E p s)⁻¹

lemma localFactor_reg (E : WeierstrassCurve ℚ) (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (fun z => factor E z p) s ∧ factor E s p ≠ 0 := by
  refine ⟨AnalyticAt.inv ?_ (den_ne E p hs), inv_ne_zero (den_ne E p hs)⟩
  change AnalyticAt ℂ (den E p) s
  rw [show den E p = fun z => _ from funext (den.eq_def E p)]
  simp_rw [eval₂_eq_eval_map, basePow_eq]
  exact Differentiable.analyticAt (by fun_prop) _



private def tentAt (w t : ℝ) : ℝ := max (w - |t|) 0

private def momentR (w s : ℝ) : ℝ :=
  if s = 0 then w ^ 2 else
    ((Real.exp (w*s)-1)*(1-Real.exp (-(w*s))))/s^2

private def momentC (w : ℝ) (s : ℂ) : ℂ :=
  ((Complex.exp ((w:ℂ)*s)-1)*(1-Complex.exp (-((w:ℂ)*s))))/s^2

private lemma tent_ramps (w t : ℝ) (hw : 0 ≤ w) :
    tentAt w t = max (t+w) 0 - 2*max t 0 + max (t-w) 0 := by
  unfold tentAt
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, max_eq_left ht, max_eq_left (by linarith : 0 ≤ t+w)]
    by_cases H : t ≤ w
    · rw [max_eq_left (by linarith : 0 ≤ w-t), max_eq_right (by linarith : t-w ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : w-t ≤ 0), max_eq_left (by linarith : 0 ≤ t-w)]
      ring
  · rw [abs_of_neg (lt_of_not_ge ht), max_eq_right (le_of_not_ge ht),
      max_eq_right (by linarith : t-w ≤ 0)]
    simp only [sub_neg_eq_add, add_comm w t]
    ring

private lemma scaled_decay {ι : Type*} (b y : ι → ℝ) {s : ℝ}
    (hy : ∀ i, 0 ≤ y i) (hs : 1 ≤ s)
    (h : Summable (fun i => |b i| * Real.exp (-y i))) :
    Summable (fun i => b i * Real.exp (-s*y i)) := by
  refine Summable.of_norm_bounded h fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hy i])) (abs_nonneg _)

private theorem patch_laplace {ι : Type*} [Countable ι] (b y : ι → ℝ)
    (w : ℝ) (hw : 0 ≤ w) (hy : ∀ i, w ≤ y i)
    (hbase : Summable (fun i => |b i| * Real.exp (-y i))) :
    let K := fun x : ℝ => ∑' i, b i * tentAt w (x-y i)
    Continuous K ∧ ∀ s : ℝ, 1 < s →
      (∫ x in Set.Ioi (0:ℝ), Real.exp (-s*x) * K x)
        = momentR w s * ∑' i, b i * Real.exp (-s * y i) := by
  classical
  intro K
  have hy0 (i : ι) : 0 ≤ y i := hw.trans (hy i)
  let T (d : ℝ) (x : ℝ) := ∑' i, b i * max (x-(y i+d)) 0
  have hshift (d : ℝ) : Summable (fun i => |b i| *Real.exp (-(y i+d))) := by
    convert hbase.mul_right (Real.exp (-d)) using 1
    ext i
    rw [show -(y i+d) = -y i + -d by ring, Real.exp_add]
    ring
  have hsum (d x : ℝ) : Summable (fun i => b i * max (x-(y i+d)) 0) := by
    refine Summable.of_norm_bounded ((hshift d).mul_right (Real.exp x)) fun i => ?_
    rw [Real.norm_eq_abs]
    exact Ramps.bound _ _ _
  have hK (x : ℝ) : K x = T (-w) x - 2*T 0 x + T w x := by
    rw [← (hsum 0 x).tsum_mul_left, ← (hsum (-w) x).tsum_sub ((hsum 0 x).mul_left 2),
      ← ((hsum (-w) x).sub ((hsum 0 x).mul_left 2)).tsum_add (hsum w x)]
    change (∑' i : ι, b i * tentAt w (x-y i)) = _
    apply tsum_congr
    intro i
    rw [tent_ramps _ _ hw]
    simp only [sub_eq_add_neg, add_zero]
    rw [show x + -(y i + -w) = x + -y i + w by ring,
      show x + -(y i + w) = x + -y i + -w by ring]
    ring
  have hramp (d s : ℝ) (hd : ∀ i, 0 ≤ y i+d) (hs : 1<s) :=
    ClosureRampSeriesLaplace b (fun i => y i+d) hd (hshift d) s hs
  have hdMinus (i : ι) : 0 ≤ y i + -w := by linarith [hy i]
  have hd₀ (i : ι) : 0 ≤ y i + 0 := by simpa using hy0 i
  have hdPlus (i : ι) : 0 ≤ y i + w := add_nonneg (hy0 i) hw
  refine ⟨?_,?_⟩
  · have eq : K = fun x => T (-w) x - 2*T 0 x + T w x := funext hK
    rw [eq]
    exact (((hramp (-w) 2 hdMinus (by norm_num)).1).sub
      ((continuous_const (y := (2:ℝ))).mul (hramp 0 2 hd₀ (by norm_num)).1)).add
      (hramp w 2 hdPlus (by norm_num)).1
  · intro s hs
    let O := Set.Ioi (0:ℝ)
    let V (d : ℝ) (x : ℝ) := T d x * Real.exp (-s*x)
    have vMinus : IntegrableOn (V (-w)) O := (hramp (-w) s hdMinus hs).2.1
    have v₀ : IntegrableOn (V 0) O := (hramp 0 s hd₀ hs).2.1
    have vPlus : IntegrableOn (V w) O := (hramp w s hdPlus hs).2.1
    have vin (d : ℝ) (hd : ∀ i, 0 ≤ y i+d) :
        (∫ x in O, V d x) =
          (Real.exp (-s*d)*(∑' i, b i * Real.exp (-s*y i)))/s^2 := by
      rw [(hramp d s hd hs).2.2]
      congr 1
      rw [← (scaled_decay b y hy0 hs.le hbase).tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [show -s*(y i+d) = -s*d + -s*y i by ring, Real.exp_add]
      ring
    have intEq : (∫ x in O, Real.exp (-s*x)*K x) =
        ∫ x in O, V (-w) x - 2*V 0 x + V w x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change Real.exp (-s*x)*K x = V (-w) x - 2*V 0 x + V w x
        rw [hK]
        dsimp [V]
        ring
    change (∫ x in O, Real.exp (-s*x)*K x) = _
    have hIA :
        (∫ x in O, V (-w) x - 2*V 0 x + V w x) =
          (∫ x in O, V (-w) x - 2*V 0 x) + ∫ x in O, V w x :=
      integral_add (vMinus.sub (v₀.const_mul 2)) vPlus
    have hIS :
        (∫ x in O, V (-w) x - 2*V 0 x) =
          (∫ x in O, V (-w) x) - ∫ x in O, 2*V 0 x :=
      integral_sub vMinus (v₀.const_mul 2)
    rw [intEq, hIA,hIS, integral_const_mul, vin _ hdMinus, vin _ hd₀, vin _ hdPlus]
    have hs0 : s ≠ 0 := by linarith
    have he : Real.exp (w*s)*Real.exp (-(w*s)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [momentR, if_neg hs0]
    simp only [mul_zero, Real.exp_zero, one_mul]
    rw [show -s * -w = w*s by ring, show -s*w = -(w*s) by ring]
    linear_combination he * (∑' i, b i * Real.exp (-s*y i)) / s^2

private lemma continuous_moment (w : ℝ) : ContinuousAt (momentR w) 0 := by
  apply continuousAt_iff_punctured_nhds.mpr
  have hd₁ : HasDerivAt (fun s : ℝ => Real.exp (w*s)) w 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul w).exp)
  have hd₂ : HasDerivAt (fun s : ℝ => Real.exp (-(w*s))) (-w) 0 := by
    simpa using ((((hasDerivAt_id (0:ℝ)).const_mul w).neg).exp)
  have h₁ := hd₁.tendsto_slope_zero
  have h₂ := hd₂.tendsto_slope_zero.neg
  simp only [neg_neg] at h₂
  change Tendsto (momentR w) (𝓝[≠] (0:ℝ)) (𝓝 (momentR w 0))
  have hz : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin
  rw [show momentR w 0 = w^2 by simp [momentR], pow_two]
  refine (h₁.mul h₂).congr' (hz.mono fun s hs => ?_)
  simp only [momentR, if_neg hs, zero_add, mul_zero, neg_zero, Real.exp_zero, smul_eq_mul]
  ring

private lemma momentC_regular (w : ℝ) (hw : 0 < w) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (momentC w) s ∧ momentC w s ≠ 0 := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hel : Complex.exp ((w:ℂ)*s) ≠ 1 := by
    intro h
    have he := congrArg norm h
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.neg_re, neg_eq_zero] at he
    exact (mul_pos hw hs).ne' he
  have her : Complex.exp (-((w:ℂ)*s)) ≠ 1 := by
    intro h
    have he := congrArg norm h
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.neg_re, neg_eq_zero] at he
    exact (mul_pos hw hs).ne' he
  constructor
  · unfold momentC
    exact (show DifferentiableAt ℂ
      (fun t : ℂ => (Complex.exp ((w:ℂ)*t)-1)*(1-Complex.exp (-((w:ℂ)*t)))) s by
      fun_prop).div (by fun_prop) (pow_ne_zero _ hs0)
  · exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hel) (sub_ne_zero.mpr her.symm))
      (pow_ne_zero _ hs0)

private lemma moment_ofReal (w s : ℝ) (hs : s ≠ 0) :
    momentC w (s:ℂ) = (momentR w s : ℂ) := by
  simp only [momentC, momentR, if_neg hs, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_pow]

private abbrev Idx := Nat.Primes × ℕ+
private abbrev ShortIdx := Nat.Primes × Bool

private def plog (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ)
private def timeOf (q : Idx) : ℝ := (q.2.val : ℝ) * plog q.1

private lemma plog_pos (p : Nat.Primes) : 0 < plog p :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

private lemma plog_lower (p : Nat.Primes) : Real.log 2 ≤ plog p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le)

private lemma timeOf_ge (q : Idx) : plog q.1 ≤ timeOf q := by
  have hk : (1:ℝ) ≤ q.2.val := by exact_mod_cast q.2.pos
  exact le_mul_of_one_le_left (plog_pos _).le hk

private lemma timeOf_pos (q : Idx) : 0 < timeOf q :=
  (plog_pos _).trans_le (timeOf_ge _)

private theorem summable_time (u : ℝ) (hu : 1 < u) :
    Summable (fun q : Idx => Real.exp (-u * timeOf q)) := by
  let R : ℝ := Real.exp (-u * Real.log 2)
  let A (p : Nat.Primes) : ℝ := Real.exp (-u * plog p)
  have hA : Summable A := by
    have h := (Real.summable_nat_rpow_inv.mpr hu).comp_injective
      (Subtype.val_injective (p := Nat.Prime))
    refine h.congr fun p => ?_
    have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
    change ((p.val:ℝ)^u)⁻¹ = A p
    rw [← Real.rpow_neg hp.le, Real.rpow_def_of_pos hp]
    dsimp only [A,plog]
    congr 1
    ring
  have hR0 : 0 ≤ R := (Real.exp_pos _).le
  have hR1 : R < 1 := by
    dsimp only [R]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith)
      (Real.log_pos (by norm_num)))
  have hGeom : Summable (fun k : ℕ+ => R ^ (k.val-1)) := by
    have hNat : Summable (fun n : ℕ => R ^ (n-1)) := by
      apply (summable_nat_add_iff 1).mp
      simpa only [Nat.add_sub_cancel] using summable_geometric_of_lt_one hR0 hR1
    exact hNat.comp_injective Subtype.val_injective
  have hProd := Summable.mul_of_nonneg hA hGeom
    (fun _ => (Real.exp_pos _).le) (fun _ => pow_nonneg hR0 _)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_ hProd
  intro q
  have hk : (q.2.val : ℝ) = ((q.2.val-1 : ℕ):ℝ)+1 := by
    rw [Nat.cast_sub q.2.pos]
    norm_num
  have he : Real.exp (-u*timeOf q) = A q.1 * A q.1 ^ (q.2.val-1) := by
    dsimp only [A,timeOf]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hk]
    ring
  rw [he]
  have hAR : A q.1 ≤ R := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (plog_lower _) (by linarith))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le hAR _) (Real.exp_pos _).le

private theorem summable_log_time (u : ℝ) (hu : 1 < u) :
    Summable (fun q : Idx => plog q.1 * Real.exp (-u * timeOf q)) := by
  let δ : ℝ := (u-1)/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hu' : 1 < u-δ := by dsimp [δ]; linarith
  refine Summable.of_nonneg_of_le (fun q => mul_nonneg (plog_pos _).le (Real.exp_pos _).le) ?_
    ((summable_time (u-δ) hu').mul_left δ⁻¹)
  intro q
  have hl : plog q.1 ≤ Real.exp (δ*timeOf q)/δ := by
    apply (le_div_iff₀ hd).mpr
    have h₀ := mul_le_mul_of_nonneg_left (timeOf_ge q) hd.le
    linarith [Real.add_one_le_exp (δ*timeOf q)]
  calc
    plog q.1 * Real.exp (-u*timeOf q)
        ≤ (Real.exp (δ*timeOf q)/δ)*Real.exp (-u*timeOf q) :=
      mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le
    _ = δ⁻¹ * Real.exp (-(u-δ)*timeOf q) := by
      rw [div_eq_mul_inv, mul_comm (Real.exp _) δ⁻¹, mul_assoc, ← Real.exp_add]
      congr 2
      ring

private def aCoeff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) : ℝ :=
  if q.1 ∈ S then 2 * Real.cos (q.2.val * θ q.1) else 0

private lemma aCoeff_abs (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) :
    |aCoeff S θ q| ≤ 2 := by
  unfold aCoeff
  split
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [Real.abs_cos_le_one ((q.2.val:ℝ)*θ q.1)]
  · norm_num

private def corrCoeff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) : ℝ :=
  if q.2.val ≤ 2 then 0 else aCoeff S θ q

private def expAt (q : Idx) (z : ℂ) : ℂ :=
  Complex.exp (-(z+1/2) * (timeOf q:ℂ))

private def dPiece (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) : ℂ :=
  (((aCoeff S θ q / (q.2.val:ℝ) : ℝ):ℂ)) * expAt q z

private def pPiece (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) : ℂ :=
  ((plog q.1 * aCoeff S θ q : ℝ):ℂ) * expAt q z

private def tPiece (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) : ℂ :=
  ((plog q.1 * corrCoeff S θ q : ℝ):ℂ) * expAt q z

private def Dsum (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : Idx, dPiece S θ q z

private def Pfull (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : Idx, pPiece S θ q z

private def Ptail (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : Idx, tPiece S θ q z

private lemma expAt_norm (q : Idx) (z : ℂ) :
    ‖expAt q z‖ = Real.exp (-(z.re+1/2)*timeOf q) := by
  rw [expAt, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re,Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.div_ofNat_re, Complex.one_re, mul_zero,sub_zero]

private lemma expAt_bound (q : Idx) (z : ℂ) (a : ℝ) (ha : a ≤ z.re) :
    ‖expAt q z‖ ≤ Real.exp (-(a+1/2)*timeOf q) := by
  rw [expAt_norm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (timeOf_pos _).le)

private lemma expAt_deriv (q : Idx) (z : ℂ) :
    HasDerivAt (expAt q) (expAt q z * -(timeOf q:ℂ)) z := by
  change HasDerivAt (fun t : ℂ => Complex.exp (-(t+1/2)*(timeOf q:ℂ)))
    (Complex.exp (-(z+1/2)*(timeOf q:ℂ)) * -(timeOf q:ℂ)) z
  simpa only [one_mul,Pi.neg_apply,id_eq,neg_mul] using
    ((((hasDerivAt_id z).add_const (1/2:ℂ)).neg.mul_const (timeOf q:ℂ)).cexp)

private lemma dPiece_deriv (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ) :
    HasDerivAt (dPiece S θ q) (-pPiece S θ q z) z := by
  have h := (expAt_deriv q z).const_mul ((aCoeff S θ q / (q.2.val:ℝ) : ℝ):ℂ)
  have he : ((aCoeff S θ q / (q.2.val:ℝ) : ℝ):ℂ) *
      (expAt q z * -(timeOf q:ℂ)) = -pPiece S θ q z := by
    simp only [pPiece,timeOf,Complex.ofReal_mul,Complex.ofReal_div,neg_mul,Complex.ofReal_natCast]
    have hk : ((q.2.val:ℕ):ℂ) ≠ 0 := by exact_mod_cast q.2.pos.ne'
    field_simp [hk]
    <;> ring
  rw [he] at h
  exact h

private theorem Dsum_deriv (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) {z : ℂ}
    (hz : 1/2 < z.re) : HasDerivAt (Dsum S θ) (-Pfull S θ z) z := by
  let a : ℝ := (z.re+1/2)/2
  let O : Set ℂ := {s | a < s.re}
  have ha : 1/2 < a := by dsimp [a]; linarith
  have hz' : z ∈ O := by change a < z.re; dsimp [a]; linarith
  have hOpen : IsOpen O := isOpen_lt continuous_const Complex.continuous_re
  let u := fun q : Idx => 2 * Real.exp (-(a+1/2)*timeOf q)
  have hu : Summable u := (summable_time _ (by linarith)).mul_left 2
  have hf (q : Idx) : DifferentiableOn ℂ (dPiece S θ q) O :=
    fun s _ => (dPiece_deriv S θ q s).differentiableAt.differentiableWithinAt
  have hle (q : Idx) (s : ℂ) (hs : s ∈ O) : ‖dPiece S θ q s‖ ≤ u q := by
    rw [dPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div]
    have hk : (1:ℝ)≤q.2.val := by exact_mod_cast q.2.pos
    rw [abs_of_nonneg (by positivity : 0≤(q.2.val:ℝ))]
    have hcoef : |aCoeff S θ q|/(q.2.val:ℝ) ≤ 2 := by
      exact (div_le_iff₀ (by positivity)).mpr
        ((aCoeff_abs S θ q).trans (by linarith))
    exact mul_le_mul hcoef (expAt_bound q s a hs.le) (norm_nonneg _) (by norm_num)
  have Hd := Complex.differentiableOn_tsum_of_summable_norm hu hf hOpen hle
  have Hs := Complex.hasSum_deriv_of_summable_norm hu hf hOpen hle hz'
  have h₁ : HasDerivAt (Dsum S θ) (deriv (Dsum S θ) z) z :=
    (Hd.differentiableAt (hOpen.mem_nhds hz')).hasDerivAt
  have h₂ : HasSum (fun q => -pPiece S θ q z) (deriv (Dsum S θ) z) := by
    change HasSum (fun q => -pPiece S θ q z) (deriv (fun w => ∑' q, dPiece S θ q w) z)
    convert Hs using 1
    funext q
    exact (dPiece_deriv S θ q z).deriv.symm
  rw [← h₂.tsum_eq, tsum_neg] at h₁
  exact h₁

private theorem Pfull_summable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) {z : ℂ}
    (hz : 1/2 < z.re) : Summable (fun q : Idx => pPiece S θ q z) := by
  refine Summable.of_norm_bounded ((summable_log_time (z.re+1/2) (by linarith)).mul_left 2)
    fun q => ?_
  rw [pPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (plog_pos _),expAt_norm]
  calc
    _ ≤ plog q.1 * 2 * Real.exp (-(z.re+1/2)*timeOf q) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (aCoeff_abs S θ q) (plog_pos _).le) (Real.exp_pos _).le
    _ = _ := by ring

private theorem corr_summable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite) :
    Summable (fun q : Idx => |plog q.1 * corrCoeff S θ q| * Real.exp (-timeOf q/2)) := by
  have hb (q : Idx) : |corrCoeff S θ q| ≤ 2 := by
    unfold corrCoeff
    split
    · norm_num
    · exact aCoeff_abs S θ q
  have H := ClosureSummableCorrection S (corrCoeff S θ)
      (fun _ _ => 0) hS hb (Filter.Eventually.of_forall fun p k hk => by
        simp only [corrCoeff, hk, ite_true])
  convert H using 1
  ext q
  simp only [timeOf,plog,mul_zero,ite_self,zero_sub,abs_neg,abs_mul]
  rw [abs_of_pos (Real.exp_pos _)]
  ring

private lemma tPiece_bound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : Idx) (z : ℂ)
    (hz : 0 ≤ z.re) :
    ‖tPiece S θ q z‖ ≤ |plog q.1 * corrCoeff S θ q| * Real.exp (-timeOf q/2) := by
  rw [tPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,expAt_norm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [timeOf_pos q])) (abs_nonneg _)

private theorem Ptail_diff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (Ptail S θ) z := by
  let O : Set ℂ := {s | 0 < s.re}
  have hOpen : IsOpen O := isOpen_lt continuous_const Complex.continuous_re
  have H := Complex.differentiableOn_tsum_of_summable_norm (U := O)
    (corr_summable S θ hS)
    (fun q z _ => by
      have h := (expAt_deriv q z).const_mul ((plog q.1 * corrCoeff S θ q:ℝ):ℂ)
      exact h.differentiableAt.differentiableWithinAt)
    hOpen (fun q z hz => tPiece_bound S θ q z hz.le)
  exact H.differentiableAt (hOpen.mem_nhds hz)

private theorem Ptail_abs_cont (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite) :
    Continuous (fun x : ℝ => Ptail S θ (|x|:ℝ)) := by
  unfold Ptail
  exact continuous_tsum (fun q => by unfold tPiece expAt; fun_prop)
    (corr_summable S θ hS) (fun q x => tPiece_bound S θ q (|x|:ℝ) (by simp))

private def liftShort (i : ShortIdx) : Idx :=
  (i.1, if i.2 then 2 else 1)

private lemma liftShort_inj : Function.Injective liftShort := by
  rintro ⟨p,b⟩ ⟨p',b'⟩ e
  obtain rfl : p = p' := congrArg Prod.fst e
  cases b <;> cases b' <;> simp_all [liftShort]

private lemma liftShort_val (q : ShortIdx) :
    ((liftShort q).2.val : ℝ) = if q.2 then 2 else 1 := by
  rcases q with ⟨p,b⟩; cases b <;> rfl

private lemma liftShort_range (q : Idx) (hq : q.2.val≤2) :
    q ∈ Set.range liftShort := by
  refine ⟨(q.1, decide (q.2.val=2)), Prod.ext rfl ?_⟩
  apply Subtype.ext
  have h := q.2.pos
  by_cases h2 : q.2.val=2
  · simp only [liftShort,h2,decide_true,ite_true]
    exact h2.symm
  · have h1 : q.2.val=1 := by omega
    simp only [liftShort,h2,decide_false,ite_false]
    exact h1.symm

private def shortTime (q : ShortIdx) : ℝ := timeOf (liftShort q)

private def shortCoeff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : ShortIdx) : ℝ :=
  plog q.1 * Real.exp (-shortTime q / 2) * aCoeff S θ (liftShort q)

private def Pshort (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (z : ℂ) : ℂ :=
  ∑' q : ShortIdx, (shortCoeff S θ q:ℂ) * Complex.exp (-z*(shortTime q:ℂ))

private lemma short_exp (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : ShortIdx) (z : ℂ) :
    (shortCoeff S θ q:ℂ) * Complex.exp (-z*(shortTime q:ℂ)) =
      pPiece S θ (liftShort q) z := by
  simp only [shortCoeff,shortTime,pPiece,liftShort,expAt,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  rw [mul_right_comm (plog q.1 : ℂ), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private theorem pitch_split (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (hS : Sᶜ.Finite) {z : ℂ}
    (hz : 1/2 < z.re) : Pfull S θ z = Pshort S θ z + Ptail S θ z := by
  let f (q : Idx) := if q.2.val≤2 then pPiece S θ q z else 0
  have ht : Summable (fun q => tPiece S θ q z) :=
    Summable.of_norm_bounded (corr_summable S θ hS)
      (fun q => tPiece_bound S θ q z (by linarith))
  have heq (q : Idx) : pPiece S θ q z = f q + tPiece S θ q z := by
    by_cases h : q.2.val≤2 <;> simp [f,tPiece,corrCoeff,pPiece,h]
  have hf : Summable f := ((Pfull_summable S θ hz).sub ht).congr fun q => by
    rw [heq]
    ring
  have hsmall : ∀ q : ShortIdx, (liftShort q).2.val≤2 := by
    rintro ⟨p,b⟩; cases b
    · change 1 ≤ 2; decide
    · change 2 ≤ 2; decide
  have hfs : Function.support f ⊆ Set.range liftShort := by
    intro q hq
    by_cases h : q.2.val≤2
    · exact liftShort_range q h
    · exact False.elim (hq (if_neg h))
  have eqShort : Pshort S θ z = ∑' q : Idx, f q := by
    rw [Pshort, ← liftShort_inj.tsum_eq hfs]
    exact tsum_congr fun q => by rw [short_exp, show f (liftShort q) = _ from if_pos (hsmall q)]
  unfold Pfull Ptail
  simp_rw [heq]
  rw [hf.tsum_add ht,eqShort]

private theorem short_summable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) :
    Summable (fun q : ShortIdx => |shortCoeff S θ q| * Real.exp (-shortTime q)) := by
  have H := ((summable_log_time (3/2) (by norm_num)).mul_left 2).comp_injective liftShort_inj
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ H
  intro q
  simp only [Function.comp_def,shortCoeff,shortTime,abs_mul,abs_of_pos (plog_pos _),
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ plog q.1 * Real.exp (-timeOf (liftShort q)/2)*2 * Real.exp (-timeOf (liftShort q)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (aCoeff_abs S θ (liftShort q))
          (mul_nonneg (plog_pos _).le (Real.exp_pos _).le))
        (Real.exp_pos _).le
    _ = _ := by
      rw [mul_right_comm (plog q.1) _ 2, mul_assoc (_*2), ← Real.exp_add]
      rw [show -timeOf (liftShort q)/2 + -timeOf (liftShort q) =
        -(3/2:ℝ)*timeOf (liftShort q) by ring]
      rw [mul_comm (plog q.1) 2, mul_assoc]
      rfl

private lemma Pshort_ofReal (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (s : ℝ) :
    Pshort S θ (s:ℂ) = ((∑' q : ShortIdx, shortCoeff S θ q * Real.exp (-s*shortTime q)):ℝ) := by
  rw [Pshort,Complex.ofReal_tsum]
  refine tsum_congr fun q => ?_
  simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]

private theorem Pshort_diff (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    {z : ℂ} (hz : 1/2 < z.re) : DifferentiableAt ℂ (Pshort S θ) z := by
  let a : ℝ := (z.re+1/2)/2
  let O : Set ℂ := {s | a < s.re}
  have ha : 1/2 < a := by dsimp [a]; linarith
  have hOpen : IsOpen O := isOpen_lt continuous_const Complex.continuous_re
  have hz' : z ∈ O := by change a < z.re; dsimp [a]; linarith
  have H := Complex.differentiableOn_tsum_of_summable_norm (U := O)
    (((summable_log_time (a+1/2) (by linarith)).mul_left 2).comp_injective liftShort_inj)
    (fun q => show DifferentiableOn ℂ
      (fun s : ℂ => (shortCoeff S θ q:ℂ) * Complex.exp (-s*(shortTime q:ℂ))) O by fun_prop)
    hOpen ?_
  · exact H.differentiableAt (hOpen.mem_nhds hz')
  · intro q s hs
    rw [short_exp,pPiece,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
        abs_of_pos (plog_pos _)]
    have hcoef : plog q.1 * |aCoeff S θ (liftShort q)| ≤ 2*plog q.1 :=
      (mul_le_mul_of_nonneg_left (aCoeff_abs S θ _) (plog_pos _).le).trans_eq (mul_comm _ _)
    simpa only [Function.comp_def, liftShort, mul_assoc] using
      mul_le_mul hcoef (expAt_bound (liftShort q) s a hs.le)
        (norm_nonneg _) (mul_nonneg (by norm_num) (plog_pos _).le)

private def badProduct (E : WeierstrassCurve ℚ) (T : Finset Nat.Primes) (s : ℂ) : ℂ :=
  ∏ p ∈ T, factor E s p

private theorem bad_regular (E : WeierstrassCurve ℚ) (T : Finset Nat.Primes)
    (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ (badProduct E T) s ∧ badProduct E T s ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp only [badProduct,Finset.prod_empty]
      exact ⟨analyticAt_const,one_ne_zero⟩
  | @insert p T hp ih =>
      have hlocal := localFactor_reg E p hs
      have he : badProduct E (insert p T) = fun z => factor E z p * badProduct E T z := by
        funext z
        exact Finset.prod_insert hp
      rw [he]
      exact ⟨hlocal.1.mul ih.1,mul_ne_zero hlocal.2 ih.2⟩

private theorem euler_D (E : WeierstrassCurve ℚ) (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (hS : Sᶜ.Finite)
    (hN : ∀ p ∈ S, ∀ s : ℂ, den E p s =
       1 - ((2*Real.sqrt p.val*Real.cos (θ p):ℝ):ℂ) * basePow p s
         + (p.val:ℂ) * (basePow p s)^2)
    (s : ℂ) (hs : 1/2 < s.re) :
    HasProd (factor E (1+s)) (badProduct E hS.toFinset (1+s) * Complex.exp (Dsum S θ s)) := by
  classical
  have H := ClosureErEulerAnglesProd E S θ hN hS s hs
  have eq : Dsum S θ s = ∑' q : Idx,
      (((if q.1 ∈ S then (2 * Real.cos (q.2.val * θ q.1)) / q.2.val else 0) : ℝ) : ℂ) *
       Complex.exp (-(s + 1/2) * ((q.2.val * Real.log q.1.val : ℝ) : ℂ)) := by
    unfold Dsum
    refine tsum_congr fun q => ?_
    by_cases h : q.1 ∈ S <;> simp only [dPiece,expAt,timeOf,plog,aCoeff,h,ite_true,ite_false,zero_div]
  rw [eq]
  exact H

private theorem closeScores (E : WeierstrassCurve ℚ) (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (r : ℕ) (K : ℝ → ℝ) (w : ℝ) (hw : 0 < w) (hS : Sᶜ.Finite)
    (hN : ∀ p ∈ S, ∀ s : ℂ, den E p s =
       1 - ((2*Real.sqrt p.val*Real.cos (θ p):ℝ):ℂ) * basePow p s
         + (p.val:ℂ) * (basePow p s)^2)
    (hK : Continuous K)
    (hpoly : ∃ (C : ℝ) (n : ℕ), 0<C ∧ ∀ x, 0≤x → |K x|≤C*(1+x)^n)
    (hL : ∀ s : ℝ, 1 < s →
      (∫ x in Set.Ioi (0:ℝ), Real.exp (-s*x)*K x) =
        momentR w s * ∑' q : ShortIdx, shortCoeff S θ q * Real.exp (-s*shortTime q))
    (hScores : ∀ c : ℝ, c < (r:ℝ) →
      ∀ᶠ σ : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
        σ*(∫ x in Set.Ioi (0:ℝ), Real.exp (-σ*x)*K x) ≤ -(w^2)*c) :
    ∃ L : ℂ → ℂ, (∀ s : ℂ, 3/2 < s.re → HasProd (factor E s) (L s)) ∧
      (∀ s : ℂ, 1<s.re → DifferentiableAt ℂ L s) ∧
      (∀ s : ℂ, 1<s.re → L s ≠ 0) ∧
      ∀ c : ℝ, c < (r:ℝ) → ∀ᶠ x : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
        c < x*(logDeriv L (1+(x:ℂ))).re := by
  classical
  let A := ContinuedLaplaceAux.CLap K
  let bad := badProduct E hS.toFinset
  let pitch (z : ℂ) : ℂ := A z / momentC w z + Ptail S θ z
  have hA (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ A s :=
    ContinuedLaplaceAux.differentiableAt_cLap K hK hpoly hs
  have hProd (s : ℂ) (hs : 1/2 < s.re) :
      DifferentiableAt ℂ (fun z => momentC w z * Pshort S θ z) s :=
    (momentC_regular w hw s (by linarith)).1.mul (Pshort_diff S θ hs)
  have hRe (x : ℝ) (hx : 1 < x) :
      A (x:ℂ) = momentC w (x:ℂ) * Pshort S θ (x:ℂ) := by
    rw [show A (x:ℂ) = _ from ContinuedLaplaceAux.cLap_ofReal K x,
      moment_ofReal w x (by linarith), Pshort_ofReal, ← Complex.ofReal_mul, hL x hx]
  have hEq (s : ℂ) (hs : 1/2 < s.re) :
      A s = momentC w s * Pshort S θ s :=
    ContinuedLaplaceAux.halfplane_eq_of_real
      (fun z hz => hA z (by linarith)) hProd hRe hs
  have hDiff (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ pitch z :=
    ((hA z hz).div (momentC_regular w hw z hz).1 (momentC_regular w hw z hz).2).add
      (Ptail_diff S θ hS hz)
  have hD (z : ℂ) (hz : 1/2 < z.re) : HasDerivAt (Dsum S θ) (-pitch z) z := by
    have he : pitch z = Pfull S θ z := by
      change A z / momentC w z + Ptail S θ z = Pfull S θ z
      rw [hEq z hz, mul_comm (momentC w z),mul_div_cancel_right₀ _
        (momentC_regular w hw z (by linarith)).2, pitch_split S θ hS hz]
    rw [he]
    exact Dsum_deriv S θ hz
  have hBad (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ bad s ∧ bad s ≠ 0 :=
    bad_regular E _ s hs
  obtain ⟨L,hEuler,hLdiff,hLnonzero,hLog⟩ :=
    ClosureErContinuedGlue E S bad (Dsum S θ) pitch hS hBad hDiff hD
      (euler_D E S θ hS hN)
  refine ⟨L,hEuler,hLdiff,hLnonzero,?_⟩
  let AR (x : ℝ) : ℝ := ∫ t in Set.Ioi (0:ℝ), Real.exp (-x*t)*K t
  let Z (x : ℝ) : ℝ := (logDeriv bad (1+(x:ℂ))-Ptail S θ (|x|:ℝ)).re
  have hb1 : AnalyticAt ℂ bad 1 ∧ bad 1 ≠ 0 := hBad 1 (by norm_num)
  have ha1 : ContinuousAt (logDeriv bad) 1 :=
    hb1.1.deriv.continuousAt.div hb1.1.continuousAt hb1.2
  have hCx : ContinuousAt (fun x : ℝ => (1:ℂ)+(x:ℂ)) 0 := by fun_prop
  have h1 : ContinuousAt (fun x : ℝ => logDeriv bad (1+(x:ℂ))) 0 := by
    apply ContinuousAt.comp (f := (fun x : ℝ => (1:ℂ)+(x:ℂ))) (g := logDeriv bad) _ hCx
    simpa using ha1
  have hZ : ContinuousAt Z 0 :=
    Complex.continuous_re.continuousAt.comp (h1.sub (Ptail_abs_cont S θ hS).continuousAt)
  have hM0 : 0 < momentR w 0 := by
    simp [momentR]
    positivity
  have hID : ∀ᶠ x : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
      (logDeriv L (1+(x:ℂ))).re = Z x - AR x/momentR w x := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with x hx
    have hxp : 0<x := hx
    have hxc : 0 < (x:ℂ).re := by simpa using hxp
    rw [hLog (x:ℂ) hxc]
    dsimp only [pitch,Z,AR]
    rw [abs_of_pos hxp, show A (x:ℂ) = _ from ContinuedLaplaceAux.cLap_ofReal K x,
      moment_ofReal w x hxp.ne', ← Complex.ofReal_div]
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    ring
  have hStrict (c : ℝ) (hc : c < (r:ℝ)) : ∀ᶠ x : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
      c * momentR w 0 < -x * AR x := by
    let e := (c+(r:ℝ))/2
    have hce : c<e := by dsimp [e]; linarith
    have her : e<(r:ℝ) := by dsimp [e]; linarith
    filter_upwards [hScores e her] with x hx
    rw [show momentR w 0 = w^2 by simp [momentR]]
    calc
      c*w^2 < e*w^2 := mul_lt_mul_of_pos_right hce (by positivity)
      _ ≤ -x*AR x := by dsimp only [AR]; linarith only [hx]
  exact PortErLaplaceEstimateTransfer L Z AR (momentR w) r
    hZ (continuous_moment w) hM0 hID hStrict

open Conjectures.Bsd.ErUpperMegaB.Window

private lemma window_eq (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) :
    K S θ = fun x => ∑' q : ShortIdx, shortCoeff S θ q * tentAt width (x - shortTime q) := by
  classical
  funext x
  unfold K kernel
  refine tsum_congr fun q => ?_
  have hk : (liftShort q).2.val = ppow q := by
    rcases q with ⟨p,b⟩
    cases b <;> rfl
  have ht : shortTime q = shift q := by
    change ((liftShort q).2.val : ℝ) * plog q.1 = _
    rw [hk]
    rfl
  have ha : aCoeff S θ (liftShort q) =
      if q.1 ∈ S then 2 * Real.cos (ppAngle θ q) else 0 := by
    unfold aCoeff
    rw [hk]
    rfl
  rw [shortCoeff, ht, ha]
  change (if q.1 ∈ S ∧ |x - shift q| ≤ 1 then
            weight q * tent (x - shift q) * (2 * Real.cos (ppAngle θ q)) else 0) =
    weight q * (if q.1 ∈ S then 2 * Real.cos (ppAngle θ q) else 0) * tent (x - shift q)
  by_cases hp : q.1 ∈ S
  · rw [if_pos hp]
    by_cases hx : |x - shift q| ≤ 1
    · rw [if_pos ⟨hp,hx⟩, mul_right_comm]
    · have hz : tent (x - shift q) = 0 := by
        rw [tent, max_eq_right]
        unfold width
        linarith
      rw [if_neg (fun h => hx h.2), hz, mul_zero]
  · simp [hp]

end ContinuedScoresLocal
end
end ErHwScoresProof

open ErHwScoresProof.ContinuedScoresLocal
open Conjectures.Bsd.ErUpperMegaB.Window

theorem Conjectures.Bsd.ClosureErHwContinuedScoresTheory : (Conjectures.Bsd.ErUpperMegaB.HW.ContinuedScoresTheory) := by
  constructor
  intro E S θ r hS scores hNice
  have hw : 0 < width := by norm_num [width]
  have hy (q : ShortIdx) : width ≤ shortTime q := by
    have hb : width < Real.log 2 := by unfold width; linarith [Real.log_two_gt_d9]
    have hm : plog q.1 ≤ shortTime q := timeOf_ge (liftShort q)
    exact hb.le.trans ((plog_lower q.1).trans hm)
  have hlap := patch_laplace (shortCoeff S θ) shortTime width hw.le hy (short_summable S θ)
  have hcont : Continuous (K S θ) := by
    rw [window_eq]
    exact hlap.1
  obtain ⟨L, hEuler, hDiff, hNonzero, hEstimate⟩ :=
    closeScores E S θ r (K S θ) width hw hS (fun p hp s => hNice p hp s)
      hcont scores.poly_K (fun s hs => by rw [window_eq]; exact hlap.2 s hs) scores.lap_K
  exact ⟨L, ⟨hEuler, fun {s} hs => hDiff s hs⟩, hNonzero, hEstimate⟩
