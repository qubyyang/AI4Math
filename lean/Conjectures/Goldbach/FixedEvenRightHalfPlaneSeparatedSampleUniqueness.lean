import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SumOverResidueClass

open Complex Filter Function Finset Metric Set Asymptotics
open scoped Topology BigOperators

namespace Conjectures.Goldbach
namespace SeparatedSampleProof

private theorem shift_norm (a : ℝ) (z : ℂ) :
    ‖z + a‖ ^ 2 = ‖z‖ ^ 2 + 2 * a * z.re + a ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

private theorem shift_ne {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 ≤ z.re) :
    z + a ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

private noncomputable def factor (a : ℝ) (z : ℂ) : ℂ := (z - a) / (z + a)

private theorem factor_lt {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    ‖factor a z‖ < 1 := by
  have h : ‖z - (a : ℂ)‖ < ‖z + (a : ℂ)‖ := by
    have h₁ := shift_norm a z
    have h₂ := shift_norm (-a) z
    rw [ofReal_neg, ← sub_eq_add_neg] at h₂
    have hp : 0 < 4 * a * z.re := by positivity
    have hs : ‖z - (a : ℂ)‖ ^ 2 < ‖z + (a : ℂ)‖ ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hs
  unfold factor
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr (shift_ne ha hz.le)), one_mul]
  exact h

-- The Cayley transform sends the sample to zero, where Schwarz bounds the divided difference.
private theorem remove_factor {F : ℂ → ℂ} {a B : ℝ} (ha : 0 < a)
    (hf : ∀ z, 0 < z.re → AnalyticAt ℂ F z)
    (hb : ∀ z, 0 < z.re → ‖F z‖ ≤ B) (hzero : F a = 0) :
    ∃ G : ℂ → ℂ,
      (∀ z, 0 < z.re → AnalyticAt ℂ G z) ∧
      (∀ z, 0 < z.re → ‖G z‖ ≤ B) ∧
      (∀ z, 0 < z.re → F z = factor a z * G z) := by
  let ψ : ℂ → ℂ := fun w => (a : ℂ) * (1 + w) / (1 - w)
  have hden {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [← he, norm_one] at hw
    exact (lt_irrefl _) hw
  have hψ {w : ℂ} (hw : ‖w‖ < 1) : 0 < (ψ w).re := by
    have hs : Complex.normSq w < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg w]
    change 0 < (((a : ℂ) * (1 + w)) / (1 - w)).re
    rw [Complex.div_re, ← add_div]
    apply div_pos _ (Complex.normSq_pos.mpr (hden hw))
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, zero_mul, sub_zero, zero_add, zero_sub]
    have hn : 0 < a * (1 - Complex.normSq w) := by positivity
    rw [Complex.normSq_apply] at hn
    convert hn using 1
    ring
  let H := F ∘ ψ
  have hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) := by
    intro w hw
    have hw' := mem_ball_zero_iff.mp hw
    apply (hf _ (hψ hw')).comp
    change AnalyticAt ℂ (fun w : ℂ => (a : ℂ) * (1 + w) / (1 - w)) w
    fun_prop (disch := exact hden hw')
  have hH0 : H 0 = 0 := by simpa [H, ψ] using hzero
  have hmaps : MapsTo H (ball 0 1) (closedBall (H 0) B) := by
    intro w hw
    rw [hH0, mem_closedBall_zero_iff]
    exact hb _ (hψ (mem_ball_zero_iff.mp hw))
  refine ⟨fun z => dslope H 0 (factor a z), ?_, ?_, ?_⟩
  · intro z hz
    apply ((hH _ (mem_ball_zero_iff.mpr (factor_lt ha hz))).dslope 0).comp
    unfold factor
    fun_prop (disch := exact shift_ne ha hz.le)
  · intro z hz
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hH.differentiableOn hmaps
      (mem_ball_zero_iff.mpr (factor_lt ha hz))
  · intro z hz
    have he : ψ (factor a z) = z := by
      have hd := shift_ne ha hz.le
      have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
      have hd' : 1 - factor a z ≠ 0 := hden (factor_lt ha hz)
      apply (div_eq_iff hd').2
      change (a : ℂ) * (1 + factor a z) = z * (1 - factor a z)
      unfold factor
      field_simp
      ring
    have hh : H (factor a z) = F z := by show F (ψ (factor a z)) = F z; rw [he]
    simpa only [sub_zero, smul_eq_mul, hH0, hh] using
      (sub_smul_dslope H 0 (factor a z)).symm

private theorem finite_factors {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {t : ι → ℝ} (ht : ∀ i, 0 < t i) (hi : Injective t) {F : ℂ → ℂ} {B : ℝ}
    (hf : ∀ z, 0 < z.re → AnalyticAt ℂ F z) (hb : ∀ z, 0 < z.re → ‖F z‖ ≤ B)
    (hzero : ∀ i ∈ s, F (t i) = 0) (z : ℂ) (hz : 0 < z.re) :
    ‖F z‖ ≤ B * ∏ i ∈ s, ‖factor (t i) z‖ := by
  induction s using Finset.induction generalizing F with
  | empty => simpa using hb z hz
  | @insert i s his ih =>
    obtain ⟨G, hg, hgb, he⟩ := remove_factor (ht i) hf hb (hzero i (mem_insert_self _ _))
    have hgzero : ∀ j ∈ s, G (t j) = 0 := by
      intro j hj
      have hp : factor (t i) (t j) ≠ 0 := by
        unfold factor
        apply div_ne_zero
        · exact sub_ne_zero.mpr (fun h => (hi.ne (by aesop : j ≠ i)) (ofReal_injective h))
        · exact shift_ne (ht i) (by simpa using (ht j).le)
      have h := he (t j) (by simpa using ht j)
      rw [hzero j (mem_insert_of_mem hj)] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hp
    rw [he z hz, norm_mul, prod_insert his]
    calc
      _ ≤ ‖factor (t i) z‖ * (B * ∏ j ∈ s, ‖factor (t j) z‖) :=
        mul_le_mul_of_nonneg_left (ih hg hgb hgzero) (norm_nonneg _)
      _ = _ := by ring

private theorem factor_real (a x : ℝ) :
    ‖factor a (x : ℂ)‖ = |x - a| / |x + a| := by
  simp [factor, ← ofReal_sub, ← ofReal_add, Complex.norm_real]

private theorem factor_decay {a x : ℝ} (hx : 0 < x) (hxa : x < a) :
    ‖factor a (x : ℂ)‖ ≤ Real.exp (-(2 * x / (a + x))) := by
  rw [factor_real, abs_of_neg (sub_neg.mpr hxa), abs_of_pos (by linarith : 0 < x + a)]
  convert Real.add_one_le_exp (-(2 * x / (a + x))) using 1
  field_simp [show x + a ≠ 0 by linarith, show a + x ≠ 0 by linarith]
  ring

private theorem block_exists {t : ℕ → ℝ} (ht : ∀ j, 0 < t j)
    (hdiv : ¬ Summable (fun j => (t j)⁻¹)) (N : ℕ) {S η : ℝ}
    (hS : 0 < S) (hη : ∀ j ≥ N, (t j)⁻¹ ≤ η) :
    ∃ s : Finset ℕ, (∀ j ∈ s, N ≤ j) ∧ S ≤ ∑ j ∈ s, (t j)⁻¹ ∧
      (∑ j ∈ s, (t j)⁻¹) ≤ S + η := by
  classical
  let u : ℕ → ℝ := fun j => (t (j + N))⁻¹
  have hu : ∀ j, 0 ≤ u j := fun j => (inv_pos.mpr (ht _)).le
  have hd : ¬ Summable u := fun h => hdiv ((summable_nat_add_iff N).mp h)
  have he : ∃ n, S ≤ ∑ i ∈ range n, u i :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg hu).mp hd).eventually_ge_atTop S |>.exists
  let n := Nat.find he
  have hn : S ≤ ∑ i ∈ range n, u i := Nat.find_spec he
  have hnpos : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    simp [this] at hn
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
  have hprev : (∑ i ∈ range k, u i) < S := by
    exact lt_of_not_ge (Nat.find_min he (by omega))
  let e : ℕ ↪ ℕ := ⟨fun j => j + N, fun _ _ h => Nat.add_right_cancel h⟩
  refine ⟨(range n).map e, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    change N ≤ i + N
    omega
  · rw [Finset.sum_map]
    exact hn
  · rw [Finset.sum_map]
    change (∑ i ∈ range n, u i) ≤ S + η
    rw [hk, sum_range_succ]
    exact add_le_add hprev.le (hη (k + N) (by omega))

private theorem product_decay {t : ℕ → ℝ} (s : Finset ℕ) {x S T A : ℝ}
    (hx : 0 < x) (hT : x < T) (ht : ∀ j ∈ s, T ≤ t j)
    (hS : S ≤ ∑ j ∈ s, (t j)⁻¹) (hA : A ≤ (2 * T / (T + x)) * S) :
    ∏ j ∈ s, ‖factor (t j) (x : ℂ)‖ ≤ Real.exp (-A * x) := by
  have hTp : 0 < T := hx.trans hT
  have hcoef : 0 ≤ 2 * T / (T + x) := by positivity
  have hterm : ∀ j ∈ s, (2 * T / (T + x)) * (t j)⁻¹ * x ≤
      2 * x / (t j + x) := by
    intro j hj
    have hp := hTp.trans_le (ht j hj)
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (show 0 < t j + x by positivity)).2
    apply (mul_le_mul_iff_left₀ (show 0 < (T + x) * t j by positivity)).mp
    calc
        (2 * T / (T + x) * (1 / t j) * x * (t j + x)) * ((T + x) * t j)
            = 2 * T * x * (t j + x) := by field_simp
        _ ≤ 2 * x * ((T + x) * t j) := by
          have := mul_le_mul_of_nonneg_right (ht j hj) hx.le
          nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * x by positivity)]
  calc
    _ ≤ ∏ j ∈ s, Real.exp (-(2 * x / (t j + x))) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj =>
        factor_decay hx (hT.trans_le (ht j hj))
    _ = Real.exp (∑ j ∈ s, -(2 * x / (t j + x))) := by rw [Real.exp_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := Finset.sum_le_sum hterm
      rw [← Finset.sum_mul, ← Finset.mul_sum] at h
      rw [Finset.sum_neg_distrib]
      have h' := (hA.trans (mul_le_mul_of_nonneg_left hS hcoef))
      linarith [mul_le_mul_of_nonneg_right h' hx.le]

private theorem wide_gap {t : ℕ → ℝ} {d : ℝ}
    (hs : ∀ j, d ≤ t (j + 1) - t j) {i j : ℕ} (h : i ≤ j) :
    d * ((j : ℝ) - i) ≤ t j - t i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    push_cast
    linarith [hs j]

private theorem thin {t : ℕ → ℝ} {δ D : ℝ} (hδ : 0 < δ)
    (ht : ∀ j, 0 < t j) (hm : StrictMono t) (htop : Tendsto t atTop atTop)
    (hdiv : ¬ Summable (fun j => (t j)⁻¹)) (hs : ∀ j, δ ≤ t (j+1)-t j) :
    ∃ m : ℕ, 0 < m ∧ StrictMono (fun j => t (m*j)) ∧
      Tendsto (fun j => t (m*j)) atTop atTop ∧
      (¬ Summable (fun j => (t (m*j))⁻¹)) ∧
      ∀ j, D ≤ t (m*(j+1)) - t (m*j) := by
  obtain ⟨m, hm'⟩ := exists_nat_gt (max 1 (D / δ))
  have hm0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by grind)
  have : NeZero m := ⟨hm0.ne'⟩
  have hms : StrictMono (fun j : ℕ => m*j) := fun i j hij => Nat.mul_lt_mul_of_pos_left hij hm0
  refine ⟨m, hm0, hm.comp hms, htop.comp hms.tendsto_atTop, ?_, ?_⟩
  · intro hsum
    have ha : Antitone (fun j => (t j)⁻¹) := fun i j hij =>
      inv_anti₀ (ht i) (hm.monotone hij)
    apply hdiv
    apply (summable_indicator_mod_iff ha (0 : ZMod m)).mp
    simpa using (summable_indicator_mod_iff_summable m 0 (fun j => (t j)⁻¹)).mpr
      (by simpa using hsum)
  · intro j
    have h := wide_gap hs (i := m*j) (j := m*(j+1)) (hms.monotone (by omega))
    push_cast at h
    have hh := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hm')
    nlinarith

private theorem sqrt_step (n : ℕ) :
    (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤
      2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
  have hp : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hm : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  rw [inv_eq_one_div, div_le_iff₀ hp]
  have hsq := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hsq' := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]

private theorem sqrt_sum (n : ℕ) :
    ∑ k ∈ range n, (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith [sqrt_step n]

private theorem log_bound {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hp := Real.sqrt_pos.mpr hu
  have hlog := Real.log_le_sub_one_of_pos hp
  have he : Real.log u = 2 * Real.log (Real.sqrt u) := by
    conv_lhs => rw [← Real.sq_sqrt hu.le]
    rw [pow_two, Real.log_mul hp.ne' hp.ne']
    ring
  linarith

-- On each side of a sample, spacing bounds the loss by a sum over index distances.
private theorem near_loss {t : ℕ → ℝ} {d L : ℝ} (hd : 0 < d) (hL : 1 ≤ L)
    (ht : ∀ j, 0 < t j) (hs : ∀ j, d ≤ t (j+1)-t j)
    (s : Finset ℕ) (i : ℕ) (hsi : i ∉ s) (hnear : ∀ j ∈ s, t j < L * t i) :
    ∑ j ∈ s, Real.log ((t i + t j) / |t i - t j|) ≤
      (8 * (L + 1) / d) * t i := by
  classical
  let x := t i
  let U := (L + 1) * x / d
  have hx : 0 < x := ht i
  have hU : 0 ≤ U := div_nonneg (mul_nonneg (by linarith) hx.le) hd.le
  let n := ⌊U⌋₊
  have hn : (n : ℝ) ≤ U := Nat.floor_le hU
  let gap := fun j : ℕ => (i-j) + (j-i)
  let e := fun j : ℕ => (decide (j < i), gap j - 1)
  have hg {j : ℕ} (hj : j ∈ s) : 0 < gap j ∧ d * (gap j : ℝ) ≤ |x - t j| := by
    have hji : j ≠ i := fun he => hsi (he ▸ hj)
    by_cases h : j < i
    · have he : gap j = i-j := by dsimp [gap]; omega
      have hl := wide_gap hs h.le
      rw [he, Nat.cast_sub h.le]
      exact ⟨by omega, hl.trans (le_abs_self _)⟩
    · have hj' : i ≤ j := by omega
      have he : gap j = j-i := by dsimp [gap]; omega
      have hl := wide_gap hs hj'
      rw [he, Nat.cast_sub hj', abs_sub_comm]
      exact ⟨by omega, hl.trans (le_abs_self _)⟩
  have hdif {j : ℕ} (hj : j ∈ s) : |x - t j| ≤ (L + 1) * x := by
    rw [abs_le]
    constructor <;> nlinarith [hnear j hj, ht j, mul_nonneg (show 0 ≤ L by linarith) hx.le]
  have he {j : ℕ} (hj : j ∈ s) : e j ∈ (univ : Finset Bool) ×ˢ range n := by
    have hg' : (gap j : ℝ) ≤ U := by
      apply (le_div_iff₀ hd).2
      linarith [(hg hj).2.trans (hdif hj)]
    have hgn : gap j ≤ n := Nat.le_floor hg'
    simp only [e, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    have := (hg hj).1
    omega
  have hinj : Set.InjOn e ↑s := by
    intro j hj k hk hjk
    have h₁ := congrArg Prod.fst hjk
    have h₂ := congrArg Prod.snd hjk
    have hj' := (hg (show j ∈ s from hj)).1
    have hk' := (hg (show k ∈ s from hk)).1
    simp only [e, decide_eq_decide] at h₁
    dsimp [e, gap] at h₂ hj' hk'
    omega
  let w : Bool × ℕ → ℝ := fun p =>
    2 * Real.sqrt U * (Real.sqrt ((p.2 : ℝ) + 1))⁻¹
  have hw (p : Bool × ℕ) : 0 ≤ w p := by dsimp [w]; positivity
  have hterm (j : ℕ) (hj : j ∈ s) :
      Real.log ((x + t j) / |x - t j|) ≤ w (e j) := by
    obtain ⟨hgpos, hgd⟩ := hg hj
    have hgp : 0 < (gap j : ℝ) := by exact_mod_cast hgpos
    have hdp : 0 < |x - t j| := lt_of_lt_of_le (by positivity) hgd
    have hrat : (x + t j) / |x - t j| ≤ U / (gap j : ℝ) := by
      calc
        _ ≤ ((L + 1) * x) / (d * (gap j : ℝ)) := by
          exact div_le_div₀ (by positivity) (by linarith [hnear j hj]) (by positivity) hgd
        _ = _ := by simp [U, div_div]
    have hgcast : ((gap j - 1 : ℕ) : ℝ) + 1 = (gap j : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    calc
      _ ≤ 2 * Real.sqrt ((x + t j) / |x - t j|) := log_bound (div_pos (add_pos hx (ht j)) hdp)
      _ ≤ 2 * Real.sqrt (U / (gap j : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrat) (by norm_num)
      _ = w (e j) := by
        dsimp [w, e]
        rw [hgcast, Real.sqrt_div hU, div_eq_mul_inv, mul_assoc]
  calc
    _ ≤ ∑ j ∈ s, w (e j) := Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ (univ : Finset Bool) ×ˢ range n, w p := by
      exact Finset.sum_le_sum_of_injOn e hinj (Finset.image_subset_iff.mpr fun _ hj => he hj)
        (fun _ _ => le_rfl) (fun p _ _ => hw p)
    _ ≤ 8 * U := by
      rw [Finset.sum_product]
      simp only [w, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_ofNat]
      have hprod := mul_le_mul_of_nonneg_left (sqrt_sum n)
        (show 0 ≤ 2 * Real.sqrt U by positivity)
      have hsqrt := Real.sqrt_le_sqrt hn
      have hmul := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg U)
      nlinarith [Real.sq_sqrt hU]
    _ = _ := by dsimp [U, x]; ring

private theorem loss_bound {t : ℕ → ℝ} {d L S : ℝ} (hd : 0 < d) (hL : 1 < L)
    (ht : ∀ j, 0 < t j) (hm : StrictMono t) (hs : ∀ j, d ≤ t (j+1)-t j)
    (s : Finset ℕ) (i : ℕ)
    (hS : (∑ j ∈ s, (t j)⁻¹) ≤ S) :
    (∏ j ∈ s.erase i, ‖factor (t j) (t i : ℂ)‖)⁻¹ ≤
      Real.exp ((8 * (L + 1) / d + (2 * L / (L - 1)) * S) * t i) := by
  classical
  let a := s.erase i
  let p := fun j => t j < L * t i
  let u := fun j => (t i + t j) / |t i - t j|
  have hu (j : ℕ) (hj : j ∈ a) : 0 < u j := by
    have hj' : j ≠ i := (Finset.mem_erase.mp hj).1
    exact div_pos (add_pos (ht i) (ht j)) (abs_pos.mpr (sub_ne_zero.mpr (hm.injective.ne hj'.symm)))
  have he (j : ℕ) (hj : j ∈ a) : ‖factor (t j) (t i : ℂ)‖ = (u j)⁻¹ := by
    rw [factor_real, abs_of_pos (add_pos (ht i) (ht j))]
    simp [u, inv_div]
  have hfar (j : ℕ) (hj : j ∈ a.filter fun j => ¬ p j) :
      Real.log (u j) ≤ (2 * L / (L - 1)) * t i * (t j)⁻¹ := by
    have hy : L * t i ≤ t j := le_of_not_gt (Finset.mem_filter.mp hj).2
    have hxy : t i < t j := by nlinarith [mul_pos (sub_pos.mpr hL) (ht i)]
    have hden : 0 < t j - t i := sub_pos.mpr hxy
    have hL₀ : 0 < L - 1 := sub_pos.mpr hL
    have hj₀ := ht j
    have hi₀ := ht i
    calc
      _ ≤ u j - 1 := Real.log_le_sub_one_of_pos (hu j (Finset.mem_filter.mp hj).1)
      _ = 2 * t i / (t j - t i) := by
        dsimp [u]
        rw [abs_of_neg (sub_neg.mpr hxy)]
        rw [neg_sub]
        field_simp [hden.ne']
        ring
      _ ≤ _ := by
        rw [inv_eq_one_div, div_mul_eq_mul_div, mul_one_div, div_div]
        rw [div_le_div_iff₀ hden (show 0 < (L - 1) * t j by positivity)]
        have hh := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2 * t i by positivity)
        nlinarith
  have hL₀ : 0 < L - 1 := sub_pos.mpr hL
  have hi₀ := ht i
  have hsumfar : ∑ j ∈ a.filter (fun j => ¬ p j), Real.log (u j) ≤
      (2 * L / (L - 1)) * t i * S := by
    calc
      _ ≤ ∑ j ∈ a.filter (fun j => ¬ p j), (2 * L / (L - 1)) * t i * (t j)⁻¹ :=
        Finset.sum_le_sum hfar
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hS
        · exact (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
        · exact fun j _ _ => (inv_pos.mpr (ht j)).le
  have hsumnear : ∑ j ∈ a.filter p, Real.log (u j) ≤ (8 * (L + 1) / d) * t i :=
    near_loss hd hL.le ht hs _ i (by simp [a]) (fun j hj => (Finset.mem_filter.mp hj).2)
  calc
    _ = Real.exp (∑ j ∈ a, Real.log (u j)) := by
      rw [Real.exp_sum]
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun j hj => by rw [he j hj, inv_inv, Real.exp_log (hu j hj)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.sum_filter_add_sum_filter_not a p]
      linarith [show (2 * L / (L - 1)) * t i * S = (2 * L / (L - 1)) * S * t i by ring]

private theorem interpolate {t : ℕ → ℝ} (ht : ∀ j, 0 < t j) (hm : StrictMono t)
    (s : Finset ℕ) {F : ℂ → ℂ} {B E : ℝ}
    (hf : ∀ z, 0 < z.re → AnalyticAt ℂ F z)
    (hb : ∀ z, 0 < z.re → ‖F z‖ ≤ B)
    (hE : ∑ i ∈ s, ‖F (t i)‖ * (∏ j ∈ s.erase i, ‖factor (t j) (t i : ℂ)‖)⁻¹ ≤ E)
    (z : ℂ) (hz : 0 < z.re) :
    ‖F z‖ ≤ E + (B + E) * ∏ j ∈ s, ‖factor (t j) z‖ := by
  classical
  let P := fun i z => ∏ j ∈ s.erase i, factor (t j) z
  let I := fun z => ∑ i ∈ s, (F (t i) / P i (t i)) * P i z
  have hP (i : ℕ) : P i (t i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    apply div_ne_zero
    · exact sub_ne_zero.mpr fun he => hji (hm.injective (ofReal_injective he)).symm
    · exact shift_ne (ht j) (by simpa using (ht i).le)
  have hI (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ I z := by
    apply Finset.analyticAt_fun_sum
    intro i _
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_prod
    intro j _
    unfold factor
    fun_prop (disch := exact shift_ne (ht j) hz.le)
  have hIs (i : ℕ) (hi : i ∈ s) : I (t i) = F (t i) := by
    dsimp [I]
    rw [Finset.sum_eq_single i]
    · exact div_mul_cancel₀ _ (hP i)
    · intro j _ hji
      have hz : P j (t i) = 0 := Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
        (by simp [factor])
      simp [hz]
    · exact fun hn => (hn hi).elim
  have hIb (z : ℂ) (hz : 0 < z.re) : ‖I z‖ ≤ E := by
    apply (norm_sum_le _ _).trans
    refine (Finset.sum_le_sum fun i hi => ?_).trans hE
    have hp : ‖P i z‖ ≤ 1 := by
      rw [show ‖P i z‖ = ∏ j ∈ s.erase i, ‖factor (t j) z‖ from norm_prod _ _]
      simpa using Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j (_ : j ∈ s.erase i) =>
        (factor_lt (ht j) hz).le)
    rw [norm_mul, norm_div, show ‖P i (t i)‖ = ∏ j ∈ s.erase i, ‖factor (t j) (t i : ℂ)‖
      from norm_prod _ _, div_eq_mul_inv]
    exact mul_le_of_le_one_right (by positivity) hp
  have hG := finite_factors s ht hm.injective (F := fun z => F z - I z)
    (fun z hz => (hf z hz).sub (hI z hz))
    (fun z hz => (norm_sub_le _ _).trans (add_le_add (hb z hz) (hIb z hz)))
    (fun i hi => sub_eq_zero.mpr (hIs i hi).symm) z hz
  calc
    ‖F z‖ = ‖I z + (F z - I z)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hIb z hz) hG)

private theorem late_threshold (t : ℕ → ℝ) (htop : Tendsto t atTop atTop)
    (N : ℕ) (T : ℝ) : ∃ n ≥ N, ∀ j ≥ n, T ≤ t j := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (htop.eventually_ge_atTop T)
  exact ⟨max n N, le_max_right _ _, fun j hj => hn j ((le_max_left _ _).trans hj)⟩

-- Late finite blocks have prescribed reciprocal mass and arbitrarily small interpolation error.
private theorem sample_decay {t : ℕ → ℝ} {F : ℂ → ℂ} {B K β d S η A γ L : ℝ}
    (ht : ∀ j, 0 < t j) (hm : StrictMono t) (htop : Tendsto t atTop atTop)
    (hdiv : ¬ Summable (fun j => (t j)⁻¹))
    (hf : ∀ z, 0 < z.re → AnalyticAt ℂ F z)
    (hb : ∀ z, 0 < z.re → ‖F z‖ ≤ B)
    (hd : 0 < d) (hL : 1 < L) (hs : ∀ j, d ≤ t (j+1)-t j)
    (hS : 0 < S) (hη : 0 < η) (hA : A < 2 * S) (hγ : 0 < γ)
    (hβ : (8 * (L + 1) / d + (2 * L / (L - 1)) * (S + η)) + γ ≤ β)
    (hK : 0 ≤ K) (N : ℕ)
    (hsmall : ∀ j ≥ N, ‖F (t j)‖ ≤ K * Real.exp (-β * t j)) :
    ∀ x : ℝ, 0 < x → ‖F (x : ℂ)‖ ≤ B * Real.exp (-A * x) := by
  intro x hx
  have hz : 0 < (x : ℂ).re := by simpa using hx
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb _ hz)
  apply le_of_forall_gt_imp_ge_of_dense
  intro v hv
  let ε := (v - B * Real.exp (-A * x)) / (1 + Real.exp (-A * x))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hexp : Tendsto (fun y : ℝ => y * Real.exp (-γ * y)) atTop (𝓝 0) := by
    simpa [Real.rpow_one, neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 γ hγ
  have htend : Tendsto (fun y : ℝ => K * (y * Real.exp (-γ * y))) atTop (𝓝 0) := by
    simpa using hexp.const_mul K
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp htend).2 _ (div_pos hε (by linarith : 0 < S + η)))
  let T := max (x + 1) (max T₀ (max η⁻¹ (max 0 (A * x / (2 * S - A)))))
  have hTx : x < T := (lt_add_of_pos_right x zero_lt_one).trans_le (le_max_left _ _)
  have hTp : 0 < T := hx.trans hTx
  have hT₁ : T₀ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT₂ : η⁻¹ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT₃ : A * x / (2 * S - A) ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hAT : A ≤ (2 * T / (T + x)) * S := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < T + x by positivity)]
    have hh := (div_le_iff₀ (sub_pos.mpr hA)).mp hT₃
    linarith
  obtain ⟨n, hn, hn'⟩ := late_threshold t htop N T
  obtain ⟨s, hsn, hmass, hmass'⟩ := block_exists ht hdiv n hS fun j hj => by
    have hh := inv_anti₀ (inv_pos.mpr hη) (hT₂.trans (hn' j hj))
    simpa using hh
  have hP := product_decay s hx hTx (fun j hj => hn' j (hsn j hj)) hmass hAT
  let q := 8 * (L + 1) / d + (2 * L / (L - 1)) * (S + η)
  have hE : ∑ i ∈ s, ‖F (t i)‖ * (∏ j ∈ s.erase i, ‖factor (t j) (t i : ℂ)‖)⁻¹ ≤ ε := by
    calc
      _ ≤ ∑ i ∈ s, (ε / (S + η)) * (t i)⁻¹ := by
        apply Finset.sum_le_sum
        intro i hi
        have hp := (hn' i (hsn i hi))
        calc
          _ ≤ (K * Real.exp (-β * t i)) * Real.exp (q * t i) :=
            mul_le_mul (hsmall i (hn.trans (hsn i hi))) (loss_bound hd hL ht hm hs s i hmass')
              (by positivity) (by positivity)
          _ ≤ K * Real.exp (-γ * t i) := by
            rw [mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hβ (ht i).le])) hK
          _ ≤ _ := by
            rw [← div_eq_mul_inv, le_div_iff₀ (ht i)]
            simpa [mul_assoc, mul_comm, mul_left_comm] using (hT₀ (t i) (hT₁.trans hp)).le
      _ ≤ ε := by
        rw [← Finset.mul_sum]
        calc
          _ ≤ (ε / (S + η)) * (S + η) := mul_le_mul_of_nonneg_left hmass' (by positivity)
          _ = ε := div_mul_cancel₀ _ (by positivity)
  have hh := interpolate ht hm s hf hb hE (x : ℂ) hz
  refine hh.trans ((add_le_add (le_refl ε) (mul_le_mul_of_nonneg_left hP (show 0 ≤ B + ε by positivity))).trans ?_)
  dsimp [ε]
  apply le_of_eq
  field_simp [show 1 + Real.exp (-A * x) ≠ 0 by positivity]
  ring

private theorem shift_lower {z : ℂ} (hz : 0 ≤ z.re) :
    1 ≤ ‖z + (1 : ℂ)‖ ∧ ‖z‖ ≤ ‖z + (1 : ℂ)‖ := by
  have h := shift_norm 1 z
  simp only [ofReal_one] at h
  have h₁ : (1 : ℝ) ^ 2 ≤ ‖z + (1 : ℂ)‖ ^ 2 := by
    nlinarith [sq_nonneg ‖z‖]
  have h₂ : ‖z‖ ^ 2 ≤ ‖z + (1 : ℂ)‖ ^ 2 := by nlinarith
  exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h₁,
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h₂⟩

private theorem normalized_bound {f : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C) {z : ℂ}
    (hz : 0 ≤ z.re) (h : ‖f z‖ ≤ C * (1 + ‖z‖)) :
    ‖f z / (z + 1)‖ ≤ 2 * C := by
  obtain ⟨h₁, h₂⟩ := shift_lower hz
  rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖z + (1 : ℂ)‖)]
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left h₁ hC, mul_le_mul_of_nonneg_left h₂ hC])

private theorem entire_zero_of_decay {f : ℂ → ℂ} {C c A : ℝ}
    (hf : Differentiable ℂ f) (hC : 0 < C) (hc : 0 ≤ c) (hA : c < A)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ C*(1+‖z‖)*Real.exp (c * max 0 (-z.re)))
    (hdecay : ∀ x : ℝ, 0 < x → ‖f (x : ℂ) / ((x : ℂ) + 1)‖ ≤
      (2 * C) * Real.exp (-A * x)) : ∀ z, f z = 0 := by
  let g := fun z : ℂ => Complex.exp ((A : ℂ) * z) * f z
  let H := fun z : ℂ => g z / (z + 1)
  have hgp : Differentiable ℂ g := by
    dsimp [g]
    fun_prop
  have hgn (z : ℂ) : ‖g z‖ = Real.exp (A * z.re) * ‖f z‖ := by
    simp [g, Complex.norm_exp, Complex.mul_re]
  have hright (z : ℂ) (hz : 0 ≤ z.re) : ‖f z‖ ≤ C * (1 + ‖z‖) := by
    simpa [max_eq_left (neg_nonpos.mpr hz)] using hgrowth z
  have hHn (z : ℂ) : ‖H z‖ = Real.exp (A * z.re) * ‖f z / (z + 1)‖ := by
    change ‖g z / (z + 1)‖ = _
    rw [norm_div, hgn, norm_div, mul_div_assoc]
  have hHoff : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ H z := by
    intro z hz
    exact (hgp z).div (differentiableAt_id.add_const _) (by simpa using shift_ne zero_lt_one hz)
  have hH : DiffContOnCl ℂ H {z | 0 < z.re} := by
    refine ⟨fun z hz => (hHoff z hz.le).differentiableWithinAt, ?_⟩
    intro z hz
    have hsub : {w : ℂ | 0 < w.re} ⊆ {w : ℂ | 0 ≤ w.re} := by
      intro w hw
      change (0 : ℝ) < w.re at hw
      change (0 : ℝ) ≤ w.re
      exact hw.le
    have hh := closure_minimal hsub (isClosed_le continuous_const Complex.continuous_re) hz
    exact (hHoff z hh).continuousAt.continuousWithinAt
  have hpos : 0 < A := hc.trans_lt hA
  have hbound : ∀ z : ℂ, 0 ≤ z.re → ‖H z‖ ≤ 2 * C := by
    intro z hz
    apply PhragmenLindelof.right_half_plane_of_bounded_on_real hH ?_ ?_ ?_ hz
    · refine ⟨1, by norm_num, A, IsBigO.of_bound (2 * C) ?_⟩
      refine eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_)
      rw [hHn]
      simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp (A * w.re) * (2 * C) :=
          mul_le_mul_of_nonneg_left (normalized_bound hC.le hw.le (hright w hw.le)) (by positivity)
        _ ≤ _ := by
          rw [mul_comm]
          gcongr
          exact (le_abs_self _).trans (abs_re_le_norm w)
    · refine ⟨2 * C, ?_⟩
      change ∀ᶠ x : ℝ in atTop, ‖H (x : ℂ)‖ ≤ 2 * C
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [hHn, ofReal_re]
      calc
        _ ≤ Real.exp (A * x) * ((2 * C) * Real.exp (-A * x)) :=
          mul_le_mul_of_nonneg_left (hdecay x hx) (by positivity)
        _ = 2 * C := by
          rw [mul_left_comm, ← Real.exp_add]
          simp
    · intro y
      have hy : ((y : ℂ) * I).re = 0 := by simp
      rw [hHn, hy, mul_zero, Real.exp_zero, one_mul]
      exact normalized_bound hC.le (by simp [hy]) (hright _ (by simp [hy]))
  have hleft (z : ℂ) (hz : z.re ≤ 0) :
      ‖g z‖ ≤ C * (1 + ‖z‖) * Real.exp ((A - c) * z.re) := by
    rw [hgn]
    calc
      _ ≤ Real.exp (A * z.re) * (C * (1 + ‖z‖) * Real.exp (c * -z.re)) :=
        mul_le_mul_of_nonneg_left (by simpa [max_eq_right (neg_nonneg.mpr hz)] using hgrowth z)
          (by positivity)
      _ = _ := by
        rw [← mul_assoc, mul_comm (Real.exp (A * z.re)), mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hglinear (z : ℂ) : ‖g z‖ ≤ (2 * C) * (1 + ‖z‖) := by
    by_cases hz : 0 ≤ z.re
    · have h := hbound z hz
      change ‖g z / (z+1)‖ ≤ _ at h
      have hp : 0 < ‖z + (1 : ℂ)‖ := by linarith [(shift_lower hz).1]
      rw [norm_div, div_le_iff₀ hp] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (by simpa [add_comm] using norm_add_le z (1 : ℂ)) (by positivity))
    · apply (hleft z (le_of_not_ge hz)).trans
      have he : Real.exp ((A - c) * z.re) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hA.le) (le_of_not_ge hz))
      calc
        _ ≤ C * (1 + ‖z‖) := mul_le_of_le_one_right (by positivity) he
        _ ≤ _ := by nlinarith [mul_nonneg hC.le (norm_nonneg z)]
  have hds : Differentiable ℂ (dslope g 0) := fun z =>
    ((hgp.analyticAt z).dslope 0).differentiableAt
  have hdsO : dslope g 0 =O[cocompact ℂ] (1 : ℂ → ℝ) := by
    rw [← Metric.cobounded_eq_cocompact]
    apply IsBigO.of_bound (6 * C)
    filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with z hz
    have hne : z ≠ 0 := by rintro rfl; norm_num at hz
    rw [dslope_of_ne _ hne, slope_def_module, norm_smul, sub_zero, norm_inv]
    simp only [Pi.one_apply, norm_one, mul_one]
    rw [← div_eq_inv_mul, div_le_iff₀ (norm_pos_iff.mpr hne)]
    have h0 := hglinear 0
    simp at h0
    exact (norm_sub_le (g z) (g 0)).trans (by
      nlinarith [hglinear z, mul_le_mul_of_nonneg_left hz hC.le])
  let k := dslope g 0 0
  have hgform (z : ℂ) : g z = z * k + g 0 := by
    have h := sub_smul_dslope g 0 z
    rw [sub_zero, smul_eq_mul, hds.isConst_of_isBigO_one hdsO z 0] at h
    exact (eq_add_of_sub_eq h.symm)
  have hgzero : Tendsto (fun x : ℝ => ‖g ((-x : ℝ) : ℂ)‖) atTop (𝓝 0) := by
    have hlim₁ : Tendsto (fun x : ℝ => Real.exp (-((A - c) * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr hA)).mpr (tendsto_id (α := ℝ)))
    have hlim₂ : Tendsto (fun x : ℝ => x * Real.exp (-((A - c) * x))) atTop (𝓝 0) := by
      simpa only [Real.rpow_one, neg_mul] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (A - c) (sub_pos.mpr hA))
    have hlim : Tendsto (fun x : ℝ => C * (1 + x) * Real.exp (-((A - c) * x))) atTop (𝓝 0) := by
      simpa only [zero_add, mul_zero, add_mul, one_mul, mul_assoc] using
        (hlim₁.add hlim₂).const_mul C
    refine squeeze_zero' (Eventually.of_forall (fun x => norm_nonneg _)) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa [ofReal_re, Complex.norm_real, abs_of_nonneg hx, mul_neg] using
      hleft ((-x : ℝ) : ℂ) (by simpa using neg_nonpos.mpr hx)
  have hk : k = 0 := by
    by_contra hk
    have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk
    obtain ⟨x, hx, hb⟩ := ((eventually_gt_atTop ((1 + ‖g 0‖) / ‖k‖)).and
      ((tendsto_order.mp hgzero).2 1 zero_lt_one)).exists
    have hx₀ : 0 ≤ x := (div_nonneg (by positivity) hkn.le).trans hx.le
    have ht := norm_sub_le (g ((-x : ℝ) : ℂ)) (g 0)
    rw [show g ((-x : ℝ) : ℂ) - g 0 = ((-x : ℝ) : ℂ) * k by rw [hgform, add_sub_cancel_right],
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hx₀] at ht
    linarith [(div_lt_iff₀ hkn).mp hx]
  have hconst : ∀ z, g z = g 0 := by intro z; simp [hgform z, hk]
  have h0 : ‖g 0‖ = 0 := tendsto_nhds_unique (by simpa only [hconst] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => ‖g 0‖) atTop (𝓝 ‖g 0‖))) hgzero
  intro z
  have hh : g z = 0 := (hconst z).trans (norm_eq_zero.mp h0)
  exact (mul_eq_zero.mp hh).resolve_left (Complex.exp_ne_zero _)

private theorem decay_parameters {c β : ℝ} (hc : 0 ≤ c) (hβ : c < β) :
    ∃ e A S L η d : ℝ, 0 < e ∧ c < A ∧ 0 < S ∧ 1 < L ∧ 0 < η ∧ 0 < d ∧
      A < 2 * S ∧ 8 * (L + 1) / d + (2 * L / (L - 1)) * (S + η) + e ≤ β := by
  let e := (β - c) / 8
  let A := c + e
  let S := (c + 2 * e) / 2
  let L := 1 + 2 * S / e
  let q := 2 * L / (L - 1)
  let η := e / q
  let d := 8 * (L + 1) / e
  have he : 0 < e := by dsimp [e]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hL : 1 < L := by dsimp [L]; linarith [show 0 < 2 * S / e by positivity]
  have hq : 0 < q := by dsimp [q]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hA : c < A := by dsimp [A]; linarith
  have hAS : A < 2 * S := by dsimp [A, S]; linarith
  have hd' : 8 * (L + 1) / d = e := by dsimp [d]; field_simp
  have hqS : q * S = 2 * S + e := by
    dsimp [q]
    have hden : L - 1 ≠ 0 := (sub_pos.mpr hL).ne'
    field_simp
    dsimp [L]
    field_simp
    ring
  have hqη : q * η = e := by dsimp [η]; field_simp
  have hcoef : 8 * (L + 1) / d + (2 * L / (L - 1)) * (S + η) + e ≤ β := by
    change 8 * (L + 1) / d + q * (S + η) + e ≤ β
    rw [hd', mul_add, hqS, hqη]
    dsimp [S, e]
    linarith
  exact ⟨e, A, S, L, η, d, he, hA, hS, hL, hη, hd, hAS, hcoef⟩

private theorem approximate_zero {f : ℂ → ℂ} {C c : ℝ} {t : ℕ → ℝ}
    (hf : Differentiable ℂ f) (hC : 0 < C) (hc : 0 ≤ c)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ C*(1+‖z‖)*Real.exp (c * max 0 (-z.re)))
    (ht : ∀ j, 0 < t j) (hm : StrictMono t) (htop : Tendsto t atTop atTop)
    (hdiv : ¬ Summable (fun j => (t j)⁻¹))
    (δ β K : ℝ) (hδ : 0 < δ) (hβ : c < β) (hK : 0 ≤ K)
    (hspace : ∀ j, δ ≤ t (j+1)-t j)
    (hsmall : ∃ N : ℕ, ∀ j ≥ N, ‖f (t j : ℂ)‖ ≤ K * Real.exp (-β * t j)) :
    ∀ z, f z = 0 := by
  let F := fun z : ℂ => f z / (z + 1)
  have hF (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ F z :=
    (hf.analyticAt z).div (analyticAt_id.add analyticAt_const)
      (by simpa using shift_ne zero_lt_one hz.le)
  have hFB (z : ℂ) (hz : 0 < z.re) : ‖F z‖ ≤ 2 * C :=
    normalized_bound hC.le hz.le (by simpa [max_eq_left (neg_nonpos.mpr hz.le)] using hgrowth z)
  obtain ⟨e, A, S, L, η, d, he, hA, hS, hL, hη, hd, hAS, hcoef⟩ :=
    decay_parameters hc hβ
  obtain ⟨m, hm₀, hm', htop', hdiv', hs'⟩ := thin (D := d) hδ ht hm htop hdiv hspace
  obtain ⟨N, hN⟩ := hsmall
  have hsmall' : ∀ j ≥ N, ‖F (t (m*j) : ℂ)‖ ≤ K * Real.exp (-β * t (m*j)) := by
    intro j hj
    have hnj : N ≤ m*j := hj.trans (Nat.le_mul_of_pos_left _ hm₀)
    have hp : 0 ≤ ((t (m*j) : ℝ) : ℂ).re := by simpa using (ht (m*j)).le
    change ‖f (t (m*j) : ℂ) / ((t (m*j) : ℂ) + 1)‖ ≤ _
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) (shift_lower hp).1).trans (hN _ hnj)
  have hdec : ∀ x : ℝ, 0 < x → ‖F (x : ℂ)‖ ≤ 2 * C * Real.exp (-A * x) :=
    sample_decay (t := fun j => t (m*j)) (F := F) (B := 2*C) (K := K) (β := β)
      (d := d) (S := S) (η := η) (A := A) (γ := e) (L := L)
      (fun j => ht (m*j)) hm' htop' hdiv' hF hFB hd hL hs' hS hη hAS he hcoef hK N hsmall'
  exact entire_zero_of_decay hf hC hc hA hgrowth hdec

end SeparatedSampleProof
end Conjectures.Goldbach

open Conjectures.Goldbach.SeparatedSampleProof in
theorem Conjectures.Goldbach.FixedEvenRightHalfPlaneSeparatedSampleUniqueness : (by
  classical
  exact ∀ (f : ℂ → ℂ) (C c : ℝ) (t : ℕ → ℝ),
    Differentiable ℂ f → 0 < C → 0 ≤ c →
    (∀ z : ℂ, ‖f z‖ ≤ C*(1+‖z‖)*Real.exp (c * max 0 (-z.re))) →
    (∀ j, 0 < t j) → StrictMono t → Filter.Tendsto t Filter.atTop Filter.atTop →
    (¬ Summable (fun j => (t j)⁻¹)) →
    (((∀ j, f (t j : ℂ) = 0) → ∀ z, f z = 0) ∧
    (∀ (δ β K : ℝ), 0 < δ → c < β → 0 ≤ K →
      (∀ j, δ ≤ t (j+1)-t j) →
      (∃ j₀ : ℕ, ∀ j ≥ j₀, ‖f (t j : ℂ)‖ ≤ K*Real.exp (-β*t j)) →
      ∀ z, f z = 0))) := by
  intro f C c t hf hC hc hgrowth ht hm htop hdiv
  let F := fun z : ℂ => f z / (z + 1)
  have hF (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ F z :=
    (hf.analyticAt z).div (analyticAt_id.add analyticAt_const)
      (by simpa using shift_ne zero_lt_one hz.le)
  have hFB (z : ℂ) (hz : 0 < z.re) : ‖F z‖ ≤ 2 * C :=
    normalized_bound hC.le hz.le (by simpa [max_eq_left (neg_nonpos.mpr hz.le)] using hgrowth z)
  constructor
  · intro hzero
    apply entire_zero_of_decay hf hC hc (show c < c + 1 by linarith) hgrowth
    intro x hx
    let S := c + 1
    have hS : 0 < S := by dsimp [S]; linarith
    obtain ⟨n, _, hn⟩ := late_threshold t htop 0 (x+1)
    obtain ⟨s, hsn, hmass, _⟩ := block_exists ht hdiv n hS (η := (x+1)⁻¹) fun j hj =>
      inv_anti₀ (by positivity) (hn j hj)
    have hfactor := finite_factors s ht hm.injective hF hFB
      (fun j _ => by simp [F, hzero j]) (x : ℂ) (by simpa using hx)
    have hT : x < x + 1 := by linarith
    have hh : S ≤ 2 * (x + 1) / (x + 1 + x) * S := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < x + 1 + x)]
      nlinarith
    exact hfactor.trans (mul_le_mul_of_nonneg_left
      (product_decay s hx hT (fun j hj => hn j (hsn j hj)) hmass hh) (by positivity))
  · exact approximate_zero hf hC hc hgrowth ht hm htop hdiv
