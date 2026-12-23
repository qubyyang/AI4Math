import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

private lemma intervalIntegrable_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq ι] (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [DecidableEq ι] (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := intervalIntegrable_finset_sum' s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [hsum, intervalIntegral.integral_add h1 h2, Finset.sum_insert hi,
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_ite_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IntervalIntegrable (fun t => if a ≤ t then (1 : ℝ) else 0) MeasureTheory.volume 0 1 ∧
    (∫ t in (0:ℝ)..1, if a ≤ t then (1 : ℝ) else 0) = 1 - a := by
  have h_left_ae :
      (fun t => if a ≤ t then (1 : ℝ) else 0) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc 0 a)]
        (fun _ => (0 : ℝ)) := by
    rw [Set.uIoc_of_le ha0]
    have hmem : ∀ᵐ t ∂MeasureTheory.volume, t ≠ a := by
      simp [MeasureTheory.ae_iff]
    filter_upwards [MeasureTheory.ae_restrict_of_ae hmem, MeasureTheory.ae_restrict_mem measurableSet_Ioc]
      with t hne ht
    have hlt : ¬ a ≤ t := not_le.mpr (lt_of_le_of_ne ht.2 hne)
    simp [hlt]
  have h_left_int :
      IntervalIntegrable (fun t => if a ≤ t then (1 : ℝ) else 0) MeasureTheory.volume 0 a :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae h_left_ae.symm
  have h_left_eq : (∫ t in (0:ℝ)..a, if a ≤ t then (1 : ℝ) else 0) = 0 := by
    rw [intervalIntegral.integral_congr_ae_restrict h_left_ae, intervalIntegral.integral_zero]
  have h_right_eqOn :
      Set.EqOn (fun t => if a ≤ t then (1 : ℝ) else 0) (fun _ => (1 : ℝ)) (Set.uIoc a 1) := by
    rw [Set.uIoc_of_le ha1]
    intro t ht
    simp [le_of_lt ht.1]
  have h_right_int :
      IntervalIntegrable (fun t => if a ≤ t then (1 : ℝ) else 0) MeasureTheory.volume a 1 :=
    (intervalIntegrable_const (c := (1 : ℝ))).congr h_right_eqOn.symm
  have h_right_eq : (∫ t in a..1, if a ≤ t then (1 : ℝ) else 0) = 1 - a := by
    rw [intervalIntegral.integral_congr_ae (by
          filter_upwards with t ht
          exact h_right_eqOn ht),
        intervalIntegral.integral_const]
    simp
  refine ⟨h_left_int.trans h_right_int, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h_left_int h_right_int,
      h_left_eq, zero_add, h_right_eq]

private lemma star_dirichletChar_eq_inv {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {r : ℕ} (hr : r.Coprime N) :
    star (χ (r : ZMod N)) = χ (r : ZMod N)⁻¹ := by
  have hunit : IsUnit (r : ZMod N) := (ZMod.isUnit_iff_coprime r N).mpr hr
  have hnorm : ‖χ (r : ZMod N)‖ = 1 := by
    have hpow : (χ (r : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rcases hunit with ⟨u, hu⟩
      rw [← hu, ← map_pow]
      change χ (↑(u ^ Fintype.card (ZMod N)ˣ) : ZMod N) = 1
      rw [pow_card_eq_one, Units.val_one, map_one]
    have hne0 : Fintype.card (ZMod N)ˣ ≠ 0 := Fintype.card_ne_zero
    have hnp : ‖χ (r : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hne0).mp hnp
  have hne : χ (r : ZMod N) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hmul_star : χ (r : ZMod N) * star (χ (r : ZMod N)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hmul_inv : χ (r : ZMod N) * χ (r : ZMod N)⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ hunit, map_one]
  exact mul_left_cancel₀ hne (hmul_star.trans hmul_inv.symm)

theorem Conjectures.Goldbach.ExplorepEZeroHeightTransport : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let I := (Finset.range N).filter (fun m => 3*m > N ∧ 2*m < N ∧ m.Coprime N)
    let w := fun m : ℕ => (1 - (6*(m:ℝ)/(N:ℝ)-3)^2)^2
    let v := fun m : ℕ => if m.Prime then Real.log (m:ℝ) else 0
    let A := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v m : ℝ) : ℂ) * χ (m : ZMod N)
    let B := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v (N-m) : ℝ) : ℂ) * χ (m : ZMod N)
    let X := fun χ : DirichletCharacter ℂ N => (A χ * star (B χ)).re
    let M := ∑ χ ∈ O, X χ
    let g := fun χ : DirichletCharacter ℂ N => sInf (insert (1:ℝ) {t : ℝ | ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s = 0 ∧ t = |s.im| * Real.log (N:ℝ)})
    let L := fun t : ℝ => O.filter (fun χ => g χ ≤ t)
    let C := fun t : ℝ => ∑ χ ∈ L t, X χ
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p+q=N ∧ N < 3*p) →
    (∫ t in (0:ℝ)..1, (C t)^2) =
      -(1/2:ℝ) * ∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ * |g χ - g ψ|) := by
  classical
  intro N _hN hN8 _hEven O I w v A B X M g L C hnoGold
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ N)
  have hg_bounds : ∀ χ : DirichletCharacter ℂ N, 0 ≤ g χ ∧ g χ ≤ 1 := by
    intro χ
    set S : Set ℝ := insert (1 : ℝ) {t : ℝ | ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧
      DirichletCharacter.LFunction χ s = 0 ∧ t = |s.im| * Real.log (N : ℝ)}
    have hS_ne : S.Nonempty := Set.insert_nonempty _ _
    have hS_lb : ∀ t ∈ S, 0 ≤ t := by
      intro t ht
      rcases ht with rfl | ⟨s, _, _, _, rfl⟩
      · norm_num
      · exact mul_nonneg (abs_nonneg s.im) hlogN_nonneg
    have hS_bdd : BddBelow S := ⟨0, hS_lb⟩
    exact ⟨le_csInf hS_ne hS_lb, csInf_le hS_bdd (Set.mem_insert _ _)⟩
  have hM_zero : M = 0 := by
    have horth : ∀ m ∈ I, ∀ r ∈ I,
        ∑ χ ∈ O, χ (m : ZMod N) * star (χ (r : ZMod N)) =
          if r = m then (N.totient : ℂ) / 2 else 0 := by
      intro m hm r hr
      simp only [I, Finset.mem_filter, Finset.mem_range] at hm hr
      obtain ⟨hm_lt, hm_lo, hm_hi, _hm_cop⟩ := hm
      obtain ⟨hr_lt, hr_lo, hr_hi, hr_cop⟩ := hr
      have hunit_r : IsUnit (r : ZMod N) := (ZMod.isUnit_iff_coprime r N).mpr hr_cop
      have h2sum : (2 : ℂ) * ∑ χ ∈ O, χ (m : ZMod N) * star (χ (r : ZMod N)) =
          ∑ χ : DirichletCharacter ℂ N,
            (1 - χ (-1)) * (χ (m : ZMod N) * χ (r : ZMod N)⁻¹) := by
        rw [Finset.mul_sum]
        calc
          ∑ χ ∈ O, (2 : ℂ) * (χ (m : ZMod N) * star (χ (r : ZMod N)))
            = ∑ χ ∈ O, (1 - χ (-1)) * (χ (m : ZMod N) * χ (r : ZMod N)⁻¹) := by
                refine Finset.sum_congr rfl fun χ hχ => ?_
                have hodd : χ (-1) = -1 := (Finset.mem_filter.mp hχ).2
                rw [hodd, star_dirichletChar_eq_inv χ hr_cop]
                ring
          _ = ∑ χ : DirichletCharacter ℂ N,
                (1 - χ (-1)) * (χ (m : ZMod N) * χ (r : ZMod N)⁻¹) := by
                refine Finset.sum_subset (Finset.subset_univ O) fun χ _ hnot => ?_
                have hne : χ (-1) ≠ -1 := fun h => hnot (by
                  show χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun ψ => ψ (-1) = -1)
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ χ, h⟩)
                have hsq : (χ (-1))^2 = 1 := by
                  rw [sq, ← map_mul]; simp
                have heq1 : χ (-1) = 1 := by
                  have hfac : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination hsq
                  rcases mul_eq_zero.mp hfac with h1 | h2
                  · linear_combination h1
                  · exfalso; apply hne; linear_combination h2
                rw [heq1]; simp
      have hsplit :
          ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ (m : ZMod N) * χ (r : ZMod N)⁻¹) =
            (∑ χ : DirichletCharacter ℂ N, χ (r : ZMod N)⁻¹ * χ (m : ZMod N)) -
            (∑ χ : DirichletCharacter ℂ N, χ (r : ZMod N)⁻¹ * χ (-(m : ZMod N))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun χ _ => ?_
        have hneg : χ (-(m : ZMod N)) = χ (-1) * χ (m : ZMod N) := by
          rw [← map_mul]; simp
        rw [hneg]
        ring
      have h1 := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hunit_r (m : ZMod N)
      have h2 := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hunit_r (-(m : ZMod N))
      have hneq_neg : (r : ZMod N) ≠ -(m : ZMod N) := by
        intro hEq
        have hsum0 : ((r + m : ℕ) : ZMod N) = 0 := by
          push_cast; linear_combination hEq
        have hdvd : N ∣ r + m := (ZMod.natCast_eq_zero_iff (r + m) N).mp hsum0
        have hpos : 0 < r + m := by omega
        have hlt : r + m < N := by omega
        exact Nat.not_lt_of_ge (Nat.le_of_dvd hpos hdvd) hlt
      have heq_iff : (r : ZMod N) = (m : ZMod N) ↔ r = m := by
        constructor
        · intro h
          have := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt hr_lt, ZMod.val_natCast_of_lt hm_lt] at this
        · rintro rfl; rfl
      rw [hsplit, h1, h2, ite_eq_right hneq_neg, sub_zero] at h2sum
      by_cases hrm : r = m
      · have hrm' : (r : ZMod N) = (m : ZMod N) := heq_iff.mpr hrm
        rw [ite_eq_left hrm'] at h2sum
        rw [ite_eq_left hrm]
        linear_combination h2sum / 2
      · have hrm' : (r : ZMod N) ≠ (m : ZMod N) := fun h => hrm (heq_iff.mp h)
        rw [ite_eq_right hrm'] at h2sum
        rw [ite_eq_right hrm]
        linear_combination h2sum / 2
    have hsum_complex : ∑ χ ∈ O, A χ * star (B χ) = 0 := by
      have hexp : ∑ χ ∈ O, A χ * star (B χ) =
          ∑ m ∈ I, ∑ r ∈ I,
            ((w m * v m * (w r * v (N - r)) : ℝ) : ℂ) *
              ∑ χ ∈ O, χ (m : ZMod N) * star (χ (r : ZMod N)) := by
        calc
          ∑ χ ∈ O, A χ * star (B χ)
            = ∑ χ ∈ O, ∑ m ∈ I, ∑ r ∈ I,
                ((w m * v m * (w r * v (N - r)) : ℝ) : ℂ) *
                  (χ (m : ZMod N) * star (χ (r : ZMod N))) := by
                refine Finset.sum_congr rfl fun χ _ => ?_
                simp only [A, B, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal,
                  Finset.sum_mul]
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                push_cast; ring
          _ = ∑ m ∈ I, ∑ χ ∈ O, ∑ r ∈ I,
                ((w m * v m * (w r * v (N - r)) : ℝ) : ℂ) *
                  (χ (m : ZMod N) * star (χ (r : ZMod N))) := Finset.sum_comm
          _ = ∑ m ∈ I, ∑ r ∈ I, ∑ χ ∈ O,
                ((w m * v m * (w r * v (N - r)) : ℝ) : ℂ) *
                  (χ (m : ZMod N) * star (χ (r : ZMod N))) := by
                refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = ∑ m ∈ I, ∑ r ∈ I,
                ((w m * v m * (w r * v (N - r)) : ℝ) : ℂ) *
                  ∑ χ ∈ O, χ (m : ZMod N) * star (χ (r : ZMod N)) := by
                refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]
      rw [hexp]
      refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun r hr => ?_
      rw [horth m hm r hr]
      split_ifs with hrm
      · subst hrm
        have hvv : v r * v (N - r) = 0 := by
          by_contra hne
          have hvr : v r ≠ 0 := left_ne_zero_of_mul hne
          have hvNr : v (N - r) ≠ 0 := right_ne_zero_of_mul hne
          have hpr : r.Prime := by
            by_contra hp; simp [v, hp] at hvr
          have hpNr : (N - r).Prime := by
            by_contra hp; simp [v, hp] at hvNr
          simp only [I, Finset.mem_filter, Finset.mem_range] at hr
          exact hnoGold ⟨r, N - r, hpr, hpNr, by omega, by omega, by omega⟩
        have hzero : w r * v r * (w r * v (N - r)) = 0 := by
          calc
            w r * v r * (w r * v (N - r)) = (w r)^2 * (v r * v (N - r)) := by ring
            _ = 0 := by rw [hvv, mul_zero]
        rw [hzero]; simp
      · simp
    calc
      M = (∑ χ ∈ O, A χ * star (B χ)).re := by
            simp only [M, X, Complex.re_sum]
      _ = 0 := by rw [hsum_complex, Complex.zero_re]
  have hC_sq_eq : ∀ t : ℝ, (C t)^2 =
      ∑ χ ∈ O, ∑ ψ ∈ O, (X χ * X ψ) * (if max (g χ) (g ψ) ≤ t then (1 : ℝ) else 0) := by
    intro t
    have hC_eq : C t = ∑ χ ∈ O, X χ * (if g χ ≤ t then (1 : ℝ) else 0) := by
      simp only [C, L, Finset.sum_filter]
      refine Finset.sum_congr rfl fun χ _ => ?_
      split_ifs <;> simp
    rw [sq, hC_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    by_cases h1 : g χ ≤ t <;> by_cases h2 : g ψ ≤ t <;> simp [h1, h2, max_le_iff]
  have hmax_info : ∀ χ ψ : DirichletCharacter ℂ N,
      IntervalIntegrable (fun t => if max (g χ) (g ψ) ≤ t then (1 : ℝ) else 0)
        MeasureTheory.volume 0 1 ∧
      (∫ t in (0:ℝ)..1, if max (g χ) (g ψ) ≤ t then (1 : ℝ) else 0) = 1 - max (g χ) (g ψ) :=
    fun χ ψ => integral_ite_le_one
      (le_trans (hg_bounds χ).1 (le_max_left _ _))
      (max_le (hg_bounds χ).2 (hg_bounds ψ).2)
  have hmax_id : ∀ a b : ℝ, 1 - max a b = 1 - a / 2 - b / 2 - (1 / 2) * |a - b| := by
    intro a b
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
    · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]; ring
  simp_rw [hC_sq_eq]
  rw [intervalIntegral_finset_sum' O fun χ _ =>
    intervalIntegrable_finset_sum' O fun ψ _ => (hmax_info χ ψ).1.const_mul (X χ * X ψ)]
  have hint_eq :
      ∑ χ ∈ O, ∫ t in (0:ℝ)..1, ∑ ψ ∈ O,
          (X χ * X ψ) * (if max (g χ) (g ψ) ≤ t then (1 : ℝ) else 0) =
        ∑ χ ∈ O, ∑ ψ ∈ O,
          (X χ * X ψ) * (1 - g χ / 2 - g ψ / 2 - (1 / 2) * |g χ - g ψ|) := by
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [intervalIntegral_finset_sum' O fun ψ _ => (hmax_info χ ψ).1.const_mul (X χ * X ψ)]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [intervalIntegral.integral_const_mul, (hmax_info χ ψ).2, hmax_id]
  rw [hint_eq]
  have hsum_X : ∑ χ ∈ O, X χ = 0 := hM_zero
  have hterm1 : ∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ = 0 := by
    have : ∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ = (∑ χ ∈ O, X χ) * (∑ ψ ∈ O, X ψ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => (Finset.mul_sum _ _ _).symm
    rw [this, hsum_X, zero_mul]
  have hterm2 : ∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ * (g χ / 2) = 0 := by
    have : ∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ * (g χ / 2) =
        (∑ χ ∈ O, X χ * (g χ / 2)) * (∑ ψ ∈ O, X ψ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => by ring
    rw [this, hsum_X, mul_zero]
  have hterm3 : ∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ * (g ψ / 2) = 0 := by
    have : ∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ * (g ψ / 2) =
        (∑ χ ∈ O, X χ) * (∑ ψ ∈ O, X ψ * (g ψ / 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => by ring
    rw [this, hsum_X, zero_mul]
  have hdecomp :
      ∑ χ ∈ O, ∑ ψ ∈ O,
          (X χ * X ψ) * (1 - g χ / 2 - g ψ / 2 - (1 / 2) * |g χ - g ψ|) =
        (∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ) -
        (∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ * (g χ / 2)) -
        (∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ * (g ψ / 2)) -
        (1 / 2 : ℝ) * ∑ χ ∈ O, ∑ ψ ∈ O, X χ * X ψ * |g χ - g ψ| := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun ψ _ => by ring
  rw [hdecomp, hterm1, hterm2, hterm3]
  ring
