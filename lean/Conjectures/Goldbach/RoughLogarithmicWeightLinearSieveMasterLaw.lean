import Mathlib

private theorem sieveLogUpper {N u : ℝ} {m : ℕ}
    (hN : 1 < N)
    (hsum : (∑ p ∈ m.primeFactors, Real.log (p : ℝ)) ≤ Real.log N)
    (k : ℕ) (a : ℝ) (ha : 0 ≤ a) (hka : (k : ℝ) * a = 2 / u)
    (hc : k + 1 ≤ m.primeFactors.card)
    (hlo : ∀ p ∈ m.primeFactors, N ^ a ≤ (p : ℝ)) :
    ∀ p ∈ m.primeFactors, (p : ℝ) ≤ N ^ (1 - 2 / u) := by
  intro p hp
  have hN0 : 0 < N := by linarith
  have hp0 : 0 < (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hk : k ≤ (m.primeFactors.erase p).card := by
    rw [Finset.card_erase_of_mem hp]
    omega
  have hrest : (2 / u) * Real.log N ≤
      ∑ q ∈ m.primeFactors.erase p, Real.log (q : ℝ) := by
    calc
      _ = (k : ℝ) * (a * Real.log N) := by rw [← mul_assoc, hka]
      _ ≤ ((m.primeFactors.erase p).card : ℝ) * (a * Real.log N) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
          (mul_nonneg ha (Real.log_nonneg hN.le))
      _ = ∑ _q ∈ m.primeFactors.erase p, a * Real.log N := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [← Real.log_rpow hN0]
        exact Real.log_le_log (Real.rpow_pos_of_pos hN0 _) (hlo q (Finset.mem_of_mem_erase hq))
  rw [← Finset.add_sum_erase _ _ hp] at hsum
  apply (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hN0 _)).mp
  rw [Real.log_rpow hN0]
  linarith only [hsum, hrest]

private theorem sieveShiftIntegral (p P : ℝ → ℝ) (hP : Continuous P)
    (hd : ∀ s : ℝ, 2 ≤ s → HasDerivAt p (P (s - 1) / (s - 1)) s)
    (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ s in a..b, P s / s) = p (b + 1) - p (a + 1) := by
  have hmin : ∀ x ∈ Set.uIcc a b, 1 ≤ x := by
    rw [Set.uIcc_of_le hab]
    exact fun _ hx => ha.trans hx.1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => p (s + 1)) ?_ ?_
  · intro x hx
    have h := hd (x + 1) (by linarith [hmin x hx])
    simpa only [Function.comp_def, add_sub_cancel_right, mul_one] using
      h.comp x ((hasDerivAt_id' x).add_const 1)
  · exact (hP.continuousOn.div₀ continuousOn_id
      (fun x hx => show x ≠ 0 by linarith [hmin x hx])).intervalIntegrable

private theorem sieveClosedIntegral (p P : ℝ → ℝ) (hP : Continuous P)
    (hp : p 2 = 0) (hbase : ∀ s ∈ Set.Icc (1 : ℝ) 3, P s = 2)
    (hd : ∀ s : ℝ, 2 ≤ s → HasDerivAt p (P (s - 1) / (s - 1)) s)
    (θ u : ℝ) (hθ : 2 / 3 < θ) (hθ1 : θ ≤ 1) (hu : 3 ≤ u)
    (hsmall : (1 - θ) * u ≤ 1) :
    (2 / θ) * p (θ * u) - 2 * ∫ t in (1 / u)..(1 - 2 / u), P (u * (θ - t)) / (θ - t) =
      (2 * (1 - θ) / θ) * p (θ * u) + 4 * Real.log (2 - (1 - θ) * u) := by
  have hu0 : 0 < u := by linarith
  have hθ0 : 0 < θ := by linarith
  let d := 2 - (1 - θ) * u
  have hd1 : 1 ≤ d := by dsimp [d]; linarith
  have hd2 : d ≤ 2 := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hθ1) hu0.le)
  have hdb : d ≤ θ * u - 1 := by dsimp [d]; linarith
  have hinit : p (d + 1) = 2 * Real.log d := by
    calc
      _ = ∫ s in (1 : ℝ)..d, P s / s := by
        rw [sieveShiftIntegral p P hP hd 1 d le_rfl hd1, one_add_one_eq_two, hp, sub_zero]
      _ = ∫ s in (1 : ℝ)..d, 2 * (1 / s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le hd1] at hs
        change P s / s = 2 * (1 / s)
        rw [hbase s ⟨hs.1, by linarith [hs.2]⟩]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          integral_one_div_of_pos zero_lt_one (show 0 < d by linarith), div_one]
  have hchange : (∫ t in (1 / u)..(1 - 2 / u), P (u * (θ - t)) / (θ - t)) =
      p (θ * u) - 2 * Real.log d := by
    calc
      _ = ∫ t in (1 / u)..(1 - 2 / u), u * (P (θ * u - u * t) / (θ * u - u * t)) := by
        apply intervalIntegral.integral_congr
        intro t _
        change P (u * (θ - t)) / (θ - t) =
          u * (P (θ * u - u * t) / (θ * u - u * t))
        rw [show θ * u - u * t = u * (θ - t) by ring, ← mul_div_assoc,
          mul_div_mul_left _ _ hu0.ne']
      _ = ∫ s in (θ * u - u * (1 - 2 / u))..(θ * u - u * (1 / u)), P s / s := by
        rw [intervalIntegral.integral_const_mul]
        exact intervalIntegral.mul_integral_comp_sub_mul (f := fun s => P s / s) u (θ * u)
      _ = _ := by
        rw [show θ * u - u * (1 - 2 / u) = d by dsimp [d]; field_simp <;> ring,
          show θ * u - u * (1 / u) = θ * u - 1 by field_simp <;> ring,
          sieveShiftIntegral p P hP hd d (θ * u - 1) hd1 hdb, sub_add_cancel, hinit]
  rw [hchange]
  change (2 / θ) * p (θ * u) - 2 * (p (θ * u) - 2 * Real.log d) =
    (2 * (1 - θ) / θ) * p (θ * u) + 4 * Real.log d
  field_simp
  ring

private theorem sieveFractionIntegral (θ a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < θ) :
    4 * (∫ t in a..b, (1 - t) / (t * (θ - t))) =
      (4 / θ) * Real.log (b / a) +
        (4 * (1 - θ) / θ) * Real.log ((θ - a) / (θ - b)) := by
  have hb0 := ha.trans_le hab
  have hθ := hb0.trans hb
  have hpos : ∀ x ∈ Set.uIcc a b, 0 < x ∧ 0 < θ - x := by
    rw [Set.uIcc_of_le hab]
    exact fun x hx => ⟨ha.trans_le hx.1, sub_pos.mpr (hx.2.trans_lt hb)⟩
  let F := fun x : ℝ => (1 / θ) * Real.log x - ((1 - θ) / θ) * Real.log (θ - x)
  have hder : ∀ x ∈ Set.uIcc a b, HasDerivAt F ((1 - x) / (x * (θ - x))) x := by
    intro x hx
    obtain ⟨hx0, htx⟩ := hpos x hx
    have hlog := ((hasDerivAt_id' x).const_sub θ).log htx.ne'
    refine (((Real.hasDerivAt_log hx0.ne').const_mul (1 / θ)).sub
      (hlog.const_mul ((1 - θ) / θ))).congr_deriv ?_
    field_simp
    ring
  have hcont : ContinuousOn (fun x => (1 - x) / (x * (θ - x))) (Set.uIcc a b) := by
    refine ContinuousOn.div₀ (by fun_prop) (by fun_prop) ?_
    exact fun x hx => (mul_pos (hpos x hx).1 (hpos x hx).2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable,
    Real.log_div hb0.ne' ha.ne',
    Real.log_div (sub_pos.mpr (hab.trans_lt hb)).ne' (sub_pos.mpr hb).ne']
  dsimp [F]
  ring

theorem Conjectures.Goldbach.RoughLogarithmicWeightLinearSieveMasterLaw : (by
  classical
  let Wlog (N u : ℝ) (m : ℕ) : ℝ :=
    1 - ∑ p ∈ m.primeFactors.filter (fun p => N ^ (1 / u) ≤ (p : ℝ) ∧ (p : ℝ) ≤ N ^ (1 - 2 / u)),
      Real.log (p : ℝ) / Real.log (N / 2)
  exact
    (∀ (N u : ℝ) (m : ℕ),
      16 ≤ N → 4 ≤ u → Squarefree m → N / 2 ≤ (m : ℝ) → (m : ℝ) ≤ N →
      (∀ p ∈ m.primeFactors, N ^ (1 / u) ≤ (p : ℝ)) →
      (3 ≤ m.primeFactors.card →
        (∀ p ∈ m.primeFactors, (p : ℝ) ≤ N ^ (1 - 2 / u)) ∧ Wlog N u m ≤ 0) ∧
      (m.primeFactors.card = 2 → (∀ p ∈ m.primeFactors, N ^ (2 / u) ≤ (p : ℝ)) →
        (∀ p ∈ m.primeFactors, (p : ℝ) ≤ N ^ (1 - 2 / u)) ∧ Wlog N u m ≤ 0) ∧
      (∀ r q : ℕ, Nat.Prime r → Nat.Prime q → r < q → m = r * q → (r : ℝ) < N ^ (2 / u) →
        Wlog N u m ≤ 1 - Real.log (r : ℝ) / Real.log (N / 2) ∧
        (N ^ (1 - 2 / u) < (q : ℝ) → Wlog N u m = 1 - Real.log (r : ℝ) / Real.log (N / 2)))) ∧
    (∀ (pNorm PNorm : ℝ → ℝ),
      Continuous pNorm → Continuous PNorm → pNorm 2 = 0 →
      (∀ s ∈ Set.Icc (1 : ℝ) 3, PNorm s = 2) →
      (∀ s : ℝ, 2 ≤ s → HasDerivAt pNorm (PNorm (s - 1) / (s - 1)) s) →
      (∀ v : ℝ, 2 ≤ v → ∫ s in (1 : ℝ)..(v - 1), PNorm s / s = pNorm v) ∧
      (∀ θ u : ℝ, (2 : ℝ) / 3 < θ → θ ≤ 1 → 3 ≤ u → 2 < θ * u → (1 - θ) * u ≤ 1 →
        (2 / θ) * pNorm (θ * u) - 2 * ∫ t in (1 / u)..(1 - 2 / u), PNorm (u * (θ - t)) / (θ - t) =
          (2 * (1 - θ) / θ) * pNorm (θ * u) + 4 * Real.log (2 - (1 - θ) * u)) ∧
      (∀ u : ℝ, 3 ≤ u →
        2 * pNorm u - 2 * ∫ t in (1 / u)..(1 - 2 / u), PNorm (u * (1 - t)) / (1 - t) = 4 * Real.log 2)) ∧
    (∀ θ u t0 : ℝ, (2 : ℝ) / 3 < θ → θ ≤ 1 → 3 ≤ u → 2 < θ * u → (1 - θ) * u ≤ 1 →
      1 / u < t0 → t0 < 2 / u →
      4 * ∫ t in t0..(2 / u), (1 - t) / (t * (θ - t)) =
        (4 / θ) * Real.log (2 / (u * t0)) +
          (4 * (1 - θ) / θ) * Real.log ((θ - t0) / (θ - 2 / u))) ∧
    (∀ u t0 : ℝ, 3 ≤ u → 1 / u < t0 → t0 < 2 / u →
      4 * Real.log 2 - 4 * ∫ t in t0..(2 / u), (1 - t) / (t * (1 - t)) = 4 * Real.log (u * t0) ∧
      0 < 4 * Real.log (u * t0) ∧
      4 * ∫ t in (1 / u)..t0, (1 - t) / (t * (1 - t)) = 4 * Real.log (u * t0)) ∧
    (∀ c : ℝ, 0 < c → 4 * Real.log 2 - 2 * (2 - c) * Real.log 2 = 2 * c * Real.log 2 ∧ 0 < 2 * c * Real.log 2)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N u m hN hu hsq hlow hhigh hrough
    have hN1 : 1 < N := by linarith
    have hu0 : 0 < u := by linarith
    have hden : 0 < Real.log (N / 2) := Real.log_pos (by linarith)
    have hprod : (∏ p ∈ m.primeFactors, (p : ℝ)) = (m : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    have hlogs : (∑ p ∈ m.primeFactors, Real.log (p : ℝ)) = Real.log (m : ℝ) := by
      rw [← Real.log_prod, hprod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hsum : (∑ p ∈ m.primeFactors, Real.log (p : ℝ)) ≤ Real.log N := by
      rw [hlogs]
      exact Real.log_le_log (by linarith) hhigh
    let S : Finset ℕ := m.primeFactors.filter (fun p : ℕ =>
      N ^ (1 / u) ≤ (p : ℝ) ∧ (p : ℝ) ≤ N ^ (1 - 2 / u))
    let T : Finset ℝ := (m.primeFactors >>= fun p => pure (p : ℝ)).filter
      (fun x : ℝ => N ^ (1 / u) ≤ x ∧ x ≤ N ^ (1 - 2 / u))
    have hcast : (m.primeFactors >>= fun p => pure (p : ℝ)) =
        m.primeFactors.image (fun p : ℕ => (p : ℝ)) := by
      ext x
      simp only [Finset.bind_def, Finset.pure_def, Finset.mem_sup, Finset.mem_singleton,
        Finset.mem_image, eq_comm]
    have hw : 1 - (∑ x ∈ T, Real.log x / Real.log (N / 2)) =
        1 - (∑ p ∈ S, Real.log (p : ℝ) / Real.log (N / 2)) := by
      have hT : T = S.image (fun p : ℕ => (p : ℝ)) := by
        unfold T
        rw [hcast, Finset.filter_image]
      rw [hT, Finset.sum_image Nat.cast_injective.injOn]
    have hzero (hup : ∀ p ∈ m.primeFactors, (p : ℝ) ≤ N ^ (1 - 2 / u)) :
        1 - (∑ p ∈ S, Real.log (p : ℝ) / Real.log (N / 2)) ≤ 0 := by
      have hs : S = m.primeFactors :=
        Finset.filter_eq_self.mpr fun p hp => ⟨hrough p hp, hup p hp⟩
      rw [hs, ← Finset.sum_div, hlogs, sub_nonpos, one_le_div hden]
      exact Real.log_le_log (by linarith) hlow
    refine ⟨?_, ?_, ?_⟩
    · intro hc
      have h := sieveLogUpper (u := u) hN1 hsum 2 (1 / u) (by positivity)
        (by push_cast; ring) hc hrough
      refine ⟨h, ?_⟩
      first | exact hzero h | exact hw.le.trans (hzero h)
    · intro hc hstrong
      have h := sieveLogUpper (u := u) hN1 hsum 1 (2 / u) (by positivity)
        (by simp) (by omega) hstrong
      refine ⟨h, ?_⟩
      first | exact hzero h | exact hw.le.trans (hzero h)
    · intro r q hr hq _ hm hrsmall
      have hfac : m.primeFactors = {r, q} := by
        rw [hm, Nat.primeFactors_mul hr.ne_zero hq.ne_zero, hr.primeFactors, hq.primeFactors] <;>
          simp
      have hrmem : r ∈ m.primeFactors := by simp [hfac]
      have hexp : 2 / u ≤ 1 - 2 / u := by
        rw [le_sub_iff_add_le, ← add_div]
        exact (div_le_iff₀ hu0).mpr (by linarith)
      have hrs : r ∈ S := Finset.mem_filter.mpr ⟨hrmem, hrough r hrmem,
        hrsmall.le.trans (Real.rpow_le_rpow_of_exponent_le hN1.le hexp)⟩
      constructor
      · first
        | change 1 - (∑ p ∈ S, Real.log (p : ℝ) / Real.log (N / 2)) ≤ _
        | refine hw.le.trans ?_
        refine sub_le_sub_left (Finset.single_le_sum (f := fun p : ℕ =>
          Real.log (p : ℝ) / Real.log (N / 2)) ?_ hrs) _
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)) hden.le
      · intro hqbig
        have hs : S = {r} := by
          ext p
          rw [Finset.mem_singleton]
          constructor
          · intro hp
            obtain ⟨hpm, _, hpu⟩ := Finset.mem_filter.mp hp
            rw [hfac, Finset.mem_insert, Finset.mem_singleton] at hpm
            rcases hpm with h | rfl
            · exact h
            · exact (hqbig.not_ge hpu).elim
          · rintro rfl
            exact hrs
        first
        | change 1 - (∑ p ∈ S, Real.log (p : ℝ) / Real.log (N / 2)) = _
        | refine hw.trans ?_
        rw [hs, Finset.sum_singleton]
  · intro p P _ hP hp hbase hd
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rw [sieveShiftIntegral p P hP hd 1 (v - 1) le_rfl (by linarith),
        sub_add_cancel, one_add_one_eq_two, hp, sub_zero]
    · intro θ u hθ hθ1 hu _ hsmall
      exact sieveClosedIntegral p P hP hp hbase hd θ u hθ hθ1 hu hsmall
    · intro u hu
      simpa using sieveClosedIntegral p P hP hp hbase hd 1 u (by norm_num) le_rfl hu
        (by simp)
  · intro θ u t0 _ _ hu hθu _ ht ht'
    have hu0 : 0 < u := by linarith
    have ht0 : 0 < t0 := lt_trans (by positivity) ht
    rw [sieveFractionIntegral θ t0 (2 / u) ht0 ht'.le ((div_lt_iff₀ hu0).mpr hθu),
      show 2 / u / t0 = 2 / (u * t0) by field_simp <;> ring]
  · intro u t0 hu ht ht'
    have hu0 : 0 < u := by linarith
    have ht0 : 0 < t0 := lt_trans (by positivity) ht
    have hb : 2 / u < 1 := (div_lt_iff₀ hu0).mpr (by linarith)
    have hut : 1 < u * t0 := by
      rw [mul_comm]
      exact (div_lt_iff₀ hu0).mp ht
    refine ⟨?_, mul_pos (by norm_num) (Real.log_pos hut), ?_⟩
    · rw [sieveFractionIntegral 1 t0 (2 / u) ht0 ht'.le hb,
        show 2 / u / t0 = 2 / (u * t0) by field_simp <;> ring,
        Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by positivity : u * t0 ≠ 0)]
      ring
    · rw [sieveFractionIntegral 1 (1 / u) t0 (by positivity) ht.le (ht'.trans hb),
        show t0 / (1 / u) = u * t0 by field_simp <;> ring]
      ring
  · intro c hc
    exact ⟨by ring, mul_pos (by positivity) (Real.log_pos (by norm_num))⟩
