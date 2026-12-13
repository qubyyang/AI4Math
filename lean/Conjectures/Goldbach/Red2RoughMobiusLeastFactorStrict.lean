import Mathlib.NumberTheory.ArithmeticFunction.Moebius

private def StrictRough (z n : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ n → z < r

private theorem strictRough_prime_iff {z n : ℕ} (hn : n.Prime) :
    StrictRough z n ↔ z < n := by
  refine ⟨fun h => h n hn dvd_rfl, ?_⟩
  intro h r hr hd
  rwa [(Nat.prime_dvd_prime_iff_eq hr hn).mp hd]

private theorem minFac_eq_of_strictRough {q m : ℕ} (hq : q.Prime) (hm : 2 ≤ m)
    (hr : StrictRough q m) : (q * m).minFac = q := by
  have hqm : 2 ≤ q * m := hq.two_le.trans (Nat.le_mul_of_pos_right q (by omega))
  have hp := Nat.minFac_prime (show q * m ≠ 1 by omega)
  have hd := Nat.minFac_dvd (q * m)
  have hle := Nat.minFac_le_of_dvd hq.two_le (Nat.dvd_mul_right q m)
  rcases hp.dvd_mul.mp hd with hdq | hdm
  · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp hdq
  · exact (Nat.not_lt_of_ge hle (hr _ hp hdm)).elim

private theorem moebius_mul_of_strictRough {q m : ℕ} (hq : q.Prime)
    (hr : StrictRough q m) :
    ArithmeticFunction.moebius (q * m) = -ArithmeticFunction.moebius m := by
  have hc : q.Coprime m := hq.coprime_iff_not_dvd.mpr fun hd => (lt_irrefl q) (hr q hq hd)
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
    ArithmeticFunction.moebius_apply_prime hq, neg_one_mul]

theorem Conjectures.Goldbach.Red2RoughMobiusLeastFactorStrict : (by
  classical
  exact
    ∀ N z : ℕ,
      ∑ p ∈ (Finset.range N).filter
            (fun p => p.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ N - p → z < r),
          (ArithmeticFunction.moebius (N - p) : ℤ)
        = (((Finset.range N).filter (fun p => p.Prime ∧ N - p = 1)).card : ℤ)
          - (((Finset.range N).filter (fun p => p.Prime ∧ (N - p).Prime ∧ z < N - p)).card : ℤ)
          - ∑ q ∈ (Finset.range N).filter (fun q => q.Prime ∧ z < q),
              ∑ m ∈ (Finset.Icc 2 N).filter
                  (fun m => (∀ r : ℕ, r.Prime → r ∣ m → q < r) ∧ q * m < N ∧ (N - q * m).Prime),
                (ArithmeticFunction.moebius m : ℤ)) := by
  classical
  intro N z
  let μ := ArithmeticFunction.moebius
  let unit (p : ℕ) : Prop := p.Prime ∧ N - p = 1
  let prime (p : ℕ) : Prop := p.Prime ∧ (N - p).Prime ∧ z < N - p
  let composite (p : ℕ) : Prop :=
    p.Prime ∧ StrictRough z (N - p) ∧ N - p ≠ 1 ∧ ¬(N - p).Prime ∧
      StrictRough (N - p).minFac ((N - p) / (N - p).minFac)
  let qs := (Finset.range N).filter (fun q => q.Prime ∧ z < q)
  let ms (q : ℕ) := (Finset.Icc 2 N).filter
    (fun m => StrictRough q m ∧ q * m < N ∧ (N - q * m).Prime)
  let cs := (Finset.range N).filter composite
  let weight (p : ℕ) := μ ((N - p) / (N - p).minFac)
  change (∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ StrictRough z (N - p)),
      μ (N - p)) = ((Finset.range N).filter unit).card -
      ((Finset.range N).filter prime).card - ∑ q ∈ qs, ∑ m ∈ ms q, μ m
  -- Split off residuals equal to one or prime. A repeated least factor gives weight zero.
  have hsplit :
      (∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ StrictRough z (N - p)),
        μ (N - p)) = ((Finset.range N).filter unit).card -
        ((Finset.range N).filter prime).card - ∑ p ∈ cs, weight p := by
    have card_eq (s : Finset ℕ) : (s.card : ℤ) = ∑ _p ∈ s, (1 : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [card_eq, card_eq]
    dsimp only [cs]
    simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hpp : p.Prime
    · by_cases h1 : N - p = 1
      · have hr : StrictRough z 1 := fun r hr hd => (hr.not_dvd_one hd).elim
        simp [unit, prime, composite, hpp, h1, hr, Nat.not_prime_one, μ]
      · by_cases hprime : (N - p).Prime
        · by_cases hz : z < N - p
          · simp [unit, prime, composite, hpp, h1, hprime, hz,
              strictRough_prime_iff hprime, μ, ArithmeticFunction.moebius_apply_prime]
          · simp [unit, prime, composite, hpp, h1, hprime, hz, strictRough_prime_iff hprime]
        · by_cases hz : StrictRough z (N - p)
          · let q := (N - p).minFac
            let m := (N - p) / q
            have hq : q.Prime := Nat.minFac_prime h1
            have hmul : q * m = N - p := by
              rw [Nat.mul_comm]
              exact Nat.div_mul_cancel (Nat.minFac_dvd (N - p))
            by_cases hd : q ∣ m
            · have hstrict : ¬ StrictRough q m := fun h => (lt_irrefl q) (h q hq hd)
              have hzero : μ (N - p) = 0 := by
                apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
                intro hs
                apply Nat.squarefree_iff_prime_squarefree.mp hs q hq
                rw [← hmul]
                exact Nat.mul_dvd_mul_left q hd
              have hc : ¬composite p := fun h => hstrict h.2.2.2.2
              simp [unit, prime, hpp, h1, hprime, hz, hc, hzero]
            · have hstrict : StrictRough q m := by
                intro r hr hdr
                have hle : q ≤ r :=
                  Nat.minFac_le_of_dvd hr.two_le (hmul ▸ (dvd_mul_of_dvd_right hdr q))
                exact lt_of_le_of_ne hle (fun he => hd (he ▸ hdr))
              have hweight : μ (N - p) = -weight p := by
                exact (congrArg (fun n => μ n) hmul.symm).trans
                  (moebius_mul_of_strictRough hq hstrict)
              have hc : composite p := ⟨hpp, hz, h1, hprime, hstrict⟩
              simp [unit, prime, hpp, h1, hprime, hz, hc, hweight]
          · simp [unit, prime, composite, hpp, h1, hprime, hz]
    · simp [unit, prime, composite, hpp]
  rw [hsplit]
  congr 1
  rw [Finset.sum_sigma']
  -- The pair of least factor and quotient determines the residual and hence p.
  have factor_data (p : ℕ) (hp : p ∈ cs) :
      let q := (N - p).minFac
      let m := (N - p) / q
      q * m = N - p ∧ q ∈ qs ∧ m ∈ ms q := by
    obtain ⟨hpn, hpp, hz, h1, hprime, hstrict⟩ := Finset.mem_filter.mp hp
    have hlt := Finset.mem_range.mp hpn
    let q := (N - p).minFac
    let m := (N - p) / q
    have hq : q.Prime := Nat.minFac_prime h1
    have hmul : q * m = N - p := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel (Nat.minFac_dvd (N - p))
    have hpos := hpp.pos
    have hqm : q * m < N := by omega
    have hm : 2 ≤ m := by
      by_contra! h
      have hm01 : m = 0 ∨ m = 1 :=
        (Nat.lt_succ_iff.mp h).lt_or_eq.imp Nat.lt_one_iff.mp id
      rcases hm01 with hm0 | hm1
      · simp [hm0] at hmul
        omega
      · simp [hm1] at hmul
        exact hprime (hmul ▸ hq)
    refine ⟨hmul, ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((Nat.le_mul_of_pos_right q (by omega)).trans_lt hqm),
          hq, hz q hq (Nat.minFac_dvd _)⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm, (Nat.le_mul_of_pos_left m hq.pos).trans hqm.le⟩,
          hstrict, hqm, by rwa [hmul, Nat.sub_sub_self hlt.le]⟩
  refine Finset.sum_bij
    (fun p _ => ⟨(N - p).minFac, (N - p) / (N - p).minFac⟩) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, hq, hm⟩ := factor_data p hp
    exact Finset.mem_sigma.mpr ⟨hq, hm⟩
  · intro p hp p' hp' heq
    have he := congrArg (fun a : Σ _ : ℕ, ℕ => a.1 * a.2) heq
    change (N - p).minFac * ((N - p) / (N - p).minFac) =
      (N - p').minFac * ((N - p') / (N - p').minFac) at he
    rw [(factor_data p hp).1, (factor_data p' hp').1] at he
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hlt' := Finset.mem_range.mp (Finset.mem_filter.mp hp').1
    omega
  · rintro ⟨q, m⟩ h
    obtain ⟨hq, hm⟩ := Finset.mem_sigma.mp h
    change q ∈ qs at hq
    change m ∈ ms q at hm
    obtain ⟨_, hqp, hz⟩ := Finset.mem_filter.mp hq
    obtain ⟨hmI, hr, hlt, hp⟩ := Finset.mem_filter.mp hm
    have hm2 := (Finset.mem_Icc.mp hmI).1
    have hqm : 2 ≤ q * m := hqp.two_le.trans (Nat.le_mul_of_pos_right q (by omega))
    have hmin := minFac_eq_of_strictRough hqp hm2 hr
    have hdiv := Nat.mul_div_cancel_left m hqp.pos
    have hnp : ¬(q * m).Prime := by
      intro hprime
      have he := (Nat.dvd_prime_two_le hprime hqp.two_le).mp (Nat.dvd_mul_right q m)
      have hm1 : 1 = m := Nat.mul_left_cancel hqp.pos (by simpa using he)
      omega
    have hsub : N - (N - q * m) = q * m := Nat.sub_sub_self hlt.le
    refine ⟨N - q * m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
    · dsimp only [composite]
      rw [hsub, hmin, hdiv]
      refine ⟨hp, ?_, by omega, hnp, hr⟩
      intro r hrp hd
      exact hz.trans_le (hmin ▸ Nat.minFac_le_of_dvd hrp.two_le hd)
    · rw [hsub, hmin, hdiv]
  · intro p _
    rfl
