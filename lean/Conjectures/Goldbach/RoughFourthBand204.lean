import Conjectures.Goldbach.RoughFifthSemiprimeFirstBand201

open RoughFifthSemi201

namespace FourthBandEstimate

private lemma lower_from_powers {N q m k : ℕ} (hn : 0 < N) (hq : 0 < q) (hk : 0 < k)
    (h : N^m < q^k) : (N : ℝ)^((m:ℝ)/(k:ℝ)) < (q:ℝ) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hpow : (N:ℝ)^m < (q:ℝ)^k := by exact_mod_cast h
  have hh := Real.rpow_lt_rpow (pow_nonneg hn'.le m) hpow (one_div_pos.mpr hk')
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_natCast, ← Real.rpow_mul hq'.le] at hh
  simpa only [mul_one_div, div_self hk'.ne', Real.rpow_one] using hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem bound (hMert : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ∧ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2)) (hSieveInput : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sstar : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let rho : ℕ → ℝ := fun e => ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ (e : ℕ) (b : ℤ) (σ : ℤ), 1 ≤ e → b ≠ 0 → Nat.Coprime e (Int.natAbs b) → Even (b * (e:ℤ)) → (σ = 1 ∨ σ = -1) →
        (((Finset.range (Nat.floor X + 1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (e:ℤ) * (q:ℤ))))).card : ℝ) ≤ (4 + ε) * Sstar b * rho e * X / (Real.log X)^2)) (hMassInput : (
by
  classical
  exact
    let D := fun N : ℕ => ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let H := fun N : ℕ => 2*(∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1)*D N*N/(Real.log N)^2
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let C := (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    ((4/3:ℝ)*Real.log (3/2)-ε)*H N ≤ (C.card:ℝ)

)) : (by
  classical
  exact
    let C := fun N : ℕ =>
      (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (((C N).filter (fun p => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧
        N-p = q*r ∧ N^203 < q^1000 ∧ q^1000 ≤ N^204)).card : ℝ) ≤ (39/1000 : ℝ) * ((C N).card : ℝ)) := by
  classical
  dsimp only
  set C₂ : ℝ := ∏' t : ℕ, if t.Prime ∧ 2 < t then 1 - 1/((t:ℝ)-1)^2 else 1
  have hC₂_nonneg : 0 ≤ C₂ := by
    apply tprod_nonneg
    intro t
    split_ifs with ht
    · have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.2
      have h1 : (1 : ℝ) ≤ ((t : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((t : ℝ) - 1) ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    · norm_num
  obtain ⟨X0, hSieve⟩ := hSieveInput (1 / 100 : ℝ) (by norm_num)
  obtain ⟨Nm, hNm4, hMass⟩ := hMassInput (1 / 10000 : ℝ) (by norm_num)
  set X0' : ℝ := max 1 X0
  set N₀ : ℕ := max Nm (max 4 (max (Nat.ceil (Real.exp (10 ^ 7 : ℝ))) (Nat.ceil ((2 * X0') ^ 3))))
  refine ⟨N₀, le_trans (le_max_left _ _) (le_max_right Nm _), ?_⟩
  intro N hN hNeven
  have hNm : Nm ≤ N := (le_max_left _ _).trans hN
  have hN_ge4 : 4 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge_exp : Real.exp (10 ^ 7 : ℝ) ≤ (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp (10 ^ 7 : ℝ)) ≤ N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hN_ge_X0 : (2 * X0') ^ 3 ≤ (N : ℝ) := by
    have h1 : Nat.ceil ((2 * X0') ^ 3) ≤ N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge : (10 ^ 7 : ℝ) ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hN_ge_exp
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := by linarith
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  set x1 : ℝ := (N : ℝ) ^ ((203 : ℝ) / 1000)
  set x2 : ℝ := (N : ℝ) ^ ((204 : ℝ) / 1000)
  have hx1_pos : 0 < x1 := Real.rpow_pos_of_pos hN_pos _
  have hx2_pos : 0 < x2 := Real.rpow_pos_of_pos hN_pos _
  have hlog_x1 : Real.log x1 = (203 / 1000 : ℝ) * L := by
    dsimp only [x1, L]; rw [Real.log_rpow hN_pos]
  have hlog_x2 : Real.log x2 = (204 / 1000 : ℝ) * L := by
    dsimp only [x2, L]; rw [Real.log_rpow hN_pos]
  have hx1_gt15 : (10 : ℝ) ^ (15 : ℕ) < x1 := by
    have hlog10 : Real.log (10 : ℝ) < 3 := by
      have h10 : (10 : ℝ) = 2 * 5 := by norm_num
      have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have h5 : Real.log 5 < 2 := by
        have hlt : (5 : ℝ) < Real.exp 2 := by
          have : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
      rw [h10, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have hlog_lt : Real.log ((10 : ℝ) ^ (15 : ℕ)) < Real.log x1 := by
      rw [Real.log_pow, hlog_x1]
      norm_num only [Nat.cast_ofNat]
      linarith
    exact (Real.log_lt_log_iff (by positivity) hx1_pos).mp hlog_lt
  have hx1_le_x2 : x1 ≤ x2 := Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by norm_num)
  have hx2_lt_N3 : x2 < (N : ℝ) / 3 := by
    have hlog_lt : Real.log x2 < Real.log ((N : ℝ) / 3) := by
      rw [hlog_x2, Real.log_div hN_pos.ne' (by norm_num)]
      have hlog3 : Real.log (3 : ℝ) ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith
    exact (Real.log_lt_log_iff hx2_pos (by positivity)).mp hlog_lt
  set C : Finset ℕ := (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
    1 < N-p ∧ N < (N-p).minFac^5)
  set Sbad : Finset ℕ := C.filter (fun p => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧
    N-p = q*r ∧ N^203 < q^1000 ∧ q^1000 ≤ N^204)
  set Q : Finset ℕ := (Finset.range (Nat.floor x2 + 1)).filter
    (fun q => q.Prime ∧ x1 < (q : ℝ) ∧ Nat.Coprime q N)
  set inner : ℕ → Finset ℕ := fun q =>
    (Finset.range (Nat.floor ((2 / 3 : ℝ) * (N : ℝ) / (q : ℝ)) + 1)).filter
      (fun r => r.Prime ∧ Nat.Prime (Int.toNat ((N : ℤ) + (-1 : ℤ) * (q : ℤ) * (r : ℤ))))
  have hsub : Sbad ⊆ Q.biUnion (fun q => (inner q).image (fun r => N - q*r)) := by
    intro p hp
    simp only [Sbad, C, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨⟨hpN, hpPrime, hN3p, h3p2N, h1Np, hminFac⟩, q, r, hqP, hrP, hqr, hNp, hqlow, hqpow⟩
    have hq_dvd : q ∣ N - p := ⟨r, hNp⟩
    have hmin_le_q : (N-p).minFac ≤ q := Nat.minFac_le_of_dvd hqP.two_le hq_dvd
    have hN_lt_q5 : N < q^5 := hminFac.trans_le (Nat.pow_le_pow_left hmin_le_q 5)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqP.pos
    have hx1_lt_q : x1 < (q : ℝ) := by
      exact lower_from_powers (m := 203) (k := 1000)
        (lt_of_lt_of_le (by decide : 0 < 4) hN_ge4)
        hqP.pos (by decide : 0 < 1000) hqlow
    have hq_le_x2 : (q : ℝ) ≤ x2 := by
      have h1 : (q : ℝ) ^ (1000 : ℕ) ≤ (N : ℝ) ^ (204 : ℕ) := by exact_mod_cast hqpow
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1/1000)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le] at h2
      norm_num at h2
      simpa only [x2, show (204 / 1000 : ℝ) = 51 / 250 by norm_num] using h2
    have hq_cop : Nat.Coprime q N := by
      rw [hqP.coprime_iff_not_dvd]
      intro hqN
      have hq_dvd_p : q ∣ p := by
        have hsum : (N-p)+p=N := Nat.sub_add_cancel hpN.le
        exact (Nat.dvd_add_right hq_dvd).mp (by rwa [hsum])
      have hqp : q=p := (Nat.prime_dvd_prime_iff_eq hqP hpPrime).mp hq_dvd_p
      have hq_lt_N3 := hq_le_x2.trans_lt hx2_lt_N3
      have hp_gt : (N : ℝ)/3 < p := by
        have hh : (N : ℝ) < 3*(p : ℝ) := by exact_mod_cast hN3p
        linarith
      rw [hqp] at hq_lt_N3
      linarith
    have hq_mem : q ∈ Q := by
      simp only [Q, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hq_le_x2), hqP, hx1_lt_q, hq_cop⟩
    have hr_mem : r ∈ inner q := by
      simp only [inner, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hrP, ?_⟩
      · apply Nat.lt_succ_of_le
        apply Nat.le_floor
        rw [le_div_iff₀ hq_pos]
        have h1 : (N : ℝ) < 3*(p : ℝ) := by exact_mod_cast hN3p
        have h2 : ((N-p : ℕ) : ℝ) = (N : ℝ)-(p : ℝ) := Nat.cast_sub hpN.le
        have h3 : (q : ℝ)*(r : ℝ) = ((N-p : ℕ) : ℝ) := by exact_mod_cast hNp.symm
        linarith
      · have heq : (N : ℤ)+(-1 : ℤ)*(q : ℤ)*(r : ℤ) = (p : ℤ) := by
          have hc : ((N-p : ℕ) : ℤ) = (q : ℤ)*(r : ℤ) := by exact_mod_cast hNp
          rw [Int.ofNat_sub hpN.le] at hc
          linarith
        rw [heq, Int.toNat_natCast]
        exact hpPrime
    apply Finset.mem_biUnion.mpr
    refine ⟨q, hq_mem, Finset.mem_image.mpr ⟨r, hr_mem, ?_⟩⟩
    rw [← hNp, Nat.sub_sub_self hpN.le]
  have hcard_le : (Sbad.card : ℝ) ≤ ∑ q ∈ Q, ((inner q).card : ℝ) := by
    have hnat : Sbad.card ≤ ∑ q ∈ Q, (inner q).card := by
      calc Sbad.card
          ≤ (Q.biUnion (fun q => (inner q).image (fun r => N-q*r))).card := Finset.card_le_card hsub
        _ ≤ ∑ q ∈ Q, ((inner q).image (fun r => N-q*r)).card := Finset.card_biUnion_le
        _ ≤ ∑ q ∈ Q, (inner q).card := Finset.sum_le_sum fun q _ => Finset.card_image_le
    exact_mod_cast hnat
  set D_N : ℝ := ∏ t ∈ N.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2)
  have hD_nonneg : 0 ≤ D_N := by
    apply Finset.prod_nonneg
    intro t ht
    have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast (Finset.mem_filter.mp ht).2
    exact div_nonneg (by linarith) (by linarith)
  set H_N : ℝ := 2*C₂*D_N*(N : ℝ)/L^2
  have hH_nonneg : 0 ≤ H_N := by dsimp only [H_N]; positivity
  have hinner_le : ∀ q ∈ Q, ((inner q).card : ℝ) ≤ (4231/1000 : ℝ)*H_N*(1/(q : ℝ)) := by
    intro q hq
    simp only [Q, Finset.mem_filter, Finset.mem_range] at hq
    rcases hq with ⟨hq_rng,hqP,hx1_q,hq_cop⟩
    have hq_le_x2 : (q : ℝ) ≤ x2 :=
      le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hq_rng) (Nat.floor_le hx2_pos.le)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hqP.pos
    set X : ℝ := (2/3 : ℝ)*(N : ℝ)/(q : ℝ)
    have hX_ge_pow : (2/3 : ℝ)*(N : ℝ)^(796/1000 : ℝ) ≤ X := by
      dsimp only [X]
      rw [le_div_iff₀ hq_pos]
      have hm : (N : ℝ)^(796/1000 : ℝ)*(q : ℝ) ≤ N := by
        calc _ ≤ (N : ℝ)^(796/1000 : ℝ)*(N : ℝ)^(204/1000 : ℝ) :=
              mul_le_mul_of_nonneg_left hq_le_x2 (by positivity)
          _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      linarith
    have hX_ge_X0 : X0 ≤ X := by
      have hX0'_pos : 0 < X0' := lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) (le_max_left _ _)
      have hN13 : 2*X0' ≤ (N : ℝ)^((1 : ℝ)/3) := by
        have h1 := Real.rpow_le_rpow (by positivity) hN_ge_X0 (by norm_num : (0 : ℝ) ≤ 1/3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1
        exact h1
      have hp : (N : ℝ)^((1 : ℝ)/3) ≤ (N : ℝ)^(796/1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by norm_num)
      have hh : X0 ≤ X0' := le_max_right _ _
      linarith
    have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge_pow
    have hlogX_ge : (795/1000 : ℝ)*L ≤ Real.log X := by
      have h1 := Real.log_le_log (by positivity : 0 < (2/3 : ℝ)*(N : ℝ)^(796/1000 : ℝ)) hX_ge_pow
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN_pos _).ne', Real.log_rpow hN_pos] at h1
      linarith [log_two_thirds_gt_neg_one]
    have hsieve := hSieve X hX_ge_X0 q (N : ℤ) (-1) hqP.pos
      (by exact_mod_cast (show N≠0 by omega))
      (by rw [Int.natAbs_natCast]; exact hq_cop)
      (by rcases hNeven with ⟨k,hk⟩; refine ⟨(k : ℤ)*(q : ℤ), ?_⟩; rw [hk]; push_cast; ring)
      (Or.inr rfl)
    have hq2 : 2 < q := by
      have hh : (2 : ℝ) < q := lt_trans (by linarith [hx1_gt15]) hx1_q
      exact_mod_cast hh
    have hrho : (∏ t ∈ q.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2)) ≤ (10001/10000 : ℝ) := by
      rw [hqP.primeFactors]
      simp only [Finset.filter_singleton, hq2, ite_true, Finset.prod_singleton]
      rw [div_le_iff₀ (by
        have hh : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
        linarith)]
      linarith [hx1_gt15]
    have hrho_nonneg : 0 ≤ ∏ t ∈ q.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2) := by
      apply Finset.prod_nonneg
      intro t ht
      have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast (Finset.mem_filter.mp ht).2
      exact div_nonneg (by linarith) (by linarith)
    have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (by positivity) hlogX_ge
    have hdiv : 1/(Real.log X)^2 ≤ 1/((795/1000 : ℝ)*L)^2 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact sq_le_sq' (by linarith) hlogX_ge
    have hsieve_rw : ((inner q).card : ℝ) ≤ (4+1/100 : ℝ)*(2*C₂*D_N)*
      (∏ t ∈ q.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2))*X/(Real.log X)^2 := by
      dsimp only [inner,X,D_N,C₂] at hsieve ⊢
      rw [Int.natAbs_natCast] at hsieve
      exact hsieve
    have hstep : ((inner q).card : ℝ) ≤ (4+1/100 : ℝ)*(2*C₂*D_N)*(10001/10000 : ℝ)*X/((795/1000 : ℝ)*L)^2 := by
      calc _ ≤ (4+1/100 : ℝ)*(2*C₂*D_N)*
            (∏ t ∈ q.primeFactors.filter (fun t => 2 < t), ((t : ℝ)-1)/((t : ℝ)-2))*X*(1/(Real.log X)^2) := by
              rw [mul_one_div]; exact hsieve_rw
        _ ≤ (4+1/100 : ℝ)*(2*C₂*D_N)*(10001/10000 : ℝ)*X*(1/((795/1000 : ℝ)*L)^2) := by
              gcongr
        _ = _ := by ring
    have heq : (4+1/100 : ℝ)*(2*C₂*D_N)*(10001/10000 : ℝ)*X/((795/1000 : ℝ)*L)^2 =
        ((4+1/100 : ℝ)*(10001/10000 : ℝ)*(2/3 : ℝ)/(795/1000 : ℝ)^2)*(H_N*(1/(q : ℝ))) := by
      dsimp only [X,H_N]
      field_simp [hq_pos.ne',hL_pos.ne']
    rw [heq] at hstep
    have hc : (4+1/100 : ℝ)*(10001/10000 : ℝ)*(2/3 : ℝ)/(795/1000 : ℝ)^2 ≤ 4231/1000 := by norm_num
    exact hstep.trans (by nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ H_N*(1/(q : ℝ)) by positivity)])
  have hQ_sum : ∑ q ∈ Q, (1 : ℝ)/(q : ℝ) ≤ (4935/1000000 : ℝ) := by
    have hsubQ : Q ⊆ (Finset.range (Nat.floor x2+1)).filter (fun q : ℕ => q.Prime ∧ x1 < (q : ℝ)) := by
      intro q hq
      simp only [Q, Finset.mem_filter, Finset.mem_range] at hq ⊢
      exact ⟨hq.1,hq.2.1,hq.2.2.1⟩
    have h1 : ∑ q ∈ Q, (1 : ℝ)/(q : ℝ) ≤ ∑ q ∈ (Finset.range (Nat.floor x2+1)).filter (fun q : ℕ => q.Prime ∧ x1 < (q : ℝ)), (1 : ℝ)/(q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun _ _ _ => by positivity)
    have h2 := mertens_band hMert x1 x2 hx1_gt15 hx1_le_x2
    have hlog_x2p1 : Real.log (x2+1) ≤ Real.log x2+1 := by
      have hx2_ge1 : (1 : ℝ) ≤ x2 := by linarith [hx1_gt15]
      calc _ ≤ Real.log (2*x2) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2+Real.log x2 := Real.log_mul (by norm_num) hx2_pos.ne'
        _ ≤ _ := by linarith [Real.log_two_lt_d9]
    have hl1 : 0 < Real.log x1 := by rw [hlog_x1]; linarith
    have hl12 : Real.log x1 ≤ Real.log (x2+1) := Real.log_le_log hx1_pos (by linarith)
    have hlog_diff : Real.log (Real.log (x2+1))-Real.log (Real.log x1) ≤ (4930/1000000 : ℝ) := by
      rw [← Real.log_div (lt_of_lt_of_le hl1 hl12).ne' hl1.ne']
      have hratio : Real.log (x2+1)/Real.log x1 ≤ (1004930/1000000 : ℝ) := by
        rw [div_le_iff₀ hl1]
        rw [hlog_x2] at hlog_x2p1
        rw [hlog_x1]
        linarith
      calc _ ≤ Real.log (x2+1)/Real.log x1-1 :=
            Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hl1 hl12) hl1)
        _ ≤ _ := by linarith
    have he1 : (6836e-9 : ℝ)/Real.log (x2+1) ≤ (1/10000000 : ℝ) := by
      rw [div_le_iff₀ (lt_of_lt_of_le hl1 hl12)]
      have hh : (2000000 : ℝ) ≤ Real.log x1 := by rw [hlog_x1]; linarith
      linarith
    have he2 : (2964e-9 : ℝ)/Real.log x1 ≤ (1/10000000 : ℝ) := by
      rw [div_le_iff₀ hl1]
      have hh : (2000000 : ℝ) ≤ Real.log x1 := by rw [hlog_x1]; linarith
      linarith
    linarith
  have hupper : (Sbad.card : ℝ) ≤ ((4231/1000 : ℝ)*(4935/1000000 : ℝ))*H_N := by
    calc _ ≤ ∑ q ∈ Q, ((inner q).card : ℝ) := hcard_le
      _ ≤ ∑ q ∈ Q, (4231/1000 : ℝ)*H_N*(1/(q : ℝ)) := Finset.sum_le_sum hinner_le
      _ = (4231/1000 : ℝ)*H_N*(∑ q ∈ Q, (1 : ℝ)/(q : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ (4231/1000 : ℝ)*H_N*(4935/1000000 : ℝ) := mul_le_mul_of_nonneg_left hQ_sum (by positivity)
      _ = _ := by ring
  have hmass := hMass N hNm hNeven
  have hmass_rw : ((4/3 : ℝ)*Real.log (3/2 : ℝ)-1/10000)*H_N ≤ (C.card : ℝ) := by
    dsimp only [C,H_N,L,D_N,C₂] at hmass ⊢
    exact hmass
  have hlog32 : (4051/10000 : ℝ) ≤ Real.log (3/2 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have hh := (abs_le.mp Real.log_three_near_10).1
    linarith [Real.log_two_lt_d9]
  have hmass_lower : (27/50 : ℝ)*H_N ≤ (C.card : ℝ) := by
    have hc : (27/50 : ℝ) ≤ (4/3 : ℝ)*Real.log (3/2 : ℝ)-1/10000 := by linarith
    exact (mul_le_mul_of_nonneg_right hc hH_nonneg).trans hmass_rw
  change (Sbad.card : ℝ) ≤ (39/1000 : ℝ)*(C.card : ℝ)
  have hc : (4231/1000 : ℝ)*(4935/1000000 : ℝ) ≤ (39/1000 : ℝ)*(27/50 : ℝ) := by norm_num
  exact hupper.trans ((mul_le_mul_of_nonneg_right hc hH_nonneg).trans (by nlinarith [hmass_lower]))

end FourthBandEstimate

theorem Conjectures.Goldbach.RoughFourthBand204 : (by
  classical
  exact
    let C := fun N : ℕ =>
      (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (((C N).filter (fun p => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧
        N-p = q*r ∧ N^203 < q^1000 ∧ q^1000 ≤ N^204)).card : ℝ) ≤ (39/1000 : ℝ) * ((C N).card : ℝ)) := by
  exact FourthBandEstimate.bound Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b
    Conjectures.Goldbach.RoughFifthSemiprimeFirstBand201.Dep002
    Conjectures.Goldbach.RoughFifthSemiprimeFirstBand201.Dep001
