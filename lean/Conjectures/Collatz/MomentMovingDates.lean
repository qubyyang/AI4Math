import Mathlib

open scoped BigOperators Topology
open Filter Finset

theorem Conjectures.Collatz.MomentMovingDates : (by
  classical
  exact (∀ (C : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (K : ℕ → ℕ → ℕ → ℝ) (B : ℝ),
      0 ≤ B → C 0 = 1 →
      (∀ h : ℕ, 0 < h → W h 0 ≤ B ∧
        (∀ k : ℕ, k < 3^h → 0 ≤ W h k) ∧
        (∑ k ∈ Finset.range (3^h), W h k) = C h - C (h-1)) →
      (∀ s h : ℕ, 0 < h → K s h 0 = 1 ∧
        (∀ k : ℕ, k < 3^h → 0 ≤ K s h k ∧ K s h k ≤ 1) ∧
        C (s+h) - C (s+h-1) ≤ C s * ∑ k ∈ Finset.range (3^h), W h k * K s h k) →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      Filter.Tendsto (fun n : ℕ => Real.log (C n) / (n : ℝ)) Filter.atTop (nhds (Real.log L₀)) ∧
      ∀ a M ε : ℝ, 0 < a → 0 < M → 0 < ε → ∃ H : ℕ,
      ∀ h u N : ℕ, 0 < h → H ≤ h → a * h ≤ (N : ℝ) → (u : ℝ) ≤ M * N →
        let X := ∑ k ∈ Finset.Ico 1 (3^h), W h k *
          ((∑ s ∈ Finset.Ico u (u+N), K s h k) / (N : ℝ));
        |Real.log (1+X) / (h : ℝ) - Real.log L₀| < ε)) := by
  classical
  intro C W K B hB hC0 hW hK
  have monoC : Monotone C := by
    apply monotone_nat_of_le_succ
    intro n
    have hs : 0 ≤ ∑ k ∈ range (3^(n+1)), W (n+1) k :=
      sum_nonneg fun k hk => (hW (n+1) (by omega)).2.1 k (mem_range.mp hk)
    rw [(hW (n+1) (by omega)).2.2] at hs
    simpa using sub_nonneg.mp hs
  have oneC (n : ℕ) : 1 ≤ C n := hC0.symm.le.trans (monoC (Nat.zero_le n))
  have posC (n : ℕ) : 0 < C n := lt_of_lt_of_le zero_lt_one (oneC n)
  have weighted (s h : ℕ) (hp : 0 < h) :
      (∑ k ∈ range (3^h), W h k * K s h k) ≤ C h - C (h-1) := by
    rw [← (hW h hp).2.2]
    exact sum_le_sum fun k hk =>
      mul_le_of_le_one_right ((hW h hp).2.1 k (mem_range.mp hk))
        ((hK s h hp).2.1 k (mem_range.mp hk)).2
  have mulC (s n : ℕ) : C (s+n) ≤ C s * C n := by
    induction n with
    | zero => simp [hC0]
    | succ n ih =>
      have inc := (hK s (n+1) (by omega)).2.2.trans
        (mul_le_mul_of_nonneg_left (weighted s (n+1) (by omega)) (posC s).le)
      rw [show s+(n+1)-1 = s+n by omega, show n+1-1 = n by omega] at inc
      calc
        C (s+(n+1)) ≤ C (s+n) + C s * (C (n+1) - C n) := by linarith only [inc]
        _ ≤ C s * C n + C s * (C (n+1) - C n) := add_le_add ih le_rfl
        _ = C s * C (n+1) := by ring
  let f : ℕ → ℝ := fun n => Real.log (C n)
  have subf : Subadditive f := by
    intro s n
    simpa only [f, Real.log_mul (posC s).ne' (posC n).ne'] using
      Real.log_le_log (posC (s+n)) (mulC s n)
  have fzero (n : ℕ) : 0 ≤ f n / (n : ℝ) :=
    div_nonneg (Real.log_nonneg (oneC n)) (Nat.cast_nonneg _)
  have bdd : BddBelow (Set.range fun n => f n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact fzero n
  let l := subf.lim
  have limf : Tendsto (fun n => f n / (n : ℝ)) atTop (𝓝 l) :=
    subf.tendsto_lim bdd
  have hl : 0 ≤ l := ge_of_tendsto' limf fzero
  have low (n : ℕ) (hn : 0 < n) : l * (n : ℝ) ≤ f n :=
    (le_div_iff₀ (by exact_mod_cast hn)).mp (subf.lim_le_div bdd hn.ne')
  refine ⟨Real.exp l, ?_, ?_, ?_⟩
  · simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hl
  · simpa only [Real.log_exp, f] using limf
  rw [Real.log_exp]
  intro a M ε ha hM he
  let T : ℝ := 2*M+3
  have hT : 0 < T := by dsimp [T]; linarith
  let d := min (ε / (4*T)) (if 0 < l then l*a/(2*T) else 1)
  have hd : 0 < d := by
    apply lt_min (div_pos he (by positivity))
    split_ifs with hp
    · exact div_pos (mul_pos hp ha) (by positivity)
    · norm_num
  have hdε : d*T ≤ ε/4 := by
    have hh := (le_div_iff₀ (show 0 < 4*T by positivity)).mp
      (min_le_left (ε/(4*T)) (if 0 < l then l*a/(2*T) else 1))
    change d * (4*T) ≤ ε at hh
    linarith only [hh]
  have hdsmall (hp : 0 < l) : d*T ≤ l*a/2 := by
    have hh : d ≤ l*a/(2*T) := by
      simpa only [d, ite_eq_left hp] using
        (min_le_right (ε/(4*T)) (if 0 < l then l*a/(2*T) else 1))
    have hh' := (le_div_iff₀ (show 0 < 2*T by positivity)).mp hh
    linarith only [hh']
  obtain ⟨G, hG⟩ := Metric.tendsto_atTop.mp limf d hd
  have high (n : ℕ) (hn : 0 < n) (hg : G ≤ n) : f n ≤ (l+d)*(n : ℝ) := by
    have hh := hG n hg
    rw [Real.dist_eq, abs_lt] at hh
    exact ((div_le_iff₀ (by exact_mod_cast hn)).mp (by linarith only [hh.2]))
  let D : ℝ := 1+2*(B+1)
  have hD : 0 < D := by dsimp [D]; linarith
  have loglim : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have rr : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact rr.comp tendsto_natCast_atTop_atTop
  obtain ⟨U, hU⟩ := Metric.tendsto_atTop.mp loglim (ε/4) (by positivity)
  obtain ⟨J, hJ⟩ := exists_nat_gt
    (max (((G : ℝ)+2)/a) (max (Real.log D/(ε/4))
      (if 0 < l then Real.log 2/(l*a/2) else 0)))
  refine ⟨max J (max (G+2) U), ?_⟩
  intro h u N hp hH haN hu
  have hhJ : (J : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show J ≤ h by omega)
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hp
  have hh1 : 1 ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have nG : G+2 ≤ N := by
    have jj : ((G : ℝ)+2)/a < (h : ℝ) :=
      (lt_of_le_of_lt (le_max_left _ _) hJ).trans_le hhJ
    have jj' := (div_lt_iff₀ ha).mp jj
    have : ((G+2 : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith only [jj', haN]
    exact_mod_cast this
  have np : 0 < N := by omega
  have nR : 0 < (N : ℝ) := by exact_mod_cast np
  have clog : Real.log D + Real.log (h : ℝ) < ε/2 * (h : ℝ) := by
    have jj : Real.log D/(ε/4) < (h : ℝ) :=
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hJ).trans_le hhJ
    have jj' := (div_lt_iff₀ (show 0 < ε/4 by positivity)).mp jj
    have uu := hU h (by omega)
    rw [Real.dist_eq, sub_zero, abs_lt] at uu
    have uu' := (div_lt_iff₀ hhR).mp uu.2
    linarith only [jj', uu']
  let X := ∑ k ∈ Ico 1 (3^h), W h k *
    ((∑ s ∈ Ico u (u+N), K s h k) / (N : ℝ))
  change |Real.log (1+X) / (h : ℝ) - l| < ε
  let P (s : ℕ) := ∑ k ∈ Ico 1 (3^h), W h k * K s h k
  let F (s : ℕ) := B + P s
  let S (v m : ℕ) := ∑ i ∈ range m, F (v+i)
  have P0 (s : ℕ) : 0 ≤ P s := by
    apply sum_nonneg
    intro k hk
    exact mul_nonneg ((hW h hp).2.1 k (mem_Ico.mp hk).2)
      ((hK s h hp).2.1 k (mem_Ico.mp hk).2).1
  have F0 (s : ℕ) : 0 ≤ F s := add_nonneg hB (P0 s)
  have Xavg : X = (∑ s ∈ Ico u (u+N), P s) / (N : ℝ) := by
    dsimp only [X, P]
    calc
      _ = ∑ k ∈ Ico 1 (3^h), ∑ s ∈ Ico u (u+N),
          (W h k * K s h k) / (N : ℝ) := by
        simp_rw [Finset.sum_div, Finset.mul_sum, ← mul_div_assoc]
      _ = ∑ s ∈ Ico u (u+N), ∑ k ∈ Ico 1 (3^h),
          (W h k * K s h k) / (N : ℝ) := Finset.sum_comm
      _ = _ := by simp_rw [Finset.sum_div]
  have X0 : 0 ≤ X := by
    rw [Xavg]
    exact div_nonneg (sum_nonneg fun s _ => P0 s) nR.le
  have Psum : S u N = (N : ℝ)*(B+X) := by
    have shift := Finset.sum_Ico_eq_sum_range F u (u+N)
    rw [show u+N-u = N by omega] at shift
    change (∑ s ∈ Ico u (u+N), F s) = S u N at shift
    rw [← shift]
    change (∑ s ∈ Ico u (u+N), (B + P s)) = _
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      show u+N-u = N by omega, nsmul_eq_mul, Xavg]
    field_simp [nR.ne'] <;> ring
  have upperX : 1+X ≤ C h := by
    have point (s : ℕ) : P s ≤ C h - C (h-1) := by
      have bb := weighted s h hp
      rw [Finset.sum_range_eq_add_Ico _ (by positivity),
        (hK s h hp).1, mul_one] at bb
      have z := (hW h hp).2.1 0 (by positivity)
      change W h 0 + P s ≤ _ at bb
      linarith only [bb, z]
    have ss := sum_le_sum (s := Ico u (u+N)) fun s _ => point s
    rw [Finset.sum_const, Nat.card_Ico, show u+N-u = N by omega, nsmul_eq_mul] at ss
    have av : X ≤ C h - C (h-1) := by
      rw [Xavg, div_le_iff₀ nR]
      simpa only [mul_comm] using ss
    linarith only [av, oneC (h-1)]
  have up : Real.log (1+X) / (h : ℝ) - l < ε := by
    have lg := Real.log_le_log (show 0 < 1+X by linarith) upperX
    change Real.log (1+X) ≤ f h at lg
    have hh := high h hp (by omega)
    have hh' : Real.log (1+X) / (h : ℝ) ≤ l+d := (div_le_iff₀ hhR).mpr (lg.trans hh)
    have dt : d ≤ d*T := by
      have tt : 1 ≤ T := by dsimp [T]; linarith
      simpa using mul_le_mul_of_nonneg_left tt hd.le
    linarith only [hh', dt, hdε, he]
  rw [abs_lt]
  refine ⟨?_, up⟩
  by_cases lp : 0 < l
  · let Y := (D * (h : ℝ)) * (1+X)
    have y0 : 0 < Y := mul_pos (mul_pos hD hhR) (by linarith)
    have boundY : 1 + 2*(h : ℝ)*(B+X) ≤ Y := by
      have b1 : 1 ≤ (h : ℝ)*(1+X) := by
        simpa using mul_le_mul hh1 (show 1 ≤ 1+X by linarith) zero_le_one hhR.le
      have b2 : B+X ≤ (B+1)*(1+X) := by
        nlinarith only [mul_nonneg hB X0]
      have b3 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 2*(h : ℝ) by positivity)
      dsimp [Y, D]
      nlinarith only [b1, b3]
    have step (s : ℕ) :
        C (s+(h-1)+1) - C (s+(h-1)) ≤ C s * F s := by
      have kk := (hK s h hp).2.2
      rw [Finset.sum_range_eq_add_Ico _ (by positivity), (hK s h hp).1, mul_one] at kk
      change C (s+h) - C (s+h-1) ≤ C s * (W h 0 + P s) at kk
      rw [show s+h-1 = s+(h-1) by omega, show s+h = s+(h-1)+1 by omega] at kk
      exact kk.trans (mul_le_mul_of_nonneg_left
        (add_le_add (hW h hp).1 (le_refl (P s))) (posC s).le)
    have block (v m : ℕ) :
        (C (v+(h-1)+m) - C (v+(h-1))) / C (v+m-1) ≤ S v m := by
      rw [div_le_iff₀ (posC _)]
      have tel := Finset.sum_range_sub (fun i => C (v+(h-1)+i)) m
      simp only [Nat.add_zero] at tel
      rw [← tel, mul_comm, show S v m = ∑ i ∈ range m, F (v+i) by rfl, Finset.mul_sum]
      apply sum_le_sum
      intro i hi
      have hh := step (v+i)
      have aa : v+i+(h-1) = v+(h-1)+i := by omega
      rw [aa] at hh
      simpa only [Nat.add_assoc] using hh.trans (mul_le_mul_of_nonneg_right
        (monoC (by have := mem_range.mp hi; omega)) (F0 _))
    have lowY : (l-ε/4)*(h : ℝ) ≤ Real.log Y := by
      by_cases short : N < h
      · let t := u+(h-1)
        let v := u+N-1
        have tG : G ≤ t := by dsimp [t]; omega
        have vG : G ≤ v := by dsimp [v]; omega
        have tp : 0 < t := by dsimp [t]; omega
        have vp : 0 < v := by dsimp [v]; omega
        have ep : 0 < t+N := by omega
        have nle : (N : ℝ) ≤ (h : ℝ) := by exact_mod_cast short.le
        have ub : (u : ℝ) ≤ M*(h : ℝ) :=
          hu.trans (mul_le_mul_of_nonneg_left nle hM.le)
        have tcast : (t : ℝ) ≤ (u : ℝ)+(h : ℝ) := by
          exact_mod_cast (show t ≤ u+h by dsimp [t]; omega)
        have vcast : (v : ℝ) ≤ (u : ℝ)+(h : ℝ) := by
          exact_mod_cast (show v ≤ u+h by dsimp [v]; omega)
        have tbd : d*(t : ℝ) ≤ d*T*(h : ℝ) := by
          have bb : (t : ℝ) ≤ T*(h : ℝ) := by
            dsimp [T]
            nlinarith only [ub, tcast, mul_nonneg hM.le hhR.le]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left bb hd.le
        have vbd : d*(v : ℝ) ≤ d*T*(h : ℝ) := by
          have bb : (v : ℝ) ≤ T*(h : ℝ) := by
            dsimp [T]
            nlinarith only [ub, vcast, mul_nonneg hM.le hhR.le]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left bb hd.le
        have gap : Real.log 2 ≤ f (t+N) - f t := by
          have jj0 : (if 0 < l then Real.log 2/(l*a/2) else 0) < (h : ℝ) :=
            (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hJ).trans_le hhJ
          have jj : Real.log 2/(l*a/2) < (h : ℝ) := by simpa only [ite_eq_left lp] using jj0
          have jj' := (div_lt_iff₀ (show 0 < l*a/2 by positivity)).mp jj
          have el := low (t+N) ep
          push_cast at el
          have bt := high t tp tG
          have aa := mul_le_mul_of_nonneg_left haN lp.le
          have dd := mul_le_mul_of_nonneg_right (hdsmall lp) hhR.le
          nlinarith only [jj', el, bt, aa, dd, tbd]
        have twoC : 2 * C t ≤ C (t+N) := by
          apply (Real.log_le_log_iff (mul_pos (by norm_num : (0 : ℝ) < 2) (posC t)) (posC (t+N))).mp
          rw [Real.log_mul (by norm_num) (posC t).ne']
          change Real.log 2 + f t ≤ f (t+N)
          linarith only [gap]
        have b := block u N
        change (C (t+N) - C t) / C v ≤ S u N at b
        rw [Psum] at b
        have rat : C (t+N)/C v ≤ Y := by
          have bb : C (t+N)/C v ≤ 2*((N : ℝ)*(B+X)) := by
            have z := (div_le_div_iff_of_pos_right (posC v)).mpr
              (show C (t+N) ≤ 2*(C (t+N)-C t) by linarith only [twoC])
            rw [mul_div_assoc] at z
            exact z.trans (mul_le_mul_of_nonneg_left b (by norm_num))
          have z := mul_le_mul_of_nonneg_right nle (add_nonneg hB X0)
          nlinarith only [bb, mul_le_mul_of_nonneg_left z (by norm_num : (0 : ℝ) ≤ 2), boundY]
        have lg := Real.log_le_log (div_pos (posC _) (posC _)) rat
        rw [Real.log_div (posC (t+N)).ne' (posC v).ne'] at lg
        change f (t+N) - f v ≤ Real.log Y at lg
        have idx : t+N = v+h := by dsimp [t, v]; omega
        have el : l * ((v : ℝ) + (h : ℝ)) ≤ f (t+N) := by
          rw [← Nat.cast_add, ← idx]
          exact low (t+N) ep
        have bv := high v vp vG
        have dd := mul_le_mul_of_nonneg_right hdε hhR.le
        nlinarith only [lg, el, bv, dd, vbd]
      · let q := N/h
        have qp : 0 < q := Nat.div_pos (by omega) hp
        have pN : q*h ≤ N := Nat.div_mul_le_self N h
        have hqh : h ≤ q*h := by
          simpa using Nat.mul_le_mul_right h (show 1 ≤ q by omega)
        have Nlt : N < 2*(q*h) := by
          have eq := Nat.mod_add_div N h
          have ml := Nat.mod_lt N hp
          rw [Nat.mul_comm h (N/h)] at eq
          change N % h + q*h = N at eq
          omega
        have qR : 0 < (q : ℝ) := by exact_mod_cast qp
        have hqhR : (h : ℝ) ≤ (q : ℝ)*(h : ℝ) := by exact_mod_cast hqh
        have NR : (N : ℝ) ≤ 2*((q : ℝ)*(h : ℝ)) := by exact_mod_cast Nlt.le
        let t := u+(h-1)
        have tp : 0 < t := by dsimp [t]; omega
        have tG : G ≤ t := by dsimp [t]; omega
        have tcast : (t : ℝ) ≤ (u : ℝ)+(h : ℝ) := by
          exact_mod_cast (show t ≤ u+h by dsimp [t]; omega)
        have tbd : d*(t : ℝ) ≤ d*T*((q : ℝ)*(h : ℝ)) := by
          have ub := mul_le_mul_of_nonneg_left NR hM.le
          have bb : (t : ℝ) ≤ T*((q : ℝ)*(h : ℝ)) := by
            dsimp [T]
            nlinarith only [hu, ub, tcast, hqhR, show 0 ≤ (q : ℝ)*(h : ℝ) by positivity]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left bb hd.le
        let R (j : ℕ) := C (t+(j+1)*h) / C (t+j*h)
        have rpos (j : ℕ) : 0 < R j := div_pos (posC _) (posC _)
        have rb (j : ℕ) : R j ≤ 1 + S (u+j*h) h := by
          have b := block (u+j*h) h
          have i1 : u+j*h+(h-1)+h = t+(j+1)*h := by
            rw [Nat.succ_mul]
            dsimp [t]
            omega
          have i2 : u+j*h+(h-1) = t+j*h := by dsimp [t]; omega
          have i3 : u+j*h+h-1 = t+j*h := by dsimp [t]; omega
          rw [i1, i2, i3, sub_div, div_self (posC _).ne'] at b
          change R j - 1 ≤ _ at b
          linarith only [b]
        have splitS (r : ℕ) : (∑ j ∈ range r, S (u+j*h) h) = S u (r*h) := by
          induction r with
          | zero => simp [S]
          | succ r ih =>
            rw [Finset.sum_range_succ, ih, Nat.succ_mul]
            simp only [S, Finset.sum_range_add, Nat.add_assoc]
        have subS : S u (q*h) ≤ S u N :=
          sum_le_sum_of_subset_of_nonneg (Finset.range_mono pN) (fun i _ _ => F0 (u+i))
        have sumR : (∑ j ∈ range q, R j) ≤ (q : ℝ)*Y := by
          have rs := sum_le_sum (s := range q) fun j _ => rb j
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one, splitS] at rs
          have ss := subS.trans_eq Psum
          have zz := mul_le_mul_of_nonneg_right NR (add_nonneg hB X0)
          have yy := mul_le_mul_of_nonneg_left boundY qR.le
          nlinarith only [rs, ss, zz, yy]
        have sumLog : (∑ j ∈ range q, Real.log (R j)) ≤ (q : ℝ) * Real.log Y := by
          have logs (j : ℕ) : Real.log (R j) - Real.log Y ≤ R j/Y - 1 := by
            rw [← Real.log_div (rpos j).ne' y0.ne']
            exact Real.log_le_sub_one_of_pos (div_pos (rpos j) y0)
          have sm := sum_le_sum (s := range q) fun j _ => logs j
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one] at sm
          rw [← Finset.sum_div] at sm
          have rr := (div_le_iff₀ y0).mpr sumR
          linarith only [sm, rr]
        have telesc : (∑ j ∈ range q, Real.log (R j)) = f (t+q*h) - f t := by
          have logR (j : ℕ) : Real.log (R j) = f (t+(j+1)*h) - f (t+j*h) :=
            Real.log_div (posC (t+(j+1)*h)).ne' (posC (t+j*h)).ne'
          simp_rw [logR]
          simpa only [Nat.zero_mul, Nat.add_zero] using
            Finset.sum_range_sub (fun j => f (t+j*h)) q
        rw [telesc] at sumLog
        have el := low (t+q*h) (by omega)
        rw [Nat.cast_add, Nat.cast_mul] at el
        have bt := high t tp tG
        have dd := mul_le_mul_of_nonneg_right hdε (show 0 ≤ (q : ℝ)*(h : ℝ) by positivity)
        have endbound : (q : ℝ)*((l-ε/4)*(h : ℝ)) ≤ (q : ℝ)*Real.log Y := by
          nlinarith only [sumLog, el, bt, dd, tbd]
        exact le_of_mul_le_mul_left endbound qR
    have logY : Real.log Y = Real.log D + Real.log (h : ℝ) + Real.log (1+X) := by
      dsimp only [Y]
      rw [Real.log_mul (mul_pos hD hhR).ne' (show 0 < 1+X by linarith).ne',
        Real.log_mul hD.ne' hhR.ne']
    rw [logY] at lowY
    have lower : (l-ε)*(h : ℝ) < Real.log (1+X) := by
      nlinarith only [lowY, clog, mul_pos he hhR]
    have := (lt_div_iff₀ hhR).mpr lower
    linarith only [this]
  · have lzero : l = 0 := le_antisymm (le_of_not_gt lp) hl
    have lg : 0 ≤ Real.log (1+X) / (h : ℝ) :=
      div_nonneg (Real.log_nonneg (by linarith)) hhR.le
    linarith only [lg, lzero, he]
