import Mathlib

theorem Conjectures.Goldbach.TmTwoOrbitsSparseArithmeticWitness : (by
  exact
    let valid := fun (p m : ℕ) =>
      2 ≤ m ∧ (∀ q : ℕ, Nat.Prime q → q ∣ m → p ≤ q)
    let obs := fun (k : ℕ) (f g : Fin k → Fin k) (u v : Fin k) (p m : ℕ) =>
      (Nat.rec (motive := fun _ => Fin k) u (fun _ z => f z) m,
       Nat.rec (motive := fun _ => Fin k) v (fun _ z => g z) ((p-1)*m))
    ∀ k i j : ℕ, 3 ≤ k →
      2^i ≤ k → k < 2^(i+1) → 3^j ≤ k → k < 3^(j+1) →
      (∀ (f g : Fin k → Fin k) (u v : Fin k) (p m : ℕ),
        Nat.Prime p → valid p m →
        ∃ r : ℕ, valid p r ∧ obs k f g u v p r = obs k f g u v p m ∧
          r.primeFactorsList.length ≤ i+j) ∧
      (∃ (f g : Fin k → Fin k) (u v : Fin k) (p m : ℕ),
        Nat.Prime p ∧ valid p m ∧
        (∀ r : ℕ, valid p r → obs k f g u v p r = obs k f g u v p m →
          i+j ≤ r.primeFactorsList.length))) := by
  intro valid obs k i j hk h2i hk2 h3j hk3
  have hi_pos : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    subst this
    norm_num at hk2
    omega
  have hj_pos : 1 ≤ j := by
    by_contra h
    have : j = 0 := by omega
    subst this
    norm_num at hk3
    omega
  let iter (f : Fin k → Fin k) (x : Fin k) (d : ℕ) : Fin k :=
    Nat.rec (motive := fun _ => Fin k) x (fun _ z => f z) d
  have hiter_add : ∀ (f : Fin k → Fin k) (x : Fin k) (d₁ d₂ : ℕ),
      iter f x (d₁ + d₂) = iter f (iter f x d₁) d₂ := by
    intro f x d₁ d₂
    induction d₂ with
    | zero => rfl
    | succ d₂ ih => exact congrArg f ih
  have horbit_period : ∀ (f : Fin k → Fin k) (x : Fin k),
      ∃ t L : ℕ, t ≤ k ∧ 0 < L ∧ L ≤ k ∧
        ∀ r m : ℕ, t ≤ r → t ≤ m → r ≡ m [MOD L] → iter f x r = iter f x m := by
    intro f x
    have hcard : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by
      simp
    obtain ⟨a, b, hab, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun s : Fin (k + 1) => iter f x s.val) hcard
    have hex : ∃ t L : ℕ, t ≤ k ∧ 0 < L ∧ L ≤ k ∧ iter f x (t + L) = iter f x t := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · refine ⟨a.val, b.val - a.val, by omega, by omega, by omega, ?_⟩
        have : a.val + (b.val - a.val) = b.val := by omega
        rw [this]
        exact heq.symm
      · refine ⟨b.val, a.val - b.val, by omega, by omega, by omega, ?_⟩
        have : b.val + (a.val - b.val) = a.val := by omega
        rw [this]
        exact heq
    obtain ⟨t, L, htk, hLpos, hLk, hper⟩ := hex
    have hstep : ∀ s : ℕ, t ≤ s → iter f x (s + L) = iter f x s := by
      intro s hs
      have hs_eq : s = t + (s - t) := by omega
      have hsl_eq : s + L = (t + L) + (s - t) := by omega
      rw [hsl_eq, hiter_add, hper, ← hiter_add, ← hs_eq]
    have hmul : ∀ s q : ℕ, t ≤ s → iter f x (s + q * L) = iter f x s := by
      intro s q hs
      induction q with
      | zero => simp
      | succ q ih =>
        have h1 : s + (q + 1) * L = (s + q * L) + L := by ring
        rw [h1, hstep (s + q * L) (by omega), ih]
    refine ⟨t, L, htk, hLpos, hLk, ?_⟩
    intro r m hr hm hmod
    rcases le_total r m with hrm | hmr
    · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hrm).mp hmod
      have hm_eq : m = r + q * L := by
        have : m - r = q * L := by rw [hq]; ring
        omega
      rw [hm_eq, hmul r q hr]
    · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hmr).mp hmod.symm
      have hr_eq : r = m + q * L := by
        have : r - m = q * L := by rw [hq]; ring
        omega
      rw [hr_eq, hmul m q hm]
  have hpow_le_prod : ∀ (c : ℕ) (l : List ℕ), (∀ q ∈ l, c ≤ q) → c ^ l.length ≤ l.prod := by
    intro c l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (hl a (by simp)) (ih (fun q hq => hl q (by simp [hq])))
  have hprime_len_mul : ∀ {x y : ℕ}, x ≠ 0 → y ≠ 0 →
      (x * y).primeFactorsList.length = x.primeFactorsList.length + y.primeFactorsList.length := by
    intro x y hx hy
    have hperm := Nat.perm_primeFactorsList_mul hx hy
    rw [hperm.length_eq, List.length_append]
  have hprime_len_pow : ∀ {p : ℕ}, Nat.Prime p → ∀ e : ℕ, (p ^ e).primeFactorsList.length = e := by
    intro p hp e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, hprime_len_mul (Nat.ne_of_gt (Nat.pow_pos hp.pos)) (Nat.ne_of_gt hp.pos),
        ih, Nat.primeFactorsList_prime hp]
      simp
  have hlen_le_i : ∀ {n : ℕ}, 0 < n → n ≤ k → n.primeFactorsList.length ≤ i := by
    intro n hn hnk
    have hpow : 2 ^ n.primeFactorsList.length ≤ n := by
      calc 2 ^ n.primeFactorsList.length
          ≤ n.primeFactorsList.prod := hpow_le_prod 2 n.primeFactorsList (fun q hq =>
            (Nat.prime_of_mem_primeFactorsList hq).two_le)
        _ = n := Nat.prod_primeFactorsList (Nat.ne_of_gt hn)
    have hlt : 2 ^ n.primeFactorsList.length < 2 ^ (i + 1) := lt_of_le_of_lt (le_trans hpow hnk) hk2
    have hlt_exp : n.primeFactorsList.length < i + 1 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    omega
  have hlen_le_j_odd : ∀ {n : ℕ}, 0 < n → ¬ 2 ∣ n → n ≤ k → n.primeFactorsList.length ≤ j := by
    intro n hn hodd hnk
    have hpow : 3 ^ n.primeFactorsList.length ≤ n := by
      calc 3 ^ n.primeFactorsList.length
          ≤ n.primeFactorsList.prod := hpow_le_prod 3 n.primeFactorsList (fun q hq => by
            have hqp := Nat.prime_of_mem_primeFactorsList hq
            have hq2 := hqp.two_le
            by_contra hlt3
            have hqeq : q = 2 := by omega
            subst hqeq
            exact hodd (Nat.dvd_of_mem_primeFactorsList hq))
        _ = n := Nat.prod_primeFactorsList (Nat.ne_of_gt hn)
    have hlt : 3 ^ n.primeFactorsList.length < 3 ^ (j + 1) := lt_of_le_of_lt (le_trans hpow hnk) hk3
    have hlt_exp : n.primeFactorsList.length < j + 1 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 3)).mp hlt
    omega
  have hdecomp2 : ∀ n : ℕ, 0 < n → ∃ e o : ℕ, 0 < o ∧ ¬ 2 ∣ o ∧ n = 2 ^ e * o := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases h2 : 2 ∣ n
      · obtain ⟨n', hn'⟩ := h2
        have hn'_pos : 0 < n' := by omega
        have hn'_lt : n' < n := by omega
        obtain ⟨e, o, ho_pos, ho_odd, heq⟩ := ih n' hn'_lt hn'_pos
        refine ⟨e + 1, o, ho_pos, ho_odd, ?_⟩
        rw [hn', heq, pow_succ']
        ring
      · exact ⟨0, n, hn, h2, by simp⟩
  have hlcm_bound : ∀ {a b d : ℕ}, 0 < a → a ≤ k → 0 < b → b ≤ k →
      0 < d → d ∣ Nat.lcm a b →
      d.primeFactorsList.length ≤ i + j ∧
        (d < Nat.lcm a b → d.primeFactorsList.length + 1 ≤ i + j) := by
    intro a b d ha hak hb hbk hd hdvd
    obtain ⟨ea, oa, hoa_pos, hoa_odd, ha_eq⟩ := hdecomp2 a ha
    obtain ⟨eb, ob, hob_pos, hob_odd, hb_eq⟩ := hdecomp2 b hb
    have hoa_le : oa ≤ k := by
      have h1 : 1 ≤ 2 ^ ea := Nat.one_le_pow ea 2 (by omega)
      have : oa ≤ 2 ^ ea * oa := Nat.le_mul_of_pos_left oa h1
      omega
    have hob_le : ob ≤ k := by
      have h1 : 1 ≤ 2 ^ eb := Nat.one_le_pow eb 2 (by omega)
      have : ob ≤ 2 ^ eb * ob := Nat.le_mul_of_pos_left ob h1
      omega
    have hN : ∃ N : ℕ, 0 < N ∧ Nat.lcm a b ∣ N ∧ N.primeFactorsList.length ≤ i + j := by
      rcases le_total eb ea with hle | hle
      · refine ⟨a * ob, Nat.mul_pos ha hob_pos, ?_, ?_⟩
        · apply Nat.lcm_dvd
          · exact dvd_mul_right a ob
          · have hpow_dvd : 2 ^ eb ∣ 2 ^ ea := Nat.pow_dvd_pow 2 hle
            obtain ⟨c, hc⟩ := hpow_dvd
            refine ⟨c * oa, ?_⟩
            rw [ha_eq, hb_eq, hc]
            ring
        · rw [hprime_len_mul (Nat.ne_of_gt ha) (Nat.ne_of_gt hob_pos)]
          have h1 := hlen_le_i ha hak
          have h2 := hlen_le_j_odd hob_pos hob_odd hob_le
          omega
      · refine ⟨b * oa, Nat.mul_pos hb hoa_pos, ?_, ?_⟩
        · apply Nat.lcm_dvd
          · have hpow_dvd : 2 ^ ea ∣ 2 ^ eb := Nat.pow_dvd_pow 2 hle
            obtain ⟨c, hc⟩ := hpow_dvd
            refine ⟨c * ob, ?_⟩
            rw [ha_eq, hb_eq, hc]
            ring
          · exact dvd_mul_right b oa
        · rw [hprime_len_mul (Nat.ne_of_gt hb) (Nat.ne_of_gt hoa_pos)]
          have h1 := hlen_le_i hb hbk
          have h2 := hlen_le_j_odd hoa_pos hoa_odd hoa_le
          omega
    obtain ⟨N, hNpos, hlcm_dvd_N, hNlen⟩ := hN
    obtain ⟨q, hq⟩ := dvd_trans hdvd hlcm_dvd_N
    have hq_pos : 0 < q := by
      by_contra h0
      have : q = 0 := by omega
      subst this
      simp at hq
      omega
    have hlen_eq : N.primeFactorsList.length = d.primeFactorsList.length + q.primeFactorsList.length := by
      rw [hq, hprime_len_mul (Nat.ne_of_gt hd) (Nat.ne_of_gt hq_pos)]
    refine ⟨by omega, ?_⟩
    intro hdlt
    have hlcm_le_N : Nat.lcm a b ≤ N := Nat.le_of_dvd hNpos hlcm_dvd_N
    have hdltN : d < N := lt_of_lt_of_le hdlt hlcm_le_N
    have hq_ge2 : 2 ≤ q := by
      by_contra hlt2
      have : q = 1 := by omega
      subst this
      simp at hq
      omega
    have hq_len_pos : 1 ≤ q.primeFactorsList.length := by
      have hne : q.primeFactorsList ≠ [] := by
        intro hemp
        have hprod := Nat.prod_primeFactorsList (Nat.ne_of_gt hq_pos)
        rw [hemp] at hprod
        simp at hprod
        omega
      exact List.length_pos_of_ne_nil hne
    omega
  constructor
  · intro f g u v p m hp hvm
    by_cases hmk : m < k
    · refine ⟨m, hvm, rfl, ?_⟩
      have hm_pos : 0 < m := by omega
      have := hlen_le_i hm_pos (le_of_lt hmk)
      omega
    · have hkm : k ≤ m := le_of_not_gt hmk
      obtain ⟨t₁, L₁, ht₁k, hL₁pos, hL₁k, hper₁⟩ := horbit_period f u
      obtain ⟨t₂, L₂, ht₂k, hL₂pos, hL₂k, hper₂⟩ := horbit_period g v
      let gd := Nat.gcd L₂ (p - 1)
      let L₂' := L₂ / gd
      have hgd_pos : 0 < gd := Nat.gcd_pos_of_pos_left (p - 1) hL₂pos
      have hgd_dvd_L₂ : gd ∣ L₂ := Nat.gcd_dvd_left L₂ (p - 1)
      have hgd_dvd_p1 : gd ∣ p - 1 := Nat.gcd_dvd_right L₂ (p - 1)
      have hL₂_eq : L₂ = gd * L₂' := (Nat.mul_div_cancel' hgd_dvd_L₂).symm
      have hL₂'_pos : 0 < L₂' := Nat.div_pos (Nat.le_of_dvd hL₂pos hgd_dvd_L₂) hgd_pos
      have hL₂'_le : L₂' ≤ k := le_trans (Nat.div_le_self L₂ gd) hL₂k
      let M := Nat.lcm L₁ L₂'
      have hM_pos : 0 < M := Nat.lcm_pos hL₁pos hL₂'_pos
      have hmod_mul_left : ∀ a x y n : ℕ, x ≡ y [MOD n] → a * x ≡ a * y [MOD a * n] := by
        intro a x y n hxy
        rcases le_total x y with hle | hle
        · rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_left a hle)]
          obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hxy
          refine ⟨t, ?_⟩
          rw [← Nat.mul_sub_left_distrib, ht]
          ring
        · rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.mul_le_mul_left a hle)]
          obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hxy.symm
          refine ⟨t, ?_⟩
          rw [← Nat.mul_sub_left_distrib, ht]
          ring
      have hobs_of_mod : ∀ r : ℕ, k ≤ r → r ≡ m [MOD M] →
          (iter f u r, iter g v ((p - 1) * r)) = (iter f u m, iter g v ((p - 1) * m)) := by
        intro r hkr hmod
        have hmod₁ : r ≡ m [MOD L₁] := hmod.of_dvd (Nat.dvd_lcm_left L₁ L₂')
        have hmod₂' : r ≡ m [MOD L₂'] := hmod.of_dvd (Nat.dvd_lcm_right L₁ L₂')
        have hmod₂ : (p - 1) * r ≡ (p - 1) * m [MOD L₂] := by
          obtain ⟨c, hc⟩ := hgd_dvd_p1
          have hmul1 : gd * r ≡ gd * m [MOD gd * L₂'] := hmod_mul_left gd r m L₂' hmod₂'
          rw [← hL₂_eq] at hmul1
          have hmul2 : c * (gd * r) ≡ c * (gd * m) [MOD L₂] := Nat.ModEq.mul_left c hmul1
          have hr_eq : c * (gd * r) = (p - 1) * r := by rw [hc]; ring
          have hm_eq : c * (gd * m) = (p - 1) * m := by rw [hc]; ring
          rw [hr_eq, hm_eq] at hmul2
          exact hmul2
        have hp1_ge : 1 ≤ p - 1 := by
          have := hp.two_le
          omega
        have hrm_g : t₂ ≤ (p - 1) * r := by
          calc t₂ ≤ k := ht₂k
            _ ≤ r := hkr
            _ = 1 * r := (one_mul r).symm
            _ ≤ (p - 1) * r := Nat.mul_le_mul_right r hp1_ge
        have hmm_g : t₂ ≤ (p - 1) * m := by
          calc t₂ ≤ k := ht₂k
            _ ≤ m := hkm
            _ = 1 * m := (one_mul m).symm
            _ ≤ (p - 1) * m := Nat.mul_le_mul_right m hp1_ge
        exact Prod.ext (hper₁ r m (le_trans ht₁k hkr) (le_trans ht₁k hkm) hmod₁)
          (hper₂ ((p - 1) * r) ((p - 1) * m) hrm_g hmm_g hmod₂)
      let d := Nat.gcd m M
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right m hM_pos
      have hd_dvd_m : d ∣ m := Nat.gcd_dvd_left m M
      have hd_dvd_M : d ∣ M := Nat.gcd_dvd_right m M
      have hd_prime_ge : ∀ q : ℕ, Nat.Prime q → q ∣ d → p ≤ q := fun q hqp hqd =>
        hvm.2 q hqp (dvd_trans hqd hd_dvd_m)
      have hd_le_M : d ≤ M := Nat.le_of_dvd hM_pos hd_dvd_M
      have hbound := hlcm_bound hL₁pos hL₁k hL₂'_pos hL₂'_le hd_pos hd_dvd_M
      by_cases hdeq : d = M
      · by_cases hkd : k ≤ d
        · refine ⟨d, ⟨by omega, hd_prime_ge⟩, ?_, hbound.1⟩
          apply hobs_of_mod d hkd
          have hMd : M ∣ d := hdeq ▸ dvd_refl M
          have hMm : M ∣ m := hdeq ▸ hd_dvd_m
          exact (Nat.modEq_zero_iff_dvd.mpr hMd).trans (Nat.modEq_zero_iff_dvd.mpr hMm).symm
        · obtain ⟨q, hq_gt, hqp⟩ := Nat.exists_infinite_primes (max p k + 1)
          have hqp_ge : p ≤ q := by omega
          have hqk_ge : k ≤ q := by omega
          refine ⟨d * q, ⟨?_, ?_⟩, ?_, ?_⟩
          · have h1 : q ≤ d * q := Nat.le_mul_of_pos_left q hd_pos
            omega
          · intro s hs hsdq
            rcases hs.dvd_mul.mp hsdq with hsd | hsq
            · exact hd_prime_ge s hs hsd
            · have hseq : s = q := (Nat.prime_dvd_prime_iff_eq hs hqp).mp hsq
              omega
          · apply hobs_of_mod (d * q)
            · exact le_trans hqk_ge (Nat.le_mul_of_pos_left q hd_pos)
            · have hMdq : M ∣ d * q := hdeq ▸ dvd_mul_right d q
              have hMm : M ∣ m := hdeq ▸ hd_dvd_m
              exact (Nat.modEq_zero_iff_dvd.mpr hMdq).trans (Nat.modEq_zero_iff_dvd.mpr hMm).symm
          · rw [hprime_len_mul (Nat.ne_of_gt hd_pos) (Nat.ne_of_gt hqp.pos),
              Nat.primeFactorsList_prime hqp]
            simp only [List.length_singleton]
            have hd_len : d.primeFactorsList.length ≤ i := hlen_le_i hd_pos (by omega)
            omega
      · have hd_lt_M : d < M := lt_of_le_of_ne hd_le_M hdeq
        let m' := m / d
        let M' := M / d
        have hm_eq : m = d * m' := (Nat.mul_div_cancel' hd_dvd_m).symm
        have hM_eq : M = d * M' := (Nat.mul_div_cancel' hd_dvd_M).symm
        have hM'_ne : M' ≠ 0 := by
          intro h0
          simp [h0] at hM_eq
          omega
        have hcop : m'.Coprime M' := Nat.coprime_div_gcd_div_gcd hd_pos
        obtain ⟨q, hq_gt, hqp, hqmod⟩ :=
          Nat.forall_exists_prime_gt_and_modEq (max p k) hM'_ne hcop
        have hqp_ge : p ≤ q := le_trans (le_max_left p k) (le_of_lt hq_gt)
        have hqk_ge : k ≤ q := le_trans (le_max_right p k) (le_of_lt hq_gt)
        refine ⟨d * q, ⟨?_, ?_⟩, ?_, ?_⟩
        · have h1 : q ≤ d * q := Nat.le_mul_of_pos_left q hd_pos
          omega
        · intro s hs hsdq
          rcases hs.dvd_mul.mp hsdq with hsd | hsq
          · exact hd_prime_ge s hs hsd
          · have hseq : s = q := (Nat.prime_dvd_prime_iff_eq hs hqp).mp hsq
            omega
        · apply hobs_of_mod (d * q)
          · exact le_trans hqk_ge (Nat.le_mul_of_pos_left q hd_pos)
          · have hmod_mul : d * q ≡ d * m' [MOD d * M'] := hmod_mul_left d q m' M' hqmod
            rw [← hm_eq, ← hM_eq] at hmod_mul
            exact hmod_mul
        · rw [hprime_len_mul (Nat.ne_of_gt hd_pos) (Nat.ne_of_gt hqp.pos),
            Nat.primeFactorsList_prime hqp]
          simp only [List.length_singleton]
          exact hbound.2 hd_lt_M
  · have h2i_pos : 0 < 2 ^ i := Nat.pow_pos (by omega)
    have h3j_pos : 0 < 3 ^ j := Nat.pow_pos (by omega)
    let cyc (c : ℕ) (hc : 0 < c) (hck : c ≤ k) (x : Fin k) : Fin k :=
      if x.val < c then ⟨(x.val + 1) % c, lt_of_lt_of_le (Nat.mod_lt _ hc) hck⟩ else x
    have hcyc_iter : ∀ (c : ℕ) (hc : 0 < c) (hck : c ≤ k) (d : ℕ),
        iter (cyc c hc hck) ⟨0, lt_of_lt_of_le hc hck⟩ d =
          ⟨d % c, lt_of_lt_of_le (Nat.mod_lt _ hc) hck⟩ := by
      intro c hc hck d
      induction d with
      | zero =>
        apply Fin.ext
        change 0 = 0 % c
        simp
      | succ d ih =>
        change cyc c hc hck (iter (cyc c hc hck) ⟨0, lt_of_lt_of_le hc hck⟩ d) = _
        rw [ih]
        apply Fin.ext
        have hlt : d % c < c := Nat.mod_lt d hc
        simp only [cyc, hlt, ↓reduceIte]
        exact Nat.mod_add_mod d c 1
    let f := cyc (2 ^ i) h2i_pos h2i
    let g := cyc (3 ^ j) h3j_pos h3j
    let u : Fin k := ⟨0, lt_of_lt_of_le h2i_pos h2i⟩
    let v : Fin k := ⟨0, lt_of_lt_of_le h3j_pos h3j⟩
    let m := 2 ^ i * 3 ^ j
    have h2i_ge2 : 2 ≤ 2 ^ i := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi_pos
    have h3j_ge3 : 3 ≤ 3 ^ j := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hj_pos
    refine ⟨f, g, u, v, 2, m, Nat.prime_two, ?_, ?_⟩
    · refine ⟨?_, fun q hq _ => hq.two_le⟩
      have : 2 * 1 ≤ 2 ^ i * 3 ^ j := Nat.mul_le_mul h2i_ge2 (by omega)
      omega
    · intro r hvr hobs
      have hobs' : (iter f u r, iter g v ((2 - 1) * r)) = (iter f u m, iter g v ((2 - 1) * m)) := hobs
      have h1 : (iter f u r).val = (iter f u m).val := congrArg (fun x => x.1.val) hobs'
      have h2 : (iter g v ((2 - 1) * r)).val = (iter g v ((2 - 1) * m)).val :=
        congrArg (fun x => x.2.val) hobs'
      simp only [show 2 - 1 = 1 by rfl, one_mul] at h2
      rw [hcyc_iter (2 ^ i) h2i_pos h2i r, hcyc_iter (2 ^ i) h2i_pos h2i m] at h1
      rw [hcyc_iter (3 ^ j) h3j_pos h3j r, hcyc_iter (3 ^ j) h3j_pos h3j m] at h2
      have hm1 : m % 2 ^ i = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
      have hm2 : m % 3 ^ j = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
      have hdvd1 : 2 ^ i ∣ r := Nat.dvd_of_mod_eq_zero (by simpa [hm1] using h1)
      have hdvd2 : 3 ^ j ∣ r := Nat.dvd_of_mod_eq_zero (by simpa [hm2] using h2)
      have hcop : (2 ^ i).Coprime (3 ^ j) := Nat.Coprime.pow i j (by norm_num)
      have hmdvd : m ∣ r := hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
      obtain ⟨c, hc⟩ := hmdvd
      have hc_ne : c ≠ 0 := by
        intro h0
        subst h0
        simp at hc
        have := hvr.1
        omega
      have hlen_2i : (2 ^ i).primeFactorsList.length = i := hprime_len_pow Nat.prime_two i
      have hlen_3j : (3 ^ j).primeFactorsList.length = j :=
        hprime_len_pow (by norm_num : Nat.Prime 3) j
      have hm_ne : m ≠ 0 := Nat.ne_of_gt (Nat.mul_pos h2i_pos h3j_pos)
      rw [hc, hprime_len_mul hm_ne hc_ne,
        hprime_len_mul (Nat.ne_of_gt h2i_pos) (Nat.ne_of_gt h3j_pos), hlen_2i, hlen_3j]
      omega
