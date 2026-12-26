import Mathlib

theorem Conjectures.Collatz.ArcShiftClock : (by
  classical
  exact (let cyc := fun (K : ℕ) (x a : ℕ → ℕ) =>
      1 < K ∧ Set.InjOn x (Set.Iio K) ∧
      (∀ i < K, x i % 2 = 1 ∧ 0 < a i ∧
        2 ^ a i * x ((i + 1) % K) = 3 * x i + 1);
    ∀ (K h : ℕ) (x a : ℕ → ℕ), cyc K x a → 0 < h → h < K →
      ((Finset.range K).filter fun i => a i ≠ a ((i + h) % K)).card ≤ 2 →
      let A := ∑ i ∈ Finset.range K, a i;
      3 ^ K < 2 ^ A ∧ 4 ^ (K + 1) * (2 ^ A - 3 ^ K) ^ 2 < K ^ 2 * 3 ^ K * 4 ^ A)) := by
  classical
  intro cyc K h x a hc hh hhK hm
  change 1 < K ∧ Set.InjOn x (Set.Iio K) ∧
    (∀ i < K, x i % 2 = 1 ∧ 0 < a i ∧
      2 ^ a i * x ((i + 1) % K) = 3 * x i + 1) at hc
  obtain ⟨hK, hx, hs⟩ := hc
  let A := ∑ i ∈ Finset.range K, a i
  change 3 ^ K < (2 : ℕ) ^ A ∧
    4 ^ (K + 1) * (2 ^ A - 3 ^ K) ^ 2 < K ^ 2 * 3 ^ K * 4 ^ A
  have hKp : 0 < K := by omega
  let s (i : ℕ) := (i + 1) % K
  let rot (c j : ℕ) := (c + j) % K
  have hrot (c j : ℕ) : rot c j < K := Nat.mod_lt _ hKp
  have hsucc (c j : ℕ) : rot c (j + 1) = s (rot c j) := by
    simp only [rot, s, Nat.mod_add_mod, Nat.add_assoc]
  have hcomm (i : ℕ) : rot (s i) h = s (rot i h) := by
    simp only [rot, s, Nat.mod_add_mod, Nat.add_right_comm]
  have hwrap (n : ℕ) (hn : K ≤ n) (hn' : n < K + K) : n % K = n - K := by
    rw [Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt (show n - K < K by omega)]
  have hreach (c i : ℕ) (hc : c < K) (hi : i < K) :
      ∃ j < K, rot c j = i := by
    by_cases hci : c ≤ i
    · refine ⟨i - c, by omega, ?_⟩
      change (c + (i - c)) % K = i
      rw [show c + (i - c) = i by omega, Nat.mod_eq_of_lt hi]
    · refine ⟨K - c + i, by omega, ?_⟩
      change (c + (K - c + i)) % K = i
      rw [hwrap _ (by omega) (by omega)]
      omega
  have hinj (c j k : ℕ) (hj : j < K) (hk : k < K) (he : rot c j = rot c k) :
      j = k :=
    (Nat.ModEq.add_left_cancel' c (show c + j ≡ c + k [MOD K] from he)).eq_of_lt_of_lt hj hk
  have hstep (i : ℕ) (hi : i < K) : 2 ^ a i * x (s i) = 3 * x i + 1 :=
    (hs i hi).2.2
  let d (i : ℕ) := Nat.dist (x i) (x (rot i h)) / 2
  have hd (i : ℕ) (hi : i < K) : Nat.dist (x i) (x (rot i h)) = 2 * d i := by
    have ho := (hs i hi).1
    have ho' := (hs (rot i h) (hrot i h)).1
    simp only [d, Nat.dist]
    omega
  have hdp (i : ℕ) (hi : i < K) : 0 < d i := by
    by_contra! hz
    have he : Nat.dist (x i) (x (rot i h)) = 0 := by rw [hd i hi]; omega
    have hei : i = rot i h := hx hi (hrot i h) (Nat.eq_of_dist_eq_zero he)
    have hzero : rot i 0 = i := by simp [rot, Nat.mod_eq_of_lt hi]
    have heh := hinj i 0 h hKp hhK (hzero.trans hei)
    omega
  have hmatch (i : ℕ) (hi : i < K) (he : a i = a (rot i h)) :
      2 ^ a i * d (s i) = 3 * d i := by
    have heq : 2 ^ a i * Nat.dist (x (s i)) (x (rot (s i) h)) =
        3 * Nat.dist (x i) (x (rot i h)) := by
      rw [hcomm, ← Nat.dist_mul_left, hstep i hi, he,
        hstep (rot i h) (hrot i h), Nat.dist_add_add_right, Nat.dist_mul_left]
    rw [hd (s i) (Nat.mod_lt _ hKp), hd i hi] at heq
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (2 : ℕ) by decide)
    calc
      (2 ^ a i * d (s i)) * 2 = 2 ^ a i * (2 * d (s i)) := by ac_rfl
      _ = 3 * (2 * d i) := heq
      _ = (3 * d i) * 2 := by ac_rfl
  have harc (c n : ℕ) (he : ∀ j < n, a (rot c j) = a (rot (rot c j) h)) :
      3 ^ n ∣ d (rot c n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := ih (fun j hj => he j (by omega))
      have hz := hmatch (rot c n) (hrot c n) (he n (by omega))
      have hdiv : 3 ^ (n + 1) ∣ 2 ^ a (rot c n) * d (rot c (n + 1)) := by
        rw [hsucc, hz, pow_succ, mul_comm (3 ^ n) 3]
        exact Nat.mul_dvd_mul_left 3 hn
      exact ((show Nat.Coprime 3 2 by decide).pow (n + 1) (a (rot c n))).dvd_of_dvd_mul_left hdiv
  let E := (Finset.range K).filter fun i => a i ≠ a (rot i h)
  have hE : E.card ≤ 2 := hm
  obtain ⟨S, hES, hSK, hSc⟩ := Finset.exists_subsuperset_card_eq
    (show E ⊆ Finset.range K from Finset.filter_subset _ _) hE
    (show 2 ≤ (Finset.range K).card by
      rw [Finset.card_range]
      omega)
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hSc
  have hp : p < K := Finset.mem_range.mp (hSK (by simp))
  have hq : q < K := Finset.mem_range.mp (hSK (by simp))
  have hcover (i : ℕ) (hi : i < K) (hne : a i ≠ a (rot i h)) : i = p ∨ i = q := by
    have hiE : i ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hne⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hES hiE
  obtain ⟨u, v, huv, hvK, huvcover⟩ :
      ∃ u v : ℕ, u < v ∧ v < K ∧ ∀ i < K, a i ≠ a (rot i h) → i = u ∨ i = v := by
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact ⟨p, q, hlt, hq, hcover⟩
    · exact ⟨q, p, hgt, hp, fun i hi he => (hcover i hi he).symm⟩
  let n₁ := v - u - 1
  let n₂ := K + u - v - 1
  let N := K - 2
  have hlen : n₁ + n₂ = N := by dsimp [n₁, n₂, N]; omega
  have hKN : K = N + 2 := by dsimp [N]; omega
  have hKN' : K - 1 = N + 1 := by omega
  let i₁ := rot (u + 1) n₁
  let i₂ := rot (v + 1) n₂
  have hg₁ : 3 ^ n₁ ≤ d i₁ := by
    apply Nat.le_of_dvd (hdp i₁ (hrot _ _))
    apply harc
    intro j hj
    have hb : u < u + 1 + j ∧ u + 1 + j < v := by dsimp [n₁] at hj; omega
    have he : rot (u + 1) j = u + 1 + j := Nat.mod_eq_of_lt (by omega)
    by_contra hne
    rcases huvcover _ (hrot _ _) hne with hu | hv <;> omega
  have hg₂ : 3 ^ n₂ ≤ d i₂ := by
    apply Nat.le_of_dvd (hdp i₂ (hrot _ _))
    apply harc
    intro j hj
    have hb : v + 1 + j < K + u := by dsimp [n₂] at hj; omega
    by_contra hne
    have hhit := huvcover _ (hrot _ _) hne
    by_cases ht : v + 1 + j < K
    · have he : rot (v + 1) j = v + 1 + j := Nat.mod_eq_of_lt ht
      rcases hhit with hu | hv <;> omega
    · have he : rot (v + 1) j = v + 1 + j - K := hwrap _ (by omega) (by omega)
      rcases hhit with hu | hv <;> omega
  have hnonempty : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hKp⟩
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image (Finset.range K) x hnonempty
  have hlK := Finset.mem_range.mp hl
  let X (i : ℕ) : ℚ := x i
  let m : ℚ := X l
  have hx1 (i : ℕ) (hi : i < K) : 1 ≤ X i := by
    have ho := (hs i hi).1
    change (1 : ℚ) ≤ (x i : ℚ)
    exact_mod_cast (show 1 ≤ x i by omega)
  have hm1 : 1 ≤ m := hx1 l hlK
  have hmp : 0 < m := zero_lt_one.trans_le hm1
  have hmin' (i : ℕ) (hi : i < K) : m ≤ X i := by
    change (x l : ℚ) ≤ (x i : ℚ)
    exact_mod_cast hmin i (Finset.mem_range.mpr hi)
  have hstepQ (i : ℕ) (hi : i < K) : (2 : ℚ) ^ a i * X (s i) = 3 * X i + 1 := by
    dsimp only [X]
    exact_mod_cast hstep i hi
  have hgrowth (i : ℕ) (hi : i < K) : X (s i) + 1 ≤ (3 / 2 : ℚ) * (X i + 1) := by
    have hpow : (2 : ℚ) ≤ 2 ^ a i := by
      simpa only [pow_one] using (pow_le_pow_right₀ (show (1 : ℚ) ≤ 2 by norm_num)
        (show 1 ≤ a i from (hs i hi).2.1))
    have hs0 : 0 ≤ X (s i) := zero_le_one.trans (hx1 _ (Nat.mod_lt _ hKp))
    have hmul := mul_le_mul_of_nonneg_right hpow hs0
    linarith only [hmul, hstepQ i hi]
  have hiter (j : ℕ) : X (rot l j) + 1 ≤ (3 / 2 : ℚ) ^ j * (m + 1) := by
    induction j with
    | zero => simp [rot, Nat.mod_eq_of_lt hlK, m]
    | succ j ih =>
      rw [hsucc, pow_succ]
      calc
        _ ≤ (3 / 2 : ℚ) * (X (rot l j) + 1) := hgrowth _ (hrot _ _)
        _ ≤ (3 / 2 : ℚ) * ((3 / 2 : ℚ) ^ j * (m + 1)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by ring
  let C : ℚ := 2 ^ (K - 1)
  let B : ℚ := 3 ^ (K - 1) * (m + 1)
  have hCp : 0 < C := by dsimp [C]; positivity
  have hBp : 0 < B := by dsimp [B]; positivity
  have hhigh (i : ℕ) (hi : i < K) : C * (X i + 1) ≤ B := by
    obtain ⟨j, hj, he⟩ := hreach l i hlK hi
    have hw := hiter j
    rw [he] at hw
    have hp' := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1 : ℚ) ≤ 3 / 2 by norm_num)
        (show j ≤ K - 1 by omega)) (show 0 ≤ m + 1 by positivity)
    have hw' := hw.trans hp'
    rw [div_pow, div_mul_eq_mul_div] at hw'
    have hdiv : X i + 1 ≤ B / C := hw'
    simpa only [mul_comm C] using (le_div_iff₀ hCp).mp hdiv
  have hgap (i : ℕ) (hi : i < K) : C * (2 * (d i : ℚ)) < B := by
    have hw : 2 * d i ≤ x i ∨ 2 * d i ≤ x (rot i h) := by
      rw [← hd i hi]
      unfold Nat.dist
      omega
    rcases hw with hw | hw
    · have hw' : (2 : ℚ) * d i ≤ (x i : ℚ) := by exact_mod_cast hw
      have ht : 2 * (d i : ℚ) < X i + 1 :=
        lt_of_le_of_lt hw' (lt_add_of_pos_right _ zero_lt_one)
      exact (mul_lt_mul_of_pos_left ht hCp).trans_le (hhigh i hi)
    · have hw' : (2 : ℚ) * d i ≤ (x (rot i h) : ℚ) := by exact_mod_cast hw
      have ht : 2 * (d i : ℚ) < X (rot i h) + 1 :=
        lt_of_le_of_lt hw' (lt_add_of_pos_right _ zero_lt_one)
      exact (mul_lt_mul_of_pos_left ht hCp).trans_le (hhigh _ (hrot _ _))
  have hgg : (3 : ℚ) ^ N ≤ (d i₁ : ℚ) * (d i₂ : ℚ) := by
    rw [← hlen, pow_add]
    exact mul_le_mul (by exact_mod_cast hg₁) (by exact_mod_cast hg₂) (by positivity) (by positivity)
  have hbound : C ^ 2 * (4 * (3 : ℚ) ^ N) < B ^ 2 := by
    have hp₂ : 0 < (d i₂ : ℚ) := by exact_mod_cast hdp i₂ (hrot _ _)
    calc
      _ = (4 * C ^ 2) * (3 : ℚ) ^ N := by ring
      _ ≤ (4 * C ^ 2) * ((d i₁ : ℚ) * (d i₂ : ℚ)) :=
        mul_le_mul_of_nonneg_left hgg (by positivity)
      _ = (C * (2 * (d i₁ : ℚ))) * (C * (2 * (d i₂ : ℚ))) := by ring
      _ < B * (C * (2 * (d i₂ : ℚ))) :=
        mul_lt_mul_of_pos_right (hgap i₁ (hrot _ _)) (by positivity)
      _ < B ^ 2 := by
        rw [pow_two]
        exact mul_lt_mul_of_pos_left (hgap i₂ (hrot _ _)) hBp
  have hheight : (4 : ℚ) ^ K < (3 : ℚ) ^ K * (m + 1) ^ 2 := by
    have hpow : (4 : ℚ) ^ N = ((2 : ℚ) ^ N) ^ 2 := by
      rw [pow_two, ← mul_pow] <;> norm_num
    refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ (3 : ℚ) ^ N by positivity)
    calc
      (3 : ℚ) ^ N * 4 ^ K = C ^ 2 * (4 * 3 ^ N) := by
        dsimp only [C]
        rw [hKN', hKN, pow_add (4 : ℚ) N 2, hpow, pow_succ (2 : ℚ) N]
        ring
      _ < B ^ 2 := hbound
      _ = (3 : ℚ) ^ N * (3 ^ K * (m + 1) ^ 2) := by
        dsimp only [B]
        rw [hKN', hKN, pow_succ (3 : ℚ) N, pow_add (3 : ℚ) N 2]
        ring
  let P : ℚ := 2 ^ A
  let Q : ℚ := 3 ^ K
  let r (i : ℕ) : ℚ := (3 * X i) / (3 * X i + 1)
  let R : ℚ := ∏ i ∈ Finset.range K, r i
  let Z : ℚ := ∏ i ∈ Finset.range K, X i
  have hP : 0 < P := by dsimp [P]; positivity
  have hZ : 0 < Z := Finset.prod_pos fun i hi => zero_lt_one.trans_le (hx1 i (Finset.mem_range.mp hi))
  have hrden (i : ℕ) : 0 < 3 * X i + 1 := by
    change (0 : ℚ) < 3 * (x i : ℚ) + 1
    positivity
  have hrp (i : ℕ) (hi : i < K) : 0 < r i := by
    have hXi : 0 < X i := zero_lt_one.trans_le (hx1 i hi)
    exact div_pos (mul_pos (by norm_num) hXi) (hrden i)
  have hrl (i : ℕ) : r i < 1 := by
    exact (div_lt_one (hrden i)).mpr (lt_add_of_pos_right _ zero_lt_one)
  have hperm : (∏ i ∈ Finset.range K, X (s i)) = Z := by
    change (∏ i ∈ Finset.range K, X (s i)) = ∏ i ∈ Finset.range K, X i
    refine Finset.prod_bij (fun i _ => s i) (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ hKp)) ?_ ?_ ?_
    · intro j hj k hk he
      exact hinj 1 j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
        (by simpa only [rot, s, Nat.add_comm] using he)
    · intro i hi
      obtain ⟨j, hj, he⟩ := hreach 1 i hK (Finset.mem_range.mp hi)
      exact ⟨j, Finset.mem_range.mpr hj, by simpa only [rot, s, Nat.add_comm] using he⟩
    · intros
      rfl
  have hden : (∏ i ∈ Finset.range K, (2 : ℚ) ^ a i * X (s i)) = P * Z := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hperm] <;> rfl
  have hlapZ : R * (P * Z) = Q * Z := by
    calc
      _ = R * ∏ i ∈ Finset.range K, (2 : ℚ) ^ a i * X (s i) := by rw [hden]
      _ = ∏ i ∈ Finset.range K, r i * ((2 : ℚ) ^ a i * X (s i)) := Finset.prod_mul_distrib.symm
      _ = ∏ i ∈ Finset.range K, 3 * X i := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [hstepQ i (Finset.mem_range.mp hi)]
        exact div_mul_cancel₀ _ (ne_of_gt (hrden i))
      _ = _ := by rw [Finset.prod_mul_distrib]; simp [Q, Z]
  have hlap : R * P = Q := by
    apply mul_right_cancel₀ (ne_of_gt hZ)
    simpa only [mul_assoc] using hlapZ
  have hR : R < 1 := by
    simpa [R] using (Finset.prod_lt_prod_of_nonempty₀
      (f := r) (g := fun _ => (1 : ℚ)) (s := Finset.range K)
      (fun i hi => hrp i (Finset.mem_range.mp hi)) (fun i _ => hrl i) hnonempty)
  have hQP : Q < P := by
    rw [← hlap]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hR hP
  let M : ℚ := 3 * m + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have herr (i : ℕ) (hi : i < K) : (1 - r i) * M ≤ 1 := by
    have hMi : M ≤ 3 * X i + 1 := by dsimp only [M]; linarith only [hmin' i hi]
    calc
      _ ≤ (1 - r i) * (3 * X i + 1) :=
        mul_le_mul_of_nonneg_left hMi (sub_nonneg.mpr (hrl i).le)
      _ = 1 := by
        rw [sub_mul, one_mul]
        change 3 * X i + 1 - ((3 * X i) / (3 * X i + 1)) * (3 * X i + 1) = 1
        rw [div_mul_cancel₀ _ (ne_of_gt (hrden i))]
        ring
  have hbudget (n : ℕ) (hn : n ≤ K) : (1 - ∏ i ∈ Finset.range n, r i) * M ≤ (n : ℚ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let T := ∏ i ∈ Finset.range n, r i
      have hT : T ≤ 1 := by
        apply Finset.prod_le_one₀
        · intro i hi
          have hi' := Finset.mem_range.mp hi
          exact (hrp i (by omega)).le
        · exact fun i _ => (hrl i).le
      have hnK : n < K := by omega
      have hterm : T * ((1 - r n) * M) ≤ 1 := by
        calc
          _ ≤ 1 * ((1 - r n) * M) :=
            mul_le_mul_of_nonneg_right hT (mul_nonneg (sub_nonneg.mpr (hrl n).le) hM)
          _ ≤ 1 := by simpa only [one_mul] using herr n hnK
      rw [Finset.prod_range_succ, Nat.cast_succ]
      change (1 - T * r n) * M ≤ (n : ℚ) + 1
      calc
        _ = (1 - T) * M + T * ((1 - r n) * M) := by ring
        _ ≤ _ := add_le_add (ih (by omega)) hterm
  have hscaled : (P - Q) * M ≤ (K : ℚ) * P := by
    have hb : (1 - R) * M ≤ (K : ℚ) := hbudget K le_rfl
    calc
      _ = ((1 - R) * M) * P := by rw [← hlap]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb hP.le
  have hD : 0 < P - Q := sub_pos.mpr hQP
  have hsmall : 2 * (m + 1) * (P - Q) ≤ (K : ℚ) * P := by
    have hMm : 2 * (m + 1) ≤ M := by dsimp only [M]; linarith only [hm1]
    calc
      _ ≤ M * (P - Q) := mul_le_mul_of_nonneg_right hMm hD.le
      _ ≤ _ := by rw [mul_comm M]; exact hscaled
  have hsq : (2 * (m + 1) * (P - Q)) ^ 2 ≤ ((K : ℚ) * P) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsmall 2
  have hP2 : P ^ 2 = (4 : ℚ) ^ A := by
    dsimp only [P]
    rw [pow_two, ← mul_pow] <;> norm_num
  have hfinal : (4 : ℚ) ^ (K + 1) * (P - Q) ^ 2 < (K : ℚ) ^ 2 * 3 ^ K * 4 ^ A := by
    calc
      _ = (4 : ℚ) ^ K * (4 * (P - Q) ^ 2) := by rw [pow_succ]; ring
      _ < (3 : ℚ) ^ K * (m + 1) ^ 2 * (4 * (P - Q) ^ 2) :=
        mul_lt_mul_of_pos_right hheight (by positivity)
      _ = (3 : ℚ) ^ K * (2 * (m + 1) * (P - Q)) ^ 2 := by ring
      _ ≤ (3 : ℚ) ^ K * ((K : ℚ) * P) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by rw [mul_pow, hP2]; ring
  have hnat : 3 ^ K < (2 : ℕ) ^ A := by
    exact_mod_cast (show (3 : ℚ) ^ K < (2 : ℚ) ^ A from hQP)
  refine ⟨hnat, ?_⟩
  have hcD : (((2 : ℕ) ^ A - 3 ^ K : ℕ) : ℚ) = P - Q := by
    rw [Nat.cast_sub hnat.le]
    push_cast <;> rfl
  rw [← hcD] at hfinal
  exact_mod_cast hfinal
