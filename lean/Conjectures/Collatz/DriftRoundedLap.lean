import Mathlib

private theorem drift_gap_floor {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hne : ∀ n : ℕ, (n : ℝ) * v ≠ u) :
    ∃ n : ℕ, (n : ℝ) * v < u ∧ u < ((n : ℝ) + 1) * v := by
  refine ⟨⌊u / v⌋₊, ?_, ?_⟩
  · exact lt_of_le_of_ne ((le_div_iff₀ hv).mp (Nat.floor_le (div_nonneg hu.le hv.le))) (hne _)
  · exact (div_lt_iff₀ hv).mp (Nat.lt_floor_add_one (u / v))

private def DriftBracket (a : ℝ) (p q r s : ℤ) : Prop :=
  0 < q ∧ 0 < s ∧ q * r - p * s = 1 ∧
    0 < (q : ℝ) * a - p ∧ 0 < (r : ℝ) - (s : ℝ) * a

private theorem drift_bracket_large {a : ℝ} (ha : 1 < a) (ha' : a < 2)
    (hne : ∀ p q : ℤ, 0 < q → (q : ℝ) * a ≠ (p : ℝ)) (N : ℕ) :
    ∃ p q r s : ℤ, DriftBracket a p q r s ∧ (N : ℤ) < s := by
  induction N with
  | zero =>
    refine ⟨1, 1, 2, 1, ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩, by norm_num⟩
    · push_cast
      linarith
    · push_cast
      linarith
  | succ N ih =>
    obtain ⟨p, q, r, s, ⟨hq, hs, hdet, hu, hv⟩, hN⟩ := ih
    have hneq (n : ℕ) : (n : ℝ) * ((r : ℝ) - (s : ℝ) * a) ≠ (q : ℝ) * a - p := by
      intro he
      apply hne (p + (n : ℤ) * r) (q + (n : ℤ) * s) (by positivity)
      push_cast
      linear_combination -he
    obtain ⟨n, hlo, hhi⟩ := drift_gap_floor hu hv hneq
    refine ⟨p + (n : ℤ) * r, q + (n : ℤ) * s,
      p + ((n : ℤ) + 1) * r, q + ((n : ℤ) + 1) * s,
      ⟨by positivity, by positivity, ?_, ?_, ?_⟩, ?_⟩
    · linear_combination hdet
    · push_cast
      nlinarith only [hlo]
    · push_cast
      nlinarith only [hhi]
    · have hns : 0 ≤ (n : ℤ) * s := by positivity
      push_cast
      nlinarith only [hns, hN, (show 1 ≤ q by omega), (show 1 ≤ s by omega)]

private theorem drift_approx {a : ℝ} (ha : 1 < a) (ha' : a < 7 / 4)
    (hne : ∀ p q : ℤ, 0 < q → (q : ℝ) * a ≠ (p : ℝ)) (N : ℕ) :
    ∃ A K : ℕ, N < K ∧ 100 < K ∧ K < A ∧ A < 2 * K ∧ Nat.Coprime A K ∧
      0 < (A : ℝ) - (K : ℝ) * a ∧ ((A : ℝ) - (K : ℝ) * a) * (K : ℝ) < 1 := by
  obtain ⟨p, q, r, s, ⟨hq, hs, hdet, hu, hv⟩, hN⟩ :=
    drift_bracket_large ha (by linarith) hne (max N 100)
  have hneq (n : ℕ) : (n : ℝ) * ((q : ℝ) * a - p) ≠ (r : ℝ) - (s : ℝ) * a := by
    intro he
    apply hne (r + (n : ℤ) * p) (s + (n : ℤ) * q) (by positivity)
    push_cast
    linear_combination he
  obtain ⟨n, hlo, hhi⟩ := drift_gap_floor hv hu hneq
  let R : ℤ := r + (n : ℤ) * p
  let S : ℤ := s + (n : ℤ) * q
  have hS : 0 < S := by dsimp [S]; positivity
  have hlarg : (max N 100 : ℤ) < S := by
    have hnq : 0 ≤ (n : ℤ) * q := by positivity
    dsimp [S]
    omega
  have hRgap : 0 < (R : ℝ) - (S : ℝ) * a := by
    dsimp [R, S]
    push_cast
    nlinarith only [hlo]
  have hLgap : 0 < ((S + q : ℤ) : ℝ) * a - ((R + p : ℤ) : ℝ) := by
    dsimp [R, S]
    push_cast
    nlinarith only [hhi]
  have hdet' : (S + q) * R - (R + p) * S = 1 := by
    dsimp [R, S]
    linear_combination hdet
  have hSR : 0 < (S : ℝ) := by exact_mod_cast hS
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hRa : 0 < (R : ℝ) := by
    have hh := add_pos hRgap (mul_pos hSR (by linarith : 0 < a))
    linarith only [hh]
  have hR : 0 < R := by exact_mod_cast hRa
  have hprod : ((R : ℝ) - (S : ℝ) * a) * (S : ℝ) < 1 := by
    have he : ((S + q : ℤ) : ℝ) * (R : ℝ) - ((R + p : ℤ) : ℝ) * (S : ℝ) = 1 := by
      exact_mod_cast hdet'
    push_cast at he hLgap
    nlinarith only [he, mul_pos hSR hLgap, mul_pos hqR hRgap]
  let A := R.toNat
  let K := S.toNat
  have hAint : (A : ℤ) = R := Int.toNat_of_nonneg hR.le
  have hKint : (K : ℤ) = S := Int.toNat_of_nonneg hS.le
  have hAreal : (A : ℝ) = (R : ℝ) := by exact_mod_cast hAint
  have hKreal : (K : ℝ) = (S : ℝ) := by exact_mod_cast hKint
  have hNK : max N 100 < K := by
    have : ((max N 100 : ℕ) : ℤ) < (K : ℤ) := by
      rw [hKint, Nat.cast_max]
      simpa only [Nat.cast_ofNat] using hlarg
    exact_mod_cast this
  have h100 : 100 < K := (le_max_right N 100).trans_lt hNK
  have hk100 : (100 : ℝ) < K := by exact_mod_cast h100
  rw [← hAreal, ← hKreal] at hRgap hprod
  have hKA : K < A := by
    have : (K : ℝ) < A := by
      nlinarith only [hRgap, mul_pos (show 0 < (K : ℝ) by linarith only [hk100]) (sub_pos.mpr ha)]
    exact_mod_cast this
  have hAK : A < 2 * K := by
    have hd1 : (A : ℝ) - (K : ℝ) * a < 1 := by
      have hh := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K by linarith only [hk100]) hRgap.le
      linarith only [hh, hprod]
    have : (A : ℝ) < 2 * (K : ℝ) := by
      nlinarith only [hd1, hk100,
        mul_pos (show 0 < (K : ℝ) by linarith only [hk100]) (sub_pos.mpr ha')]
    exact_mod_cast this
  have hcop : Nat.Coprime A K := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one]
    apply Int.natCast_dvd_natCast.mp
    change ((A.gcd K : ℕ) : ℤ) ∣ (1 : ℤ)
    have hgdR : ((A.gcd K : ℕ) : ℤ) ∣ R := hAint ▸ Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left A K)
    have hgdS : ((A.gcd K : ℕ) : ℤ) ∣ S := hKint ▸ Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right A K)
    rw [← hdet']
    exact dvd_sub (dvd_mul_of_dvd_right hgdR _) (dvd_mul_of_dvd_right hgdS _)
  exact ⟨A, K, (le_max_left N 100).trans_lt hNK, h100, hKA, hAK, hcop, hRgap, hprod⟩

private theorem drift_log_bounds {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u - v) / u ≤ Real.log u - Real.log v ∧ Real.log u - Real.log v ≤ (u - v) / v := by
  have hup : ∀ {x y : ℝ}, 0 < x → 0 < y → Real.log x - Real.log y ≤ (x - y) / y := by
    intro x y hx hy
    rw [← Real.log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hy)
  refine ⟨?_, hup hu hv⟩
  have h := neg_le_neg (hup hv hu)
  rw [← neg_div, neg_sub, neg_sub] at h
  exact h

private theorem drift_reciprocal {u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hU : 1 ≤ 4 * t * u) (hV : 1 ≤ 4 * t * v) (he : |u - v| ≤ 10) :
    |1 / u - 1 / v| ≤ 160 * t ^ 2 := by
  have hp := mul_le_mul hU hV (by norm_num : (0 : ℝ) ≤ 1) (zero_le_one.trans hU)
  rw [show 1 / u - 1 / v = (v - u) / (u * v) by field_simp [hu.ne', hv.ne'],
    abs_div, abs_of_pos (mul_pos hu hv), abs_sub_comm v u, div_le_iff₀ (mul_pos hu hv)]
  nlinarith only [hp, he]

theorem Conjectures.Collatz.DriftRoundedLap : (by
  classical
  exact (let L : ℕ → ℝ := fun x => Real.log (x : ℝ) / Real.log 2; let a : ℝ := Real.log 3 / Real.log 2; ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ∃ A K : ℕ, N < K ∧ K < A ∧ A < 2 * K ∧ Nat.Coprime A K ∧ (let d := (A : ℝ) - (K : ℝ) * a; 0 < d ∧ d * (K : ℝ) < 1 ∧ ∃ x : ℕ → ℕ, (∀ i < K, 0 < x i ∧ x i % 2 = 1) ∧ (∀ i < K, ∀ j < K, i < j → x i < x j) ∧ (K : ℝ) ≤ C * d * (x 0 : ℝ) ∧ d * (x 0 : ℝ) ≤ C * (K : ℝ) ∧ (∀ i < K, |L (x i) - L (x 0) - (i : ℝ) / (K : ℝ)| * (K : ℝ) ≤ C * d) ∧ |(∑ i ∈ Finset.range K, (L (3 * x i + 1) - L (3 * x i))) - d| * (K : ℝ) ≤ C * d ^ 2 ∧ (let r : ℕ → ℕ := fun i => 2 ^ ((i + A) / K) * x ((i + A) % K); (∀ i < K, |3 * (x i : ℝ) + 1 - (r i : ℝ)| ≤ C) ∧ (∃ i < K, 3 * x i + 1 ≠ r i))))) := by
  classical
  let b := Real.log 2
  let a := Real.log 3 / b
  have hb0 : (1 : ℝ) / 2 ≤ b := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num [b] at h ⊢
    exact h
  have hb1 : b ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num [b] at h ⊢
    exact h
  have hb : 0 < b := by linarith
  have hba : b * a = Real.log 3 := by
    dsimp [a]
    field_simp [hb.ne'] <;> ring
  have ha : 1 < a := by
    dsimp [a]
    rw [lt_div_iff₀ hb, one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have ha' : a < 7 / 4 := by
    have hlog := Real.log_lt_log (show 0 < (3 : ℝ) ^ (4 : ℕ) by norm_num)
      (show (3 : ℝ) ^ (4 : ℕ) < 2 ^ (7 : ℕ) by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    dsimp [a]
    rw [div_lt_iff₀ hb]
    change Real.log 3 < 7 / 4 * Real.log 2
    linarith only [hlog]
  have hne (p q : ℤ) (hq : 0 < q) : (q : ℝ) * a ≠ (p : ℝ) := by
    intro he
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hp' : 0 < (p : ℝ) := he ▸ mul_pos hq' (by linarith : 0 < a)
    have hp : 0 < p := by exact_mod_cast hp'
    have hP : ((p.toNat : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hp.le)
    have hQ : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hq.le)
    have hE : ((q.toNat : ℕ) : ℝ) * Real.log 3 = ((p.toNat : ℕ) : ℝ) * Real.log 2 := by
      rw [hP, hQ, ← hba]
      change (q : ℝ) * (b * a) = (p : ℝ) * b
      linear_combination b * he
    have hpow := congrArg Real.exp hE
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hpow
    have hpow' : (3 : ℕ) ^ q.toNat = 2 ^ p.toNat := by exact_mod_cast hpow
    have hpN : p.toNat ≠ 0 := by omega
    exact (by decide : ¬ (2 : ℕ) ∣ 3)
      (Nat.prime_two.dvd_of_dvd_pow (hpow'.symm ▸ dvd_pow_self 2 hpN))
  refine ⟨1000, by norm_num, ?_⟩
  intro N
  obtain ⟨A, K, hN, h100, hKA, hAK, hcop, hd, hdk⟩ := drift_approx ha ha' hne N
  let k : ℝ := K
  let d : ℝ := (A : ℝ) - k * a
  let t := d / k
  change 0 < d at hd
  change d * k < 1 at hdk
  have hk100 : 100 < k := by
    change (100 : ℝ) < (K : ℝ)
    exact_mod_cast h100
  have hk : 0 < k := by linarith only [hk100]
  have hkN : 0 < K := by omega
  have ht : 0 < t := div_pos hd hk
  have htk : t * k = d := div_mul_cancel₀ d hk.ne'
  have hdsmall : d < 1 / 100 := by
    have h := mul_le_mul_of_nonneg_left hk100.le hd.le
    linarith only [h, hdk]
  have htsmall : t < 1 / 100 := by
    change d / k < 1 / 100
    rw [div_lt_iff₀ hk]
    linarith only [hk100, hdsmall]
  let w (i : ℕ) := Real.exp (b * ((i : ℝ) / k))
  have hwpos (i : ℕ) : 0 < w i := Real.exp_pos _
  have hw1 (i : ℕ) : 1 ≤ w i := Real.one_le_exp (by positivity)
  have hw2 (i : ℕ) (hi : i < K) : w i ≤ 2 := by
    have hi' : (i : ℝ) < k := by
      change (i : ℝ) < (K : ℝ)
      exact_mod_cast hi
    have h : (i : ℝ) / k ≤ 1 := (div_le_iff₀ hk).2 (by linarith only [hi'])
    have h' : b * ((i : ℝ) / k) ≤ b := by
      simpa using mul_le_mul_of_nonneg_left h hb.le
    exact (Real.exp_monotone h').trans_eq (Real.exp_log (by norm_num : (0 : ℝ) < 2))
  have hw0 : w 0 = 1 := by simp [w]
  let S := ∑ i ∈ Finset.range K, 1 / w i
  have hSlow : k / 2 ≤ S := by
    calc
      k / 2 = ∑ _i ∈ Finset.range K, (1 / 2 : ℝ) := by simp [k] <;> ring
      _ ≤ S := Finset.sum_le_sum fun i hi =>
        div_le_div_of_nonneg_left (by norm_num) (hwpos i) (hw2 i (Finset.mem_range.mp hi))
  have hShigh : S ≤ k := by
    calc
      S ≤ ∑ _i ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [div_le_iff₀ (hwpos i), one_mul]
        exact hw1 i
      _ = k := by simp [k]
  have hS : 0 < S := by linarith only [hSlow, hk]
  let s := S / (3 * b * d)
  have hs : 0 < s := by dsimp [s]; positivity
  have hscale : 3 * b * d * s = S := by
    dsimp [s]
    field_simp [hb.ne', hd.ne'] <;> ring
  have hsv : 3 * b * (t * s) = S / k := by
    apply (eq_div_iff hk.ne').2
    calc
      3 * b * (t * s) * k = 3 * b * (t * k) * s := by ring
      _ = S := by rw [htk, hscale]
  have hstlo : 1 / 6 ≤ t * s := by
    have hh : (1 : ℝ) / 2 ≤ S / k := (le_div_iff₀ hk).2 (by linarith only [hSlow])
    have hh' := mul_le_mul_of_nonneg_right hb1 (mul_pos ht hs).le
    nlinarith only [hh, hh', hsv]
  have hsthi : t * s ≤ 1 := by
    have hh : S / k ≤ 1 := (div_le_iff₀ hk).2 (by simpa using hShigh)
    have hh' := mul_le_mul_of_nonneg_right hb0 (mul_pos ht hs).le
    nlinarith only [hh, hh', hsv]
  let y (i : ℕ) := s * w i
  let x (i : ℕ) := 4 * ⌊y i / 4⌋₊ + 1
  let X (i : ℕ) : ℝ := x i
  have hy0 : y 0 = s := by simp [y, hw0]
  have hy (i : ℕ) : 0 < y i := mul_pos hs (hwpos i)
  have hyt (i : ℕ) : 1 / 6 ≤ t * y i := by
    have h := mul_le_mul_of_nonneg_left (hw1 i) (mul_pos ht hs).le
    dsimp [y]
    nlinarith only [hstlo, h]
  have hyt' (i : ℕ) (hi : i < K) : t * y i ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left (hw2 i hi) (mul_pos ht hs).le
    dsimp [y]
    nlinarith only [hsthi, h]
  have hx (i : ℕ) : 0 < X i := by
    change (0 : ℝ) < ((4 * ⌊y i / 4⌋₊ + 1 : ℕ) : ℝ)
    positivity
  have hround (i : ℕ) : |X i - y i| ≤ 3 := by
    have h1 := Nat.floor_le (show 0 ≤ y i / 4 by positivity)
    have h2 := Nat.lt_floor_add_one (y i / 4)
    change |((4 * ⌊y i / 4⌋₊ + 1 : ℕ) : ℝ) - y i| ≤ 3
    push_cast
    rw [abs_le]
    constructor <;> linarith only [h1, h2]
  have hroundT (i : ℕ) := (abs_le.mp (hround i))
  have hxt (i : ℕ) : 1 / 12 ≤ t * X i := by
    have h := mul_le_mul_of_nonneg_left (hroundT i).1 ht.le
    nlinarith only [h, hyt i, htsmall]
  have hxt0 : t * X 0 ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left (hroundT 0).2 ht.le
    rw [hy0] at h
    nlinarith only [h, hsthi, htsmall]
  have hsb : 6 * k < s * b := by
    have h := mul_le_mul_of_nonneg_right hstlo hk.le
    have hh : (1 / 6 : ℝ) * k ≤ d * s := by
      calc
        _ ≤ (t * s) * k := h
        _ = d * s := by rw [← htk]; ring
    have hh' := mul_lt_mul_of_pos_right (show 72 * d < 1 by linarith only [hdsmall]) hs
    have hh'' := mul_le_mul_of_nonneg_left hb0 hs.le
    nlinarith only [hh, hh', hh'']
  have hmono (i j : ℕ) (hij : i < j) : X i < X j := by
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
    have hdist : 1 ≤ (j : ℝ) - (i : ℝ) := by linarith only [hij']
    have hinc : b / k ≤ b * (((j : ℝ) - (i : ℝ)) / k) := by
      calc
        b / k = (b * 1) / k := by rw [mul_one]
        _ ≤ (b * ((j : ℝ) - (i : ℝ))) / k :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hb.le) hk.le
        _ = _ := mul_div_assoc _ _ _
    have he := Real.add_one_le_exp (b * (((j : ℝ) - (i : ℝ)) / k))
    have hyj : y j = y i * Real.exp (b * (((j : ℝ) - (i : ℝ)) / k)) := by
      dsimp [y, w]
      rw [mul_assoc, ← Real.exp_add]
      rw [show b * ((i : ℝ) / k) + b * (((j : ℝ) - (i : ℝ)) / k) =
        b * ((j : ℝ) / k) by ring]
    have hgap : 6 < y j - y i := by
      have hh := mul_le_mul_of_nonneg_left (show 1 + b / k ≤
        Real.exp (b * (((j : ℝ) - (i : ℝ)) / k)) by linarith only [hinc, he]) (hy i).le
      rw [← hyj] at hh
      have hsY : s ≤ y i := by
        simpa [y] using mul_le_mul_of_nonneg_left (hw1 i) hs.le
      have hh' := mul_le_mul_of_nonneg_right hsY (div_pos hb hk).le
      have hh'' : 6 < s * (b / k) := by
        rw [← mul_div_assoc, lt_div_iff₀ hk]
        exact hsb
      nlinarith only [hh, hh', hh'']
    linarith only [hgap, (hroundT i).2, (hroundT j).1]
  have hlog (i : ℕ) : |Real.log (X i) / b - Real.log (y i) / b| ≤ 72 * t := by
    obtain ⟨hl, hu⟩ := drift_log_bounds (hx i) (hy i)
    have hUpper : (X i - y i) / y i ≤ 36 * t := by
      rw [div_le_iff₀ (hy i)]
      nlinarith only [(hroundT i).2, hyt i]
    have hLower : -(36 * t) ≤ (X i - y i) / X i := by
      rw [le_div_iff₀ (hx i)]
      nlinarith only [(hroundT i).1, hxt i]
    rw [← sub_div, abs_div, abs_of_pos hb, div_le_iff₀ hb]
    have hh := mul_le_mul_of_nonneg_right hb0 ht.le
    rw [abs_le]
    constructor <;> nlinarith only [hl, hu, hUpper, hLower, hh]
  have hgrid (i : ℕ) : Real.log (y i) / b - Real.log (y 0) / b = (i : ℝ) / k := by
    rw [hy0]
    change Real.log (s * Real.exp (b * ((i : ℝ) / k))) / b - Real.log s / b = _
    rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp [hb.ne', hk.ne']
    <;> ring
  let L (m : ℕ) := Real.log (m : ℝ) / b
  have hlocal (i : ℕ) :
      |(L (3 * x i + 1) - L (3 * x i)) - (1 / (3 * y i)) / b| ≤ 320 * t ^ 2 := by
    have hu : 0 < 3 * X i := mul_pos (by norm_num) (hx i)
    have hu' : 0 < 3 * X i + 1 := add_pos hu (by norm_num)
    have hv : 0 < 3 * y i := mul_pos (by norm_num) (hy i)
    have hU : 1 ≤ 4 * t * (3 * X i) := by nlinarith only [hxt i]
    have hU' : 1 ≤ 4 * t * (3 * X i + 1) := by nlinarith only [hxt i, ht]
    have hV : 1 ≤ 4 * t * (3 * y i) := by nlinarith only [hyt i]
    have hE : |3 * X i - 3 * y i| ≤ 10 := by
      rw [abs_le]
      constructor <;> linarith only [(hroundT i).1, (hroundT i).2]
    have hE' : |3 * X i + 1 - 3 * y i| ≤ 10 := by
      rw [abs_le]
      constructor <;> linarith only [(hroundT i).1, (hroundT i).2]
    have h1 := abs_le.mp (drift_reciprocal hu hv hU hV hE)
    have h2 := abs_le.mp (drift_reciprocal hu' hv hU' hV hE')
    obtain ⟨hl, hh⟩ := drift_log_bounds hu' hu
    rw [show (3 * X i + 1) - 3 * X i = 1 by ring] at hl hh
    dsimp [L]
    push_cast
    change |(Real.log (3 * X i + 1) / b - Real.log (3 * X i) / b) -
      (1 / (3 * y i)) / b| ≤ _
    rw [← sub_div, ← sub_div, abs_div, abs_of_pos hb, div_le_iff₀ hb, abs_le]
    have hbT := mul_le_mul_of_nonneg_right hb0 (sq_nonneg t)
    constructor <;> nlinarith only [hl, hh, h1.2, h2.1, hbT]
  have hsum : (∑ i ∈ Finset.range K, (1 / (3 * y i)) / b) = d := by
    calc
      _ = ∑ i ∈ Finset.range K, (1 / w i) / (3 * b * s) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [y]
        field_simp [hb.ne', hs.ne', (hwpos i).ne']
        <;> ring
      _ = S / (3 * b * s) :=
        (Finset.sum_div (Finset.range K) (fun i => 1 / w i) (3 * b * s)).symm
      _ = d := by
        apply (div_eq_iff (by positivity : 3 * b * s ≠ 0)).2
        calc
          S = 3 * b * d * s := hscale.symm
          _ = d * (3 * b * s) := by ring
  refine ⟨A, K, hN, hKA, hAK, hcop, ⟨hd, hdk, x, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩⟩
  · intro i _
    dsimp [x]
    constructor <;> omega
  · intro i _ j _ hij
    have hh := hmono i j hij
    change (x i : ℝ) < (x j : ℝ) at hh
    exact_mod_cast hh
  · change k ≤ 1000 * d * X 0
    have hh := mul_le_mul_of_nonneg_right (hxt 0) hk.le
    have he : (t * X 0) * k = d * X 0 := by rw [← htk]; ring
    rw [he] at hh
    nlinarith only [hh, hk]
  · change d * X 0 ≤ 1000 * k
    have hh := mul_le_mul_of_nonneg_right hxt0 hk.le
    have he : (t * X 0) * k = d * X 0 := by rw [← htk]; ring
    rw [he] at hh
    linarith only [hh, hk]
  · intro i _
    change |Real.log (X i) / b - Real.log (X 0) / b - (i : ℝ) / k| * k ≤ 1000 * d
    have he : |Real.log (X i) / b - Real.log (X 0) / b - (i : ℝ) / k| ≤ 144 * t := by
      have h1 := abs_le.mp (hlog i)
      have h0 := abs_le.mp (hlog 0)
      rw [abs_le]
      constructor <;> linarith only [h1.1, h1.2, h0.1, h0.2, hgrid i]
    have hh := mul_le_mul_of_nonneg_right he hk.le
    calc
      _ ≤ (144 * t) * k := hh
      _ = 144 * d := by rw [← htk]; ring
      _ ≤ _ := by linarith
  · change |(∑ i ∈ Finset.range K, (L (3 * x i + 1) - L (3 * x i))) - d| * k ≤ 1000 * d ^ 2
    have he : |(∑ i ∈ Finset.range K, (L (3 * x i + 1) - L (3 * x i))) - d| ≤
        k * (320 * t ^ 2) := by
      rw [← hsum, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ i ∈ Finset.range K,
          |(L (3 * x i + 1) - L (3 * x i)) - (1 / (3 * y i)) / b| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range K, (320 * t ^ 2) := Finset.sum_le_sum fun i _ => hlocal i
        _ = k * (320 * t ^ 2) := by simp [k]
    calc
      _ ≤ (k * (320 * t ^ 2)) * k := mul_le_mul_of_nonneg_right he hk.le
      _ = 320 * d ^ 2 := by rw [← htk]; ring
      _ ≤ _ := by nlinarith only [sq_nonneg d]
  · intro i hi
    let q := (i + A) / K
    let j := (i + A) % K
    have hq : q ≤ 2 := by
      have hh : (i + A) / K < 3 := (Nat.div_lt_iff_lt_mul hkN).2 (by omega)
      change q < 3 at hh
      omega
    have hqj : k * (q : ℝ) + (j : ℝ) = (i : ℝ) + (A : ℝ) := by
      have hh : K * q + j = i + A := Nat.div_add_mod (i + A) K
      change (K : ℝ) * (q : ℝ) + (j : ℝ) = (i : ℝ) + (A : ℝ)
      exact_mod_cast hh
    have hdiv : (q : ℝ) + (j : ℝ) / k = (i : ℝ) / k + (A : ℝ) / k := by
      calc
        _ = ((q : ℝ) * k + (j : ℝ)) / k := by
          rw [add_div, mul_div_cancel_right₀ _ hk.ne']
        _ = ((i : ℝ) + (A : ℝ)) / k := by rw [mul_comm (q : ℝ) k, hqj]
        _ = _ := add_div _ _ _
    have hAt : (A : ℝ) / k = a + t := by
      apply (div_eq_iff hk.ne').2
      rw [add_mul, htk]
      dsimp [d]
      ring
    have hExp : (q : ℝ) * b + b * ((j : ℝ) / k) =
        b * ((i : ℝ) / k) + Real.log 3 + b * t := by
      calc
        _ = b * ((q : ℝ) + (j : ℝ) / k) := by ring
        _ = b * ((i : ℝ) / k + (a + t)) := by rw [hdiv, hAt]
        _ = _ := by linear_combination hba
    have hPow : Real.exp ((q : ℝ) * b) = (2 : ℝ) ^ q := by
      calc
        _ = Real.exp b ^ q := Real.exp_nat_mul b q
        _ = _ := by rw [show Real.exp b = 2 from Real.exp_log (by norm_num)]
    have hyrel : (2 : ℝ) ^ q * y j = 3 * y i * Real.exp (b * t) := by
      calc
        _ = s * Real.exp ((q : ℝ) * b + b * ((j : ℝ) / k)) := by
          rw [Real.exp_add, hPow]
          dsimp [y, w]
          ring
        _ = _ := by
          rw [hExp, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
          dsimp [y, w]
          ring
    have hf : 0 ≤ b * t := mul_nonneg hb.le ht.le
    have hf' : b * t ≤ t := by simpa using mul_le_mul_of_nonneg_right hb1 ht.le
    have her := Real.abs_exp_sub_one_le (x := b * t)
      (by rw [abs_of_nonneg hf]; linarith only [hf', htsmall])
    rw [abs_of_nonneg hf] at her
    have hyerr : |(2 : ℝ) ^ q * y j - 3 * y i| ≤ 12 := by
      rw [hyrel, show 3 * y i * Real.exp (b * t) - 3 * y i =
        (3 * y i) * (Real.exp (b * t) - 1) by ring, abs_mul,
        abs_of_nonneg (mul_nonneg (by norm_num) (hy i).le)]
      calc
        _ ≤ (3 * y i) * (2 * t) := mul_le_mul_of_nonneg_left
          (by linarith only [her, hf']) (mul_nonneg (by norm_num) (hy i).le)
        _ ≤ _ := by nlinarith only [hyt' i hi]
    have hpow2 : (2 : ℝ) ^ q ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) ^ (2 : ℕ) := pow_le_pow_right₀ (by norm_num) hq
        _ = _ := by norm_num
    have hxerr : |(2 : ℝ) ^ q * (X j - y j)| ≤ 12 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ q)]
      calc
        _ ≤ (2 : ℝ) ^ q * 3 := mul_le_mul_of_nonneg_left (hround j) (by positivity)
        _ ≤ _ := by linarith only [hpow2]
    change |3 * X i + 1 - ((2 ^ q * x j : ℕ) : ℝ)| ≤ 1000
    push_cast
    change |3 * X i + 1 - (2 : ℝ) ^ q * X j| ≤ 1000
    have h1 := abs_le.mp hyerr
    have h2 := abs_le.mp hxerr
    rw [abs_le]
    constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, (hroundT i).1, (hroundT i).2]
  · refine ⟨0, hkN, ?_⟩
    have hq : A / K = 1 := by
      have h1 : 1 ≤ A / K := (Nat.le_div_iff_mul_le hkN).2 (by omega)
      have h2 : A / K < 2 := (Nat.div_lt_iff_lt_mul hkN).2 (by omega)
      omega
    change 3 * x 0 + 1 ≠ 2 ^ ((0 + A) / K) * x ((0 + A) % K)
    simp only [zero_add, hq, pow_one]
    dsimp [x]
    omega
