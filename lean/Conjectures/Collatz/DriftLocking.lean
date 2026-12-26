import Mathlib

private theorem driftLocking_log_step (n m b : ℕ) (hn : 0 < n) (hb : 0 < b)
    (hm : b * n ≤ 2 * m) :
    Real.log (n : ℝ) / Real.log 2 + Real.log (b : ℝ) / Real.log 2 - 1 ≤
      Real.log (m : ℝ) / Real.log 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hm' : (b : ℝ) * n ≤ 2 * (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith [mul_pos hb' hn']
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (mul_pos hb' hn') hm'
  rw [Real.log_mul hb'.ne' hn'.ne', Real.log_mul (by norm_num) hmpos.ne'] at hl
  calc
    _ = (Real.log (n : ℝ) + Real.log (b : ℝ) - Real.log 2) / Real.log 2 := by
      rw [sub_div, add_div, div_self hlog.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hl]) hlog.le

private noncomputable def driftLocking_phase (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

private theorem driftLocking_phase_angle (t : ℝ) :
    driftLocking_phase t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  simp only [driftLocking_phase, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  ring

private theorem driftLocking_phase_add (s t : ℝ) :
    driftLocking_phase (s + t) = driftLocking_phase s * driftLocking_phase t := by
  simp [driftLocking_phase, mul_add, Complex.exp_add]

private theorem driftLocking_phase_pow (n : ℕ) (t : ℝ) :
    driftLocking_phase t ^ n = driftLocking_phase ((n : ℝ) * t) := by
  simp only [driftLocking_phase, ← Complex.exp_nat_mul, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  congr 1
  ring

private theorem driftLocking_phase_nat (n : ℕ) : driftLocking_phase (n : ℝ) = 1 := by
  rw [driftLocking_phase, Complex.ofReal_natCast,
    mul_comm (2 * (Real.pi : ℂ) * Complex.I) (n : ℂ)]
  exact Complex.exp_nat_mul_two_pi_mul_I n

private theorem driftLocking_phase_norm (t : ℝ) : ‖driftLocking_phase t‖ = 1 := by
  rw [driftLocking_phase_angle, Complex.norm_exp_ofReal_mul_I]

private theorem driftLocking_phase_re (t : ℝ) :
    (driftLocking_phase t).re = Real.cos (2 * Real.pi * t) := by
  rw [driftLocking_phase_angle, Complex.exp_ofReal_mul_I_re]

private theorem driftLocking_phase_dist (t : ℝ) :
    ‖driftLocking_phase t - 1‖ ≤ |2 * Real.pi * t| := by
  rw [driftLocking_phase_angle, mul_comm _ Complex.I]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t))

private theorem driftLocking_dvd (A K h : ℕ) (hA : 0 < A) :
    K ∣ h * A ↔ K / Nat.gcd A K ∣ h := by
  let g := Nat.gcd A K
  have hg : 0 < g := Nat.gcd_pos_of_pos_left K hA
  have hAg : (A / g) * g = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A K)
  have hKg : (K / g) * g = K := Nat.div_mul_cancel (Nat.gcd_dvd_right A K)
  have hcop : Nat.Coprime (K / g) (A / g) := (Nat.coprime_div_gcd_div_gcd hg).symm
  change K ∣ h * A ↔ K / g ∣ h
  calc
    _ ↔ ((K / g) * g ∣ (h * (A / g)) * g) := by rw [Nat.mul_assoc, hAg, hKg]
    _ ↔ (K / g ∣ h * (A / g)) := Nat.mul_dvd_mul_iff_right hg
    _ ↔ _ := hcop.dvd_mul_right

private theorem driftLocking_spectrum (s : Finset ℕ) (f : ℕ → ℕ) (w : ℂ)
    (θ : ℕ → ℝ) (v : ℝ) (hwn : ‖w‖ = 1)
    (hangle : ∀ i ∈ s, |2 * Real.pi * θ i| ≤ Real.pi * v) :
    let S : ℂ := ∑ i ∈ s, w ^ f i * driftLocking_phase (θ i)
    ((w = 1) → v ≤ 1 / 2 → (s.card : ℝ) * Real.cos (Real.pi * v) ≤ ‖S‖) ∧
    ((∑ i ∈ s, w ^ f i) = 0 → ‖S‖ ≤ Real.pi * v * (s.card : ℝ)) := by
  intro S
  constructor
  · intro hw hv
    have hπ : Real.pi * v ≤ Real.pi := by
      have hp := mul_le_mul_of_nonneg_left hv Real.pi_pos.le
      linarith only [hp, Real.pi_pos]
    calc
      (s.card : ℝ) * Real.cos (Real.pi * v) =
          ∑ i ∈ s, Real.cos (Real.pi * v) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, (w ^ f i * driftLocking_phase (θ i)).re := by
        apply Finset.sum_le_sum
        intro i hi
        have hc := Real.cos_le_cos_of_nonneg_of_le_pi
          (abs_nonneg _) hπ (hangle i hi)
        simpa only [hw, one_pow, one_mul, driftLocking_phase_re, Real.cos_abs] using hc
      _ = S.re := by simp only [S, Complex.re_sum]
      _ ≤ ‖S‖ := Complex.re_le_norm _
  · intro hzero
    have hdiff : S = ∑ i ∈ s, w ^ f i * (driftLocking_phase (θ i) - 1) := by
      simp only [S, mul_sub, mul_one, Finset.sum_sub_distrib, hzero, sub_zero]
    rw [hdiff]
    calc
      _ ≤ ∑ i ∈ s, ‖w ^ f i * (driftLocking_phase (θ i) - 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, Real.pi * v := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, norm_pow, hwn, one_pow, one_mul]
        exact (driftLocking_phase_dist (θ i)).trans (hangle i hi)
      _ = Real.pi * v * (s.card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem Conjectures.Collatz.DriftLocking : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); ∀ x A : ℕ, C x A → ∀ h : ℕ, 0 < h → (let k := W A x / Nat.gcd A (W A x); let v : ℝ := (h : ℝ) * D A x; let P : ℂ := ∑ i ∈ O A x, U (X i x) ^ h; ((k ∣ h) → v ≤ 1 / 2 → (W A x : ℝ) * Real.cos (Real.pi * v) ≤ ‖P‖) ∧ ((¬k ∣ h) → ‖P‖ ≤ Real.pi * v * (W A x : ℝ))))) := by
  classical
  intro T X O W C a D U x A hx h hh k v P
  obtain ⟨hxpos, hA, hcycle, _⟩ := hx
  let K : ℕ := W A x
  by_cases hK : K = 0
  · have hWzero : W A x = 0 := hK
    have hempty : O A x = ∅ := Finset.card_eq_zero.mp hWzero
    constructor
    · intro _ _
      simp [hWzero]
    · intro _
      simp [P, hempty, hWzero]
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have hT (n : ℕ) : 2 * T n = if n % 2 = 1 then 3 * n + 1 else n := by
    change 2 * (if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) = _
    by_cases he : n % 2 = 0
    · have ho : n % 2 ≠ 1 := by omega
      rw [ite_eq_left he, ite_eq_right ho]
      omega
    · have ho : n % 2 = 1 := by omega
      rw [ite_eq_right he, ite_eq_left ho]
      omega
  have hXpos (i : ℕ) : 0 < X i x := by
    induction i with
    | zero => exact hxpos
    | succ i ih =>
      change 0 < T (X i x)
      have ht := hT (X i x)
      split at ht <;> omega
  have hOstep (i : ℕ) : O (i + 1) x =
      if X i x % 2 = 1 then insert i (O i x) else O i x := by
    simp only [O, Finset.range_add_one, Finset.filter_insert]
  have hnew (i : ℕ) : i ∉ O i x := by
    intro hi
    change i ∈ (Finset.range i).filter (fun j => X j x % 2 = 1) at hi
    exact (Nat.lt_irrefl i) (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  have hWodd (i : ℕ) (hi : X i x % 2 = 1) : W (i + 1) x = W i x + 1 := by
    change (O (i + 1) x).card = (O i x).card + 1
    rw [hOstep, ite_eq_left hi, Finset.card_insert_of_notMem (hnew i)]
  have hWeven (i : ℕ) (hi : X i x % 2 ≠ 1) : W (i + 1) x = W i x := by
    change (O (i + 1) x).card = (O i x).card
    rw [hOstep, ite_eq_right hi]
  have hWmono : Monotone (fun i => W i x) := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases hi : X i x % 2 = 1
    · rw [hWodd i hi]
      exact Nat.le_succ _
    · rw [hWeven i hi]
  let L (n : ℕ) : ℝ := Real.log (n : ℝ) / Real.log 2
  let E (i : ℕ) : ℝ := L (X i x) - L x - a * (W i x : ℝ) + (i : ℝ)
  let δ : ℝ := D A x
  have hEmono : Monotone E := by
    apply monotone_nat_of_le_succ
    intro i
    have ht := hT (X i x)
    change 2 * X (i + 1) x = _ at ht
    by_cases hi : X i x % 2 = 1
    · rw [ite_eq_left hi] at ht
      have hl : L (X i x) + a - 1 ≤ L (X (i + 1) x) :=
        driftLocking_log_step _ _ 3 (hXpos i) (by decide) (by omega)
      dsimp only [E]
      simp only [hWodd i hi, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith only [hl]
    · rw [ite_eq_right hi] at ht
      have hl : L (X i x) - 1 ≤ L (X (i + 1) x) := by
        simpa only [L, Nat.cast_one, Real.log_one, zero_div, add_zero] using
          driftLocking_log_step (X i x) (X (i + 1) x) 1 (hXpos i) (by decide) (by omega)
      dsimp only [E]
      simp only [hWeven i hi, Nat.cast_add, Nat.cast_one]
      linarith only [hl]
  have hEzero : E 0 = 0 := by
    have hw : W 0 x = 0 := by simp [W, O]
    change L x - L x - a * (W 0 x : ℝ) + ((0 : ℕ) : ℝ) = 0
    simp [hw]
  have hEA : E A = δ := by
    change L (X A x) - L x - a * (W A x : ℝ) + (A : ℝ) =
      (A : ℝ) - a * (W A x : ℝ)
    rw [hcycle]
    ring
  have hElo (i : ℕ) : 0 ≤ E i := by
    rw [← hEzero]
    exact hEmono (Nat.zero_le i)
  have hEhi (i : ℕ) (hi : i ≤ A) : E i ≤ δ := by
    rw [← hEA]
    exact hEmono hi
  have hδ : 0 ≤ δ := hEA ▸ hElo A
  let b : ℝ := (A : ℝ) / (K : ℝ)
  let d : ℝ := δ / (K : ℝ)
  have hd : 0 ≤ d := div_nonneg hδ (Nat.cast_nonneg K)
  have hdK : d * (K : ℝ) = δ := div_mul_cancel₀ _ hKr
  have hb : b = a + d := by
    change (A : ℝ) / (K : ℝ) = a + ((A : ℝ) - a * (K : ℝ)) / (K : ℝ)
    field_simp [hKr] <;> ring
  have hweight (i : ℕ) (hi : i ≤ A) : d * (W i x : ℝ) ≤ δ := by
    rw [← hdK]
    have hw : (W i x : ℝ) ≤ (K : ℝ) := by exact_mod_cast (hWmono hi)
    exact mul_le_mul_of_nonneg_left hw hd
  let e (i : ℕ) : ℝ := E i - d * (W i x : ℝ)
  have hspread (i j : ℕ) (hi : i ≤ A) (hj : j ≤ A) : e i - e j ≤ δ := by
    rcases le_total i j with hij | hji
    · have hnonneg : 0 ≤ d * (W i x : ℝ) := mul_nonneg hd (Nat.cast_nonneg _)
      dsimp only [e]
      linarith only [hEmono hij, hweight j hj, hnonneg]
    · have hw : (W j x : ℝ) ≤ (W i x : ℝ) := by exact_mod_cast (hWmono hji)
      dsimp only [e]
      linarith only [hEhi i hi, hElo j, mul_le_mul_of_nonneg_left hw hd]
  have hidx (i : ℕ) (hi : i ∈ O A x) : i ≤ A := by
    change i ∈ (Finset.range A).filter (fun j => X j x % 2 = 1) at hi
    exact (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
  have hnonempty : (O A x).Nonempty := Finset.card_ne_zero.mp hK
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (O A x) e hnonempty
  let c : ℝ := e j + δ / 2
  let θ (i : ℕ) : ℝ := (h : ℝ) * (e i - c)
  have hangle (i : ℕ) (hi : i ∈ O A x) : |2 * Real.pi * θ i| ≤ Real.pi * v := by
    have he : |e i - c| ≤ δ / 2 := by
      apply abs_le.mpr
      dsimp only [c]
      constructor <;> linarith only [hmin i hi, hspread i j (hidx i hi) (hidx j hj)]
    have hp : 0 ≤ 2 * Real.pi * (h : ℝ) := by positivity
    calc
      _ = (2 * Real.pi * (h : ℝ)) * |e i - c| := by
        rw [show 2 * Real.pi * θ i = (2 * Real.pi * (h : ℝ)) * (e i - c) by
          dsimp only [θ]
          ring, abs_mul, abs_of_nonneg hp]
      _ ≤ (2 * Real.pi * (h : ℝ)) * (δ / 2) := mul_le_mul_of_nonneg_left he hp
      _ = _ := by
        change 2 * Real.pi * (h : ℝ) * (δ / 2) = Real.pi * ((h : ℝ) * δ)
        ring
  let w : ℂ := driftLocking_phase ((h : ℝ) * b)
  let S : ℂ := ∑ i ∈ O A x, w ^ W i x * driftLocking_phase (θ i)
  have hP : P = driftLocking_phase ((h : ℝ) * (L x + c)) * S := by
    dsimp only [P, S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change driftLocking_phase (L (X i x)) ^ h =
      driftLocking_phase ((h : ℝ) * (L x + c)) *
        (driftLocking_phase ((h : ℝ) * b) ^ W i x * driftLocking_phase (θ i))
    rw [driftLocking_phase_pow, driftLocking_phase_pow, ← driftLocking_phase_add,
      ← driftLocking_phase_add]
    have hL : L (X i x) + (i : ℝ) = L x + b * (W i x : ℝ) + e i := by
      dsimp only [e, E]
      rw [hb]
      ring
    have hang : (h : ℝ) * L (X i x) + ((h * i : ℕ) : ℝ) =
        (h : ℝ) * (L x + c) + ((W i x : ℝ) * ((h : ℝ) * b) + θ i) := by
      push_cast
      dsimp only [θ]
      linear_combination (h : ℝ) * hL
    rw [← hang, driftLocking_phase_add, driftLocking_phase_nat, mul_one]
  have hnorm : ‖P‖ = ‖S‖ := by
    rw [hP, norm_mul, driftLocking_phase_norm, one_mul]
  have hw1 : w = 1 ↔ k ∣ h := by
    have hw : w = Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * ((h * A : ℕ) : ℂ) / (K : ℂ)) := by
      dsimp only [w, b, driftLocking_phase]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Nat.cast_mul]
      congr 1
      ring
    rw [hw, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hK]
    exact driftLocking_dvd A K h hA
  have hwK : w ^ K = 1 := by
    change driftLocking_phase ((h : ℝ) * b) ^ K = 1
    rw [driftLocking_phase_pow]
    have hturn : (K : ℝ) * ((h : ℝ) * b) = ((h * A : ℕ) : ℝ) := by
      push_cast
      dsimp only [b]
      field_simp [hKr] <;> ring
    rw [hturn, driftLocking_phase_nat]
  have hgeom (t : ℕ) : (∑ i ∈ O t x, w ^ W i x) =
      ∑ j ∈ Finset.range (W t x), w ^ j := by
    induction t with
    | zero => simp [O, W]
    | succ t ih =>
      by_cases ht : X t x % 2 = 1
      · rw [hOstep, ite_eq_left ht, Finset.sum_insert (hnew t), hWodd t ht,
          Finset.sum_range_succ_comm, ih]
      · rw [hOstep, ite_eq_right ht, hWeven t ht, ih]
  have hspectrum := driftLocking_spectrum (O A x) (fun i => W i x) w θ v
    (driftLocking_phase_norm _) hangle
  constructor
  · intro hk hv
    rw [hnorm]
    exact hspectrum.1 (hw1.mpr hk) hv
  · intro hk
    have hwne : w ≠ 1 := fun hw => hk (hw1.mp hw)
    have hzero : (∑ i ∈ O A x, w ^ W i x) = 0 := by
      rw [hgeom]
      change (∑ j ∈ Finset.range K, w ^ j) = 0
      have hm := geom_sum_mul w K
      rw [hwK, sub_self] at hm
      exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hwne)
    rw [hnorm]
    exact hspectrum.2 hzero
