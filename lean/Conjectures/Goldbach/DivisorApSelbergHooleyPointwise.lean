import Mathlib
import Conjectures.Goldbach.FareyHyperbolaRectangles
import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.VanDerCorput
import Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality
import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.DyadicBlocks
import Conjectures.Goldbach.DivisorCountSubpower

open scoped BigOperators
open Finset

private noncomputable def divisorClass (X q : ℕ) (a : ZMod q) : ℝ :=
  ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ZMod q) = a), (n.divisors.card : ℝ)

private theorem class_int (X q : ℕ) (a : ℤ) :
    divisorClass X q (a : ZMod q) =
    ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (q : ℤ) ∣ (n : ℤ) - a),
      (n.divisors.card : ℝ) := by
  unfold divisorClass
  congr 1
  ext n
  simp only [mem_filter, and_congr_right_iff]
  intro _
  rw [← Int.cast_natCast n, ← sub_eq_zero, ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem class_card_le (X q : ℕ) [NeZero q] (a : ZMod q) :
    (((Icc 1 X).filter (fun n : ℕ => (n : ZMod q) = a)).card : ℝ) ≤
      (X : ℝ) / (q : ℝ) + 1 := by
  let s := (Icc 1 X).filter (fun n : ℕ => (n : ZMod q) = a)
  have hq : 0 < q := NeZero.pos q
  have hsub : ∀ n ∈ s, n / q ∈ range (X / q + 1) := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Icc.mp (mem_filter.mp hn).1).2))
  have hinj : ∀ n ∈ s, ∀ m ∈ s, n / q = m / q → n = m := by
    intro n hn m hm hdiv
    have hcast := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
    have hmod : Nat.mod n q = Nat.mod m q := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    calc
      n = Nat.mod n q + q * (n / q) := (Nat.mod_add_div n q).symm
      _ = Nat.mod m q + q * (m / q) := by rw [hmod, hdiv]
      _ = m := Nat.mod_add_div m q
  have hs : s.card ≤ X / q + 1 := by
    simpa only [card_range] using card_le_card_of_injOn (fun n => n / q) hsub hinj
  have hr : ((X / q : ℕ) : ℝ) ≤ (X : ℝ) / q := by
    apply (le_div_iff₀ (by exact_mod_cast hq)).mpr
    exact_mod_cast Nat.div_mul_le_self X q
  change (s.card : ℝ) ≤ _
  exact (show (s.card : ℝ) ≤ ((X / q : ℕ) : ℝ) + 1 by exact_mod_cast hs).trans
    (add_le_add_left hr 1)

private theorem class_nonneg (X q : ℕ) (a : ZMod q) : 0 ≤ divisorClass X q a := by
  unfold divisorClass
  positivity

private theorem class_le (X q : ℕ) [NeZero q] (a : ZMod q) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ n ∈ Icc 1 X, (n.divisors.card : ℝ) ≤ M) :
    divisorClass X q a ≤ M * ((X : ℝ) / (q : ℝ) + 1) := by
  unfold divisorClass
  calc
    _ ≤ ∑ _n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ZMod q) = a), M :=
      sum_le_sum fun n hn => h n (mem_filter.mp hn).1
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (class_card_le X q a) hM

private theorem sum_classes (X q : ℕ) [NeZero q] :
    ∑ a : (ZMod q)ˣ, divisorClass X q (a : ZMod q) =
    ∑ n ∈ (Icc 1 X).filter (fun n => n.Coprime q), (n.divisors.card : ℝ) := by
  classical
  simp only [divisorClass, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  by_cases h : n.Coprime q
  · let a : (ZMod q)ˣ := ZMod.unitOfCoprime n h
    have ha : (a : ZMod q) = n := ZMod.coe_unitOfCoprime n h
    rw [ite_eq_left h, sum_eq_single a]
    · simp [ha]
    · intro b _ hb
      have hne : (n : ZMod q) ≠ (b : ZMod q) := by
        intro he
        exact hb (Units.ext (he.symm.trans ha.symm))
      simp [hne]
    · simp
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro a _
    have hne : (n : ZMod q) ≠ (a : ZMod q) := by
      intro he
      apply h
      exact (ZMod.isUnit_iff_coprime n q).mp (he ▸ a.isUnit)
    simp [hne]

private theorem center_of_pairwise (X q : ℕ) [NeZero q] (a : (ZMod q)ˣ)
    (B : ℝ) (h : ∀ b : (ZMod q)ˣ, |divisorClass X q a - divisorClass X q b| ≤ B) :
    |divisorClass X q a -
        (1 / (q.totient : ℝ)) *
          ∑ n ∈ (Icc 1 X).filter (fun n => n.Coprime q), (n.divisors.card : ℝ)| ≤ B := by
  classical
  have hq : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : (Fintype.card (ZMod q)ˣ : ℝ) = q.totient := by
    exact_mod_cast ZMod.card_units_eq_totient q
  rw [← sum_classes]
  have heq :
      divisorClass X q a - (1 / (q.totient : ℝ)) * ∑ b : (ZMod q)ˣ, divisorClass X q b =
        (1 / (q.totient : ℝ)) *
          ∑ b : (ZMod q)ˣ, (divisorClass X q a - divisorClass X q b) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard]
    field_simp
  rw [heq, abs_mul, abs_of_pos (one_div_pos.mpr hq)]
  calc
    _ ≤ (1 / (q.totient : ℝ)) *
        ∑ b : (ZMod q)ˣ, |divisorClass X q a - divisorClass X q b| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (q.totient : ℝ)) * ∑ _b : (ZMod q)ˣ, B :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => h b) (by positivity)
    _ = B := by
      rw [sum_const, card_univ, nsmul_eq_mul, hcard]
      field_simp

private theorem large_modulus_bound (ε C : ℝ) (hε : 0 < ε) (hC : 0 < C)
    (hdivisor : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε)
    (X q : ℕ) (a : ℤ) (hX : 2 ≤ X) (hq : 1 ≤ q) (ha : Nat.Coprime a.natAbs q)
    (hlarge : (X : ℝ) ≤ (q : ℝ) * Real.sqrt (q : ℝ)) :
    |(∑ n ∈ (Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
          (n.divisors.card : ℝ)) -
       (1 / (Nat.totient q : ℝ)) *
         (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
           (n.divisors.card : ℝ))| ≤
        (2 * C) * (X : ℝ)^ε * (Real.sqrt (q : ℝ) + (X : ℝ)^(1/3 : ℝ)) := by
  have : NeZero q := ⟨by omega⟩
  have hau : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
    exact ha
  rw [← class_int, ← hau.unit_spec]
  let M : ℝ := C * (X : ℝ) ^ ε
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hw : ∀ n ∈ Icc 1 X, (n.divisors.card : ℝ) ≤ M := by
    intro n hn
    obtain ⟨hn1, hnX⟩ := mem_Icc.mp hn
    exact (hdivisor n (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnX) hε.le) hC.le)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqS : 1 ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hq)
  have hqD : (X : ℝ) / (q : ℝ) ≤ Real.sqrt (q : ℝ) := by
    apply (div_le_iff₀ hqR).mpr
    simpa only [mul_comm] using hlarge
  have hE : M * ((X : ℝ) / (q : ℝ) + 1) ≤
      (2 * C) * (X : ℝ)^ε * (Real.sqrt (q : ℝ) + (X : ℝ)^(1/3 : ℝ)) := by
    calc
      _ ≤ M * (2 * Real.sqrt (q : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hM
      _ = (2 * C) * (X : ℝ)^ε * Real.sqrt (q : ℝ) := by dsimp [M]; ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  refine (center_of_pairwise X q hau.unit _ ?_).trans hE
  intro b
  rw [abs_sub_le_iff]
  have h1 := class_le X q (hau.unit : ZMod q) M hM hw
  have h2 := class_le X q (b : ZMod q) M hM hw
  constructor <;> linarith [class_nonneg X q (hau.unit : ZMod q), class_nonneg X q b]

open scoped BigOperators
open Finset

private noncomputable def progressionCount (q : ℕ) (b : ℤ) (y : ℝ) : ℝ :=
  (((Icc 1 ⌊y⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ (n : ℤ) - b)).card : ℝ)

private theorem progression_floor (q : ℕ) (hq : 0 < q) (b : ℤ) (y : ℝ) (hy : 0 ≤ y) :
    progressionCount q b y = (⌊(y - b) / (q : ℝ)⌋ : ℝ) - (⌊-(b : ℝ) / (q : ℝ)⌋ : ℝ) := by
  let l : ℤ := ⌊-(b : ℝ) / (q : ℝ)⌋
  let u : ℤ := ⌊(y - b) / (q : ℝ)⌋
  let s := (Icc 1 ⌊y⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ (n : ℤ) - b)
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hlu : l ≤ u := by
    apply Int.floor_mono
    apply div_le_div_of_nonneg_right _ hqr.le
    linarith
  have hmem (n : ℕ) (k : ℤ) (hk : (n : ℤ) - b = q * k) :
      n ∈ s ↔ k ∈ Ioc l u := by
    have hkr : (n : ℝ) - (b : ℝ) = (q : ℝ) * k := by exact_mod_cast hk
    have hsub : (n : ℝ) = (k : ℝ) * q + b := by linarith
    have hP : 1 ≤ n ↔ l < k := by
      rw [show l = ⌊-(b : ℝ) / (q : ℝ)⌋ by rfl, Int.floor_lt, div_lt_iff₀ hqr]
      have hn : 1 ≤ n ↔ (0 : ℝ) < n := by
        norm_cast
      rw [hn, hsub]
      constructor <;> intro h <;> linarith
    have hQ : n ≤ ⌊y⌋₊ ↔ k ≤ u := by
      rw [Nat.le_floor_iff hy, show u = ⌊(y - b) / (q : ℝ)⌋ by rfl, Int.le_floor,
        le_div_iff₀ hqr, hsub]
      constructor <;> intro h <;> linarith
    change n ∈ (Icc 1 ⌊y⌋₊).filter _ ↔ _
    simp only [mem_filter, mem_Icc, mem_Ioc, hP, hQ, hk, dvd_mul_right, and_true]
  have hf (n : ℕ) (hn : n ∈ s) : ∃ k : ℤ, (n : ℤ) - b = q * k :=
    (mem_filter.mp hn).2
  classical
  let i (n : ℕ) (hn : n ∈ s) : ℤ := (hf n hn).choose
  have hi (n : ℕ) (hn : n ∈ s) : (n : ℤ) - b = q * i n hn :=
    (hf n hn).choose_spec
  have hc : s.card = (Ioc l u).card := by
    apply card_bij i
    · intro n hn
      exact (hmem n (i n hn) (hi n hn)).mp hn
    · intro n hn m hm heq
      have hn' := hi n hn
      rw [heq, ← hi m hm] at hn'
      omega
    · intro k hk
      have hk0 : (0 : ℝ) < (k : ℝ) * q + b := by
        have h := (Int.floor_lt.mp (mem_Ioc.mp hk).1)
        have h' := (div_lt_iff₀ hqr).mp h
        linarith
      have hz : 0 ≤ (q : ℤ) * k + b := by
        have hr : (0 : ℝ) ≤ (q : ℝ) * (k : ℝ) + (b : ℝ) := by linarith
        exact_mod_cast hr
      let n := ((q : ℤ) * k + b).toNat
      have hne : (n : ℤ) - b = q * k := by
        dsimp [n]
        rw [Int.toNat_of_nonneg hz, add_sub_cancel_right]
      have hn : n ∈ s := (hmem n k hne).mpr hk
      refine ⟨n, hn, ?_⟩
      apply mul_left_cancel₀ (show (q : ℤ) ≠ 0 by exact_mod_cast hq.ne')
      exact (hi n hn).symm.trans hne
  change (s.card : ℝ) = (u : ℝ) - (l : ℝ)
  rw [hc]
  exact_mod_cast Int.card_Ioc_of_le l u hlu

private theorem progression_fract (q : ℕ) (hq : 0 < q) (b : ℤ) (y : ℝ) (hy : 0 ≤ y) :
    progressionCount q b y =
      y / (q : ℝ) - Int.fract ((y - b) / (q : ℝ)) + Int.fract (-(b : ℝ) / (q : ℝ)) := by
  rw [progression_floor q hq b y hy, Int.fract, Int.fract]
  ring

open scoped BigOperators
open Finset

private def hyperbolaPairs (X q : ℕ) (a : ZMod q) : Finset (ℕ × ℕ) :=
  ((Icc 1 X).product (Icc 1 X)).filter fun p =>
    p.1 * p.2 ≤ X ∧ (p.1 : ZMod q) * (p.2 : ZMod q) = a

private theorem card_antidiagonal (n : ℕ) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  rw [← Nat.image_fst_divisorsAntidiagonal, card_image_of_injOn]
  intro p hp r hr he
  have hp' := Nat.mem_divisorsAntidiagonal.mp hp
  have hr' := Nat.mem_divisorsAntidiagonal.mp hr
  change p.1 = r.1 at he
  apply Prod.ext he
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p.1 by
    by_contra! h
    have hz : p.1 = 0 := by omega
    have heq := hp'.1
    simp only [hz, zero_mul] at heq
    exact hp'.2 heq.symm)
  rw [hp'.1, he, hr'.1]

private theorem class_eq_pairs (X q : ℕ) (a : ZMod q) :
    (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ZMod q) = a),
      (n.divisors.card : ℝ)) = (hyperbolaPairs X q a).card := by
  classical
  let s := hyperbolaPairs X q a
  let t := (Icc 1 X).filter (fun n : ℕ => (n : ZMod q) = a)
  let m (p : ℕ × ℕ) := p.1 * p.2
  have hmap : ∀ p ∈ s, m p ∈ t := by
    intro p hp
    obtain ⟨hp, hup, hcast⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos
      (mem_Icc.mp hp1).1 (mem_Icc.mp hp2).1, hup⟩, by simpa [m, Nat.cast_mul] using hcast⟩
  have hf (n : ℕ) (hn : n ∈ t) :
      s.filter (fun p => m p = n) = n.divisorsAntidiagonal := by
    obtain ⟨hn, hcast⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnX⟩ := mem_Icc.mp hn
    ext p
    simp only [s, hyperbolaPairs, mem_filter,
      m, Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, hne⟩
      have hp1 : 0 < p.1 := by
        by_contra! hle
        have hz : p.1 = 0 := by omega
        rw [hz] at h
        simp_all
      have hp2 : 0 < p.2 := by
        by_contra! hle
        have hz : p.2 = 0 := by omega
        rw [hz] at h
        simp_all
      have h1 : p.1 ≤ n := by calc
        p.1 = p.1 * 1 := by simp
        _ ≤ p.1 * p.2 := Nat.mul_le_mul_left _ hp2
        _ = n := h
      have h2 : p.2 ≤ n := by calc
        p.2 = 1 * p.2 := by simp
        _ ≤ p.1 * p.2 := Nat.mul_le_mul_right _ hp1
        _ = n := h
      refine ⟨⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp1, h1.trans hnX⟩,
        mem_Icc.mpr ⟨hp2, h2.trans hnX⟩⟩, h.le.trans hnX, ?_⟩, h⟩
      rw [← Nat.cast_mul, h, hcast]
  change ∑ n ∈ t, (n.divisors.card : ℝ) = (s.card : ℝ)
  calc
    _ = ∑ n ∈ t, ∑ _p ∈ s.filter (fun p => m p = n), (1 : ℝ) := by
      apply sum_congr rfl
      intro n hn
      simp [hf n hn, card_antidiagonal]
    _ = ∑ _p ∈ s, (1 : ℝ) := sum_fiberwise_of_maps_to hmap _
    _ = _ := by simp

private def hyperbolaHalf (X q : ℕ) (a : ZMod q) : Finset (ℕ × ℕ) :=
  (hyperbolaPairs X q a).filter fun p => p.1 ≤ X.sqrt

private def hyperbolaSquare (X q : ℕ) (a : ZMod q) : Finset (ℕ × ℕ) :=
  ((Icc 1 X.sqrt).product (Icc 1 X.sqrt)).filter fun p =>
    (p.1 : ZMod q) * (p.2 : ZMod q) = a

private theorem hyperbola_count (X q : ℕ) (a : ZMod q) :
    (hyperbolaPairs X q a).card + (hyperbolaSquare X q a).card =
      2 * (hyperbolaHalf X q a).card := by
  let s := hyperbolaPairs X q a
  let l := hyperbolaHalf X q a
  let r := s.filter fun p => p.2 ≤ X.sqrt
  have hswap (p : ℕ × ℕ) : p.swap ∈ r ↔ p ∈ l := by
    rcases p with ⟨x, y⟩
    simp only [l, r, s, hyperbolaHalf, hyperbolaPairs, Prod.swap, mem_filter]
    constructor
    · rintro ⟨⟨hp, hmul, hcast⟩, hx⟩
      obtain ⟨hy, hm⟩ := mem_product.mp hp
      exact ⟨⟨mem_product.mpr ⟨hm, hy⟩, by simpa only [mul_comm x y] using hmul,
        by simpa only [mul_comm (x : ZMod q) (y : ZMod q)] using hcast⟩, hx⟩
    · rintro ⟨⟨hp, hmul, hcast⟩, hx⟩
      obtain ⟨hm, hy⟩ := mem_product.mp hp
      exact ⟨⟨mem_product.mpr ⟨hy, hm⟩, by simpa only [mul_comm y x] using hmul,
        by simpa only [mul_comm (y : ZMod q) (x : ZMod q)] using hcast⟩, hx⟩
  have hcard : l.card = r.card := by
    apply card_bij (fun p _ => p.swap)
    · exact fun p hp => (hswap p).mpr hp
    · intro p _ t _ he
      exact congrArg Prod.swap he
    · intro p hp
      exact ⟨p.swap, (hswap p.swap).mp hp, Prod.swap_swap p⟩
  have hUnion : l ∪ r = s := by
    ext p
    simp only [l, r, s, hyperbolaHalf, mem_union, mem_filter]
    constructor
    · tauto
    · intro hp
      have hp' : p.1 * p.2 ≤ X := (mem_filter.mp hp).2.1
      by_cases hl : p.1 ≤ X.sqrt
      · exact Or.inl ⟨hp, hl⟩
      refine Or.inr ⟨hp, ?_⟩
      by_contra! h
      have hbig := Nat.mul_le_mul (Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hl)) (Nat.succ_le_iff.mpr h)
      have hsq := Nat.lt_succ_sqrt X
      nlinarith
  have hInter : l ∩ r = hyperbolaSquare X q a := by
    ext p
    simp only [l, r, s, hyperbolaHalf, hyperbolaSquare, hyperbolaPairs,
      mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨⟨hp, _, hc⟩, h3⟩, ⟨_, h4⟩⟩
      have h1 := (mem_Icc.mp (mem_product.mp hp).1).1
      have h2 := (mem_Icc.mp (mem_product.mp hp).2).1
      exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h1, h3⟩, mem_Icc.mpr ⟨h2, h4⟩⟩, hc⟩
    · rintro ⟨hp, hc⟩
      obtain ⟨h1, h3⟩ := mem_Icc.mp (mem_product.mp hp).1
      obtain ⟨h2, h4⟩ := mem_Icc.mp (mem_product.mp hp).2
      have hs := Nat.sqrt_le_self X
      have hm := (Nat.mul_le_mul h3 h4).trans (Nat.sqrt_le X)
      have hp' : p ∈ (Icc 1 X).product (Icc 1 X) :=
        mem_product.mpr ⟨mem_Icc.mpr ⟨h1, h3.trans hs⟩, mem_Icc.mpr ⟨h2, h4.trans hs⟩⟩
      exact ⟨⟨⟨hp', hm, hc⟩, h3⟩, ⟨hp', hm, hc⟩, h4⟩
  have he := card_union_add_card_inter l r
  rw [hUnion, hInter, ← hcard] at he
  change s.card + (hyperbolaSquare X q a).card = 2 * l.card
  omega

private noncomputable def hyperbolaRows (u : (ZMod q)ˣ) (R : ℕ) (Y : ℕ → ℝ) : ℝ :=
  ∑ m ∈ (Icc 1 R).filter (fun m => m.Coprime q),
    progressionCount q (((u : ZMod q) * (m : ZMod q)⁻¹).val : ℤ) (Y m)

private theorem row_condition [NeZero q] (u : (ZMod q)ˣ) (m n : ℕ) (hm : m.Coprime q) :
    (m : ZMod q) * (n : ZMod q) = (u : ZMod q) ↔
      (q : ℤ) ∣ (n : ℤ) - (((u : ZMod q) * (m : ZMod q)⁻¹).val : ℕ) := by
  have hm1 := ZMod.coe_mul_inv_eq_one m hm
  have hh : (q : ℤ) ∣ (n : ℤ) - (((u : ZMod q) * (m : ZMod q)⁻¹).val : ℕ) ↔
      (n : ZMod q) = (u : ZMod q) * (m : ZMod q)⁻¹ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_eq_zero]
  rw [hh]
  constructor
  · intro h
    rw [← h, mul_right_comm, hm1, one_mul]
  · intro h
    rw [h, mul_left_comm, hm1, mul_one]

private theorem card_row (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) (m K : ℕ) :
    ((((Icc 1 K).filter fun n : ℕ => (m : ZMod q) * (n : ZMod q) = u).card) : ℝ) =
      if m.Coprime q then
        progressionCount q (((u : ZMod q) * (m : ZMod q)⁻¹).val : ℤ) (K : ℝ)
      else 0 := by
  by_cases hm : m.Coprime q
  · rw [ite_eq_left hm, progressionCount, Nat.floor_natCast]
    congr 2
    ext n
    simp only [mem_filter, row_condition u m n hm]
  · rw [ite_eq_right hm]
    have hc (n : ℕ) : (m : ZMod q) * (n : ZMod q) ≠ (u : ZMod q) := by
      intro hn
      exact hm ((ZMod.isUnit_iff_coprime _ _).mp
        (isUnit_of_mul_isUnit_left (hn ▸ u.isUnit)))
    simp [hc]

private theorem hyperbolaHalf_rows (X q : ℕ) [NeZero q] (u : (ZMod q)ˣ) :
    ((hyperbolaHalf X q (u : ZMod q)).card : ℝ) =
      hyperbolaRows u X.sqrt (fun m => (X / m : ℕ)) := by
  classical
  let s := hyperbolaHalf X q (u : ZMod q)
  have hmap : ∀ p ∈ s, p.1 ∈ Icc 1 X.sqrt := by
    intro p hp
    obtain ⟨hP, hR⟩ := mem_filter.mp hp
    have hl := (mem_Icc.mp (mem_product.mp (mem_filter.mp hP).1).1).1
    exact mem_Icc.mpr ⟨hl, hR⟩
  have hswap (m : ℕ) (hm : m ∈ Icc 1 X.sqrt) :
      (s.filter (fun p => p.1 = m)).card =
        ((Icc 1 (X / m)).filter fun n : ℕ => (m : ZMod q) * (n : ZMod q) = u).card := by
    obtain ⟨hm1, hmR⟩ := mem_Icc.mp hm
    apply card_bij (fun p _ => p.2)
    · intro p hp
      obtain ⟨hp', he⟩ := mem_filter.mp hp
      obtain ⟨hP, _⟩ := mem_filter.mp hp'
      obtain ⟨hpX, hpM, hpC⟩ := mem_filter.mp hP
      have hn1 := (mem_Icc.mp (mem_product.mp hpX).2).1
      rw [he, mul_comm] at hpM
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, (Nat.le_div_iff_mul_le hm1).mpr hpM⟩, he ▸ hpC⟩
    · intro p hp r hr he
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm) he
    · intro n hn
      obtain ⟨hn', hc⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnM⟩ := mem_Icc.mp hn'
      have hmX := hmR.trans (Nat.sqrt_le_self X)
      have hnX := hnM.trans (Nat.div_le_self X m)
      have hMul : m * n ≤ X := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hm1).mp hnM
      exact ⟨(m, n), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hm1, hmX⟩, mem_Icc.mpr ⟨hn1, hnX⟩⟩, hMul, hc⟩,
        hmR⟩, rfl⟩, rfl⟩
  change (s.card : ℝ) = _
  calc
    _ = ∑ p ∈ s, (1 : ℝ) := by simp
    _ = ∑ m ∈ Icc 1 X.sqrt, ∑ _p ∈ s.filter (fun p => p.1 = m), (1 : ℝ) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one, hyperbolaRows, sum_filter]
      apply sum_congr rfl
      intro m hm
      rw [hswap m hm, card_row]

private theorem hyperbolaSquare_rows (X q : ℕ) [NeZero q] (u : (ZMod q)ˣ) :
    ((hyperbolaSquare X q (u : ZMod q)).card : ℝ) =
      hyperbolaRows u X.sqrt (fun _ => (X.sqrt : ℝ)) := by
  classical
  unfold hyperbolaSquare hyperbolaRows
  rw [← sum_boole]
  rw [Finset.product_eq_sprod]
  rw [sum_product]
  simp_rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_row, sum_filter]

private noncomputable def rowFraction (u : (ZMod q)ˣ) (R : ℕ) (Y : ℕ → ℝ) : ℝ :=
  ∑ m ∈ (Icc 1 R).filter (fun m => m.Coprime q),
    Int.fract ((Y m - (((u : ZMod q) * (m : ZMod q)⁻¹).val : ℝ)) / q)

private theorem row_fraction_difference (q R : ℕ) (hq : 0 < q)
    (u v : (ZMod q)ˣ) (Y : ℕ → ℝ) (hY : ∀ m, 0 ≤ Y m) :
    hyperbolaRows u R Y - hyperbolaRows v R Y =
      (rowFraction u R (fun _ => 0) - rowFraction v R (fun _ => 0)) -
      (rowFraction u R Y - rowFraction v R Y) := by
  unfold hyperbolaRows rowFraction
  simp_rw [progression_fract q hq _ _ (hY _), Int.cast_natCast, zero_sub, sum_add_distrib,
    sum_sub_distrib]
  ring

private theorem divisorClass_pairwise_rows (X q : ℕ) [NeZero q] (u v : (ZMod q)ˣ) :
    divisorClass X q u - divisorClass X q v =
      (rowFraction u X.sqrt (fun _ => 0) - rowFraction v X.sqrt (fun _ => 0)) +
        (rowFraction u X.sqrt (fun _ => (X.sqrt : ℝ)) -
          rowFraction v X.sqrt (fun _ => (X.sqrt : ℝ))) -
        2 * (rowFraction u X.sqrt (fun m => (X : ℝ) / m) -
          rowFraction v X.sqrt (fun m => (X : ℝ) / m)) := by
  have hh (a : (ZMod q)ˣ) :
      divisorClass X q a =
        2 * hyperbolaRows a X.sqrt (fun m => (X : ℝ) / m) -
          hyperbolaRows a X.sqrt (fun _ => (X.sqrt : ℝ)) := by
    have he := hyperbola_count X q (a : ZMod q)
    have hr : ((hyperbolaPairs X q a).card : ℝ) + ((hyperbolaSquare X q a).card : ℝ) =
        2 * ((hyperbolaHalf X q a).card : ℝ) := by exact_mod_cast he
    have hrow : hyperbolaRows a X.sqrt (fun m => (X / m : ℕ)) =
        hyperbolaRows a X.sqrt (fun m => (X : ℝ) / m) := by
      unfold hyperbolaRows
      apply sum_congr rfl
      intro m _
      unfold progressionCount
      rw [Nat.floor_div_natCast, Nat.floor_natCast, Nat.floor_natCast]
    rw [hyperbolaSquare_rows, hyperbolaHalf_rows, hrow] at hr
    unfold divisorClass
    rw [class_eq_pairs]
    linarith
  rw [hh u, hh v]
  have hUpper := row_fraction_difference q X.sqrt (NeZero.pos q) u v
    (fun m => (X : ℝ) / m) (by intros; positivity)
  have hFlat := row_fraction_difference q X.sqrt (NeZero.pos q) u v
    (fun _ => (X.sqrt : ℝ)) (by intros; positivity)
  linarith

open scoped BigOperators
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (t : ℂ) * Complex.I)

private theorem phase_mul (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_stdAddChar (q : ℕ) [NeZero q] (n : ℤ) :
    ZMod.stdAddChar (n : ZMod q) = phase ((n : ℝ) / (q : ℝ)) := by
  rw [ZMod.stdAddChar_coe, phase]
  congr 1
  push_cast
  ring

private theorem reciprocal_complete (q : ℕ) [NeZero q] (d : ℤ) (f : ℝ → ℝ)
    (s : Finset ℕ) (z : ℤ) :
    ∑ n ∈ s, phase (f n) * reciprocalPhase q d n =
      (q : ℂ)⁻¹ * ∑ k ∈ range q,
        (∑ n ∈ s, phase (f n - ((z + (k : ℤ) : ℤ) : ℝ) * (n : ℝ) / (q : ℝ))) *
          completeKloosterman q (((z + (k : ℤ) : ℤ) : ZMod q)) d := by
  classical
  have he : ∑ n ∈ s, phase (f n) * reciprocalPhase q d n =
      (q : ℂ)⁻¹ * ∑ m : ZMod q,
        ∑ n ∈ s, phase (f n) * (ZMod.stdAddChar (m * (n : ZMod q)) *
          completeKloosterman q (-m) d) := by
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro n _
    rw [reciprocalPhase_fourier, ← mul_assoc, mul_comm (phase (f n)), mul_assoc, ← mul_sum]
  rw [he]
  congr 1
  symm
  apply sum_bij (fun (k : ℕ) _ => -(((z + (k : ℤ) : ℤ) : ZMod q)))
  · intro k _
    exact mem_univ _
  · intro k hk l hl h
    have he : (k : ZMod q) = (l : ZMod q) := by
      push_cast at h
      exact add_left_cancel (neg_injective h)
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hk),
      ZMod.val_natCast_of_lt (mem_range.mp hl)] using congrArg ZMod.val he
  · intro m _
    let k := (-m - (z : ZMod q)).val
    refine ⟨k, mem_range.mpr (ZMod.val_lt _), ?_⟩
    push_cast
    rw [show (k : ZMod q) = -m - (z : ZMod q) by exact ZMod.natCast_zmod_val _]
    abel
  · intro k _
    simp only [neg_neg]
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro n _
    rw [← mul_assoc]
    congr 1
    have hc : -(((z + (k : ℤ) : ℤ) : ZMod q)) * (n : ZMod q) =
        (((-(z + (k : ℤ)) * (n : ℤ) : ℤ) : ZMod q)) := by push_cast; ring
    rw [hc, phase_stdAddChar, ← phase_mul]
    congr 1
    push_cast
    ring

private theorem reciprocal_complete_bound (q : ℕ) [NeZero q] (d : ℤ) (f : ℝ → ℝ)
    (s : Finset ℕ) (z : ℤ) :
    ‖∑ n ∈ s, phase (f n) * reciprocalPhase q d n‖ ≤
      ((q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) / Real.sqrt q) *
        ∑ k ∈ range q, ‖∑ n ∈ s, phase (f n - ((z + (k : ℤ) : ℤ) : ℝ) *
          (n : ℝ) / (q : ℝ))‖ := by
  rw [reciprocal_complete q d f s z, norm_mul, norm_inv, Complex.norm_natCast]
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  let U (k : ℕ) := ∑ n ∈ s, phase (f n - ((z + (k : ℤ) : ℤ) : ℝ) *
    (n : ℝ) / (q : ℝ))
  let K (k : ℕ) := completeKloosterman q (((z + (k : ℤ) : ℤ) : ZMod q)) d
  let C : ℝ := (q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q
  have hK (k : ℕ) : ‖K k‖ ≤ C := by
    refine (completeKloosterman_weil_zmod q _ d).trans ?_
    dsimp [C]
    gcongr
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (NeZero.pos q))
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
  change (q : ℝ)⁻¹ * ‖∑ k ∈ range q, U k * K k‖ ≤ _
  calc
    _ ≤ (q : ℝ)⁻¹ * ∑ k ∈ range q, ‖U k‖ * C := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK k) (norm_nonneg _)
    _ = _ := by
      rw [← sum_mul]
      change (q : ℝ)⁻¹ * ((∑ k ∈ range q, ‖U k‖) * C) =
        ((q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) / Real.sqrt q) *
          (∑ k ∈ range q, ‖U k‖)
      dsimp only [C]
      have hz : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
      generalize hs : (∑ k ∈ range q, ‖U k‖) = S
      field_simp [hq.ne', hz]
      ring_nf
      rw [Real.sq_sqrt hq.le]

open scoped BigOperators
open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

private noncomputable def reciprocalShift (A B x : ℝ) : ℝ := A / x - B * x

private theorem reciprocalShift_deriv (A B x : ℝ) (hx : 0 < x) :
    HasDerivAt (reciprocalShift A B) (- A / x ^ 2 - B) x := by
  unfold reciprocalShift
  have h := (((hasDerivAt_const x A).div (hasDerivAt_id x) hx.ne').sub
    ((hasDerivAt_id x).const_mul B))
  change HasDerivAt (fun y : ℝ => A / y - B * y) _ x at h
  convert h using 1
  simp

private theorem reciprocalShift_second (A B x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => - A / y ^ 2 - B) (2 * A / x ^ 3) x := by
  convert (((hasDerivAt_const x (-A)).div ((hasDerivAt_id x).pow 2)
    (pow_ne_zero 2 hx.ne')).sub (hasDerivAt_const x B)) using 1
  all_goals first | rfl | (simp [id]; field_simp)

private theorem reciprocalShift_deriv_mono {A B : ℝ} (hA : 0 ≤ A) :
    MonotoneOn (fun x : ℝ => -A / x ^ 2 - B) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  apply sub_le_sub_right
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hA (by positivity) (by gcongr)

private theorem reciprocalShift_second_bound (M N : ℕ) (hM : 1 ≤ M)
    (hN : M + 1 ≤ N) (h2M : N ≤ 2 * M) {A : ℝ} (hA : 0 < A) (B : ℝ) :
    ‖∑ n ∈ Ioc M N, Complex.exp (2 * Real.pi *
        (reciprocalShift A B (n : ℝ) : ℂ) * Complex.I)‖ ≤
      180 * (((N : ℝ) - M) * (A / (4 * (M : ℝ) ^ 3)) ^ (1 / 2 : ℝ) +
        (A / (4 * (M : ℝ) ^ 3)) ^ (-(1 / 2 : ℝ))) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let curvature := A / (4 * (M : ℝ) ^ 3)
  have hCurv : 0 < curvature := by dsimp [curvature]; positivity
  have ht0 (t : ℝ) (ht : t ∈ Set.Icc (M : ℝ) (N : ℝ)) : 0 < t := hMR.trans_le ht.1
  have hderiv := fun t ht => reciprocalShift_deriv A B t (ht0 t ht)
  have hsecond := fun t ht => reciprocalShift_second A B t (ht0 t ht)
  have hcont : ContinuousOn (fun t : ℝ => 2 * A / t ^ 3) (Set.Icc (M : ℝ) (N : ℝ)) :=
    continuousOn_const.div (continuous_id.pow 3).continuousOn
      (fun t ht => pow_ne_zero 3 (ht0 t ht).ne')
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (M : ℝ) (N : ℝ)) :
      curvature ≤ |2 * A / t ^ 3| ∧ |2 * A / t ^ 3| ≤ 8 * curvature := by
    have htpos := ht0 t ht
    have htM : t ≤ 2 * (M : ℝ) := ht.2.trans (by exact_mod_cast h2M)
    rw [abs_of_nonneg (by positivity)]
    constructor
    · dsimp [curvature]
      have he : A / (4 * (M : ℝ) ^ 3) = 2 * A / (2 * (M : ℝ)) ^ 3 := by
        field_simp
        ring
      rw [he]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    · dsimp [curvature]
      have he : 8 * (A / (4 * (M : ℝ) ^ 3)) = 2 * A / (M : ℝ) ^ 3 := by
        field_simp
        ring
      rw [he]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; exact ht.1)
  convert vanDerCorput_second_deriv hN hCurv (by norm_num : (1 : ℝ) ≤ 8)
    hderiv hsecond hcont hbound using 1; norm_num [curvature]

private theorem reciprocalShift_first_bound (M N q k J : ℕ) (hM : 1 ≤ M)
    (hN : M + 1 ≤ N) (hJk : J < k) (hkq : k < q) {A : ℝ} (hA : 0 ≤ A) (z : ℤ)
    (hD : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ),
      0 ≤ (q : ℝ) * (-A / t ^ 2) - (z : ℝ) ∧
      (q : ℝ) * (-A / t ^ 2) - (z : ℝ) ≤ (J : ℝ)) :
    ‖∑ n ∈ Icc (M + 1) N, Complex.exp (2 * Real.pi *
        (reciprocalShift A (((z + (k : ℤ) : ℤ) : ℝ) / (q : ℝ)) (n : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * (q : ℝ) * ((1 : ℝ) / (k - J : ℕ) + 1 / (q - k : ℕ)) := by
  have hIJ : (M + 1 : ℕ) ≤ N := hN
  have hq : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hKJ : 0 < ((k - J : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hJk)
  have hQK : 0 < ((q - k : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hkq)
  let B : ℝ := ((z + (k : ℤ) : ℤ) : ℝ) / (q : ℝ)
  let d : ℝ := min ((k - J : ℕ) : ℝ) ((q - k : ℕ) : ℝ)
  let θ : ℝ := d / q
  have hd : 0 < d := lt_min hKJ hQK
  have hθ : 0 < θ := div_pos hd hq
  have hM' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hd1 : d ≤ (k : ℝ) - J := by
    rw [← Nat.cast_sub hJk.le]
    exact min_le_left _ _
  have hd2 : d ≤ (q : ℝ) - k := by
    rw [← Nat.cast_sub hkq.le]
    exact min_le_right _ _
  have hθ2 : θ ≤ 1 / 2 := by
    apply (div_le_iff₀ hq).mpr
    linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  have hsub : Set.Icc ((M + 1 : ℕ) : ℝ) (N : ℝ) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
    Set.Icc_subset_Icc_left (by exact_mod_cast Nat.le_succ M)
  have hpos : Set.Icc ((M + 1 : ℕ) : ℝ) (N : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
    fun _ ht => hM'.trans_le (hsub ht).1
  have hb (t : ℝ) (ht : t ∈ Set.Icc ((M + 1 : ℕ) : ℝ) (N : ℝ)) :
      ((-1 : ℤ) : ℝ) + θ ≤ -A / t ^ 2 - B ∧
      -A / t ^ 2 - B ≤ ((-1 : ℤ) : ℝ) + 1 - θ := by
    obtain ⟨hl, hu⟩ := hD t (hsub ht)
    have he : -A / t ^ 2 - B =
        ((q : ℝ) * (-A / t ^ 2) - (z : ℝ) - (k : ℝ)) / (q : ℝ) := by
      dsimp [B]
      push_cast
      field_simp
      ring
    rw [he]
    change -1 + d / q ≤ _ ∧ _ ≤ -1 + 1 - d / q
    rw [show (-1 : ℝ) + d / q = (- (q : ℝ) + d) / q by field_simp,
      show (-1 : ℝ) + 1 - d / q = -d / q by ring]
    constructor <;> apply (div_le_div_iff_of_pos_right hq).mpr <;> linarith
  refine (vanDerCorput_first_deriv_mod_one hIJ hθ hθ2 ?_ ?_ hb).trans ?_
  · exact fun t ht => reciprocalShift_deriv A B t (hpos ht)
  · exact Or.inl ((reciprocalShift_deriv_mono (B := B) hA).mono hpos)
  · change 2 / (d / (q : ℝ)) ≤ _
    rw [div_div_eq_mul_div, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [d]
    rcases le_total ((k - J : ℕ) : ℝ) ((q - k : ℕ) : ℝ) with h | h
    · rw [min_eq_left h, one_div, one_div]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h, one_div, one_div]
      exact le_add_of_nonneg_left (by positivity)

private theorem shifted_harmonic_bound (q J : ℕ) :
    (∑ k ∈ (range q).filter (J < ·),
      ((1 : ℝ) / (k - J : ℕ) + 1 / (q - k : ℕ))) ≤
    2 * ∑ j ∈ Icc 1 q, (1 : ℝ) / (j : ℝ) := by
  let s := (range q).filter (J < ·)
  have h1 : (∑ k ∈ s, (1 : ℝ) / (k - J : ℕ)) ≤ ∑ j ∈ Icc 1 q, (1 : ℝ) / (j : ℝ) := by
    let g (k : ℕ) := k - J
    have hi : Set.InjOn g ↑s := by
      intro k hk l hl he
      have hk' := (mem_filter.mp hk).2
      have hl' := (mem_filter.mp hl).2
      dsimp [g] at he
      omega
    have hm : s.image g ⊆ Icc 1 q := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      have hk' := mem_filter.mp hk
      have hq := mem_range.mp hk'.1
      apply mem_Icc.mpr
      dsimp [g]
      omega
    rw [← sum_image (f := fun j : ℕ => (1 : ℝ) / j) hi]
    exact sum_le_sum_of_subset_of_nonneg hm (by intros; positivity)
  have h2 : (∑ k ∈ s, (1 : ℝ) / (q - k : ℕ)) ≤ ∑ j ∈ Icc 1 q, (1 : ℝ) / (j : ℝ) := by
    let g (k : ℕ) := q - k
    have hi : Set.InjOn g ↑s := by
      intro k hk l hl he
      have hk' := mem_range.mp (mem_filter.mp hk).1
      have hl' := mem_range.mp (mem_filter.mp hl).1
      dsimp [g] at he
      omega
    have hm : s.image g ⊆ Icc 1 q := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      have hk' := mem_range.mp (mem_filter.mp hk).1
      apply mem_Icc.mpr
      dsimp [g]
      omega
    rw [← sum_image (f := fun j : ℕ => (1 : ℝ) / j) hi]
    exact sum_le_sum_of_subset_of_nonneg hm (by intros; positivity)
  rw [sum_add_distrib]
  change (∑ k ∈ s, _) + (∑ k ∈ s, _) ≤ _
  linarith

private theorem reciprocalShift_frequency_sum (M N q J : ℕ) (hM : 1 ≤ M)
    (hN : M + 1 ≤ N) (h2M : N ≤ 2 * M) {A : ℝ} (hA : 0 < A) (z : ℤ)
    (hD : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ),
      0 ≤ (q : ℝ) * (-A / t ^ 2) - (z : ℝ) ∧
      (q : ℝ) * (-A / t ^ 2) - (z : ℝ) ≤ (J : ℝ)) :
    (∑ k ∈ range q, ‖∑ n ∈ Ioc M N, Complex.exp (2 * Real.pi *
        (reciprocalShift A (((z + (k : ℤ) : ℤ) : ℝ) / (q : ℝ)) (n : ℝ) : ℂ) * Complex.I)‖) ≤
      (min (J + 1) q : ℕ) * (180 * (((N : ℝ) - M) *
        (A / (4 * (M : ℝ) ^ 3)) ^ (1 / 2 : ℝ) +
        (A / (4 * (M : ℝ) ^ 3)) ^ (-(1 / 2 : ℝ)))) +
      4 * (q : ℝ) * ∑ j ∈ Icc 1 q, (1 : ℝ) / (j : ℝ) := by
  let u (k : ℕ) := ‖∑ n ∈ Ioc M N, Complex.exp (2 * Real.pi *
        (reciprocalShift A (((z + (k : ℤ) : ℤ) : ℝ) / (q : ℝ)) (n : ℝ) : ℂ) * Complex.I)‖
  let V := 180 * (((N : ℝ) - M) *
    (A / (4 * (M : ℝ) ^ 3)) ^ (1 / 2 : ℝ) +
    (A / (4 * (M : ℝ) ^ 3)) ^ (-(1 / 2 : ℝ)))
  let s := range q
  let r := s.filter (· ≤ J)
  let t := s.filter (J < ·)
  have hr : r = range (min (J + 1) q) := by
    ext k
    simp only [r, s, mem_filter, mem_range, lt_min_iff]
    omega
  have ht : t = s.filter (fun k => ¬k ≤ J) := by
    ext k
    simp [t, not_le]
  have hfar (k : ℕ) (hk : k ∈ t) :
      u k ≤ 2 * (q : ℝ) * ((1 : ℝ) / (k - J : ℕ) + 1 / (q - k : ℕ)) := by
    obtain ⟨hkq, hJk⟩ := mem_filter.mp hk
    have he : Ioc M N = Icc (M + 1) N := by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega
    dsimp [u]
    rw [he]
    exact reciprocalShift_first_bound M N q k J hM hN hJk (mem_range.mp hkq) hA.le z hD
  have hnear (k : ℕ) : u k ≤ V := reciprocalShift_second_bound M N hM hN h2M hA _
  change ∑ k ∈ s, u k ≤ _
  calc
    _ = (∑ k ∈ r, u k) + ∑ k ∈ t, u k := by
      rw [ht]
      exact (sum_filter_add_sum_filter_not s (· ≤ J) u).symm
    _ ≤ (∑ _k ∈ r, V) + (∑ k ∈ t,
        2 * (q : ℝ) * ((1 : ℝ) / (k - J : ℕ) + 1 / (q - k : ℕ))) :=
      (add_le_add) (sum_le_sum fun k _ => hnear k) (sum_le_sum hfar)
    _ ≤ _ := by
      rw [sum_const, hr, card_range, nsmul_eq_mul, ← mul_sum]
      dsimp only [t, s]
      have h := mul_le_mul_of_nonneg_left (shifted_harmonic_bound q J)
        (by positivity : 0 ≤ 2 * (q : ℝ))
      dsimp [V]
      linarith

private theorem reciprocalShift_window (M N q : ℕ) (hM : 1 ≤ M)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ (z : ℤ) (J : ℕ), (J : ℝ) ≤ 2 + (q : ℝ) * A / (M : ℝ) ^ 2 ∧
      ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ),
        0 ≤ (q : ℝ) * (-A / t ^ 2) - (z : ℝ) ∧
        (q : ℝ) * (-A / t ^ 2) - (z : ℝ) ≤ (J : ℝ) := by
  let F : ℝ := (q : ℝ) * A / (M : ℝ) ^ 2
  let z : ℤ := ⌊-F⌋
  let J : ℕ := ⌈F + 1⌉₊
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hz := Int.floor_le (-F)
  have hz1 := Int.lt_floor_add_one (-F)
  have hJ : F + 1 ≤ J := Nat.le_ceil _
  refine ⟨z, J, ?_, ?_⟩
  · dsimp only [J]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ F + 1 by positivity)]
  · intro t ht
    have ht0 : 0 < t := (by exact_mod_cast (show 0 < M by omega) :
      (0 : ℝ) < M).trans_le ht.1
    have hl : -F ≤ (q : ℝ) * (-A / t ^ 2) := by
      dsimp only [F]
      have he : (q : ℝ) * (-A / t ^ 2) = -((q : ℝ) * A / t ^ 2) := by ring
      rw [he, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; exact ht.1)
    have hu : (q : ℝ) * (-A / t ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hA) (by positivity))
    constructor <;> linarith
private theorem hybrid_reciprocal_bound (q M N : ℕ) [NeZero q] (d : ℤ)
    (hM : 1 ≤ M) (hN : M + 1 ≤ N) (h2M : N ≤ 2 * M)
    (A : ℝ) (hA : 0 < A) :
    ‖∑ n ∈ Ioc M N, phase (A / (n : ℝ)) * reciprocalPhase q d n‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) *
        (900 * (Real.sqrt q * (M : ℝ) * Real.sqrt (A / (4 * (M : ℝ) ^ 3))) +
          540 / (Real.sqrt q * Real.sqrt (A / (4 * (M : ℝ) ^ 3))) +
          4 * Real.sqrt q * ∑ j ∈ Icc 1 q, (1 : ℝ) / (j : ℝ)) := by
  obtain ⟨z, J, hJ, hD⟩ := reciprocalShift_window M N q hM hA.le
  refine (reciprocal_complete_bound q d (fun x => A / x) (Ioc M N) z).trans ?_
  let p : ℝ := Real.sqrt (A / (4 * (M : ℝ) ^ 3))
  let Q : ℝ := Real.sqrt (q : ℝ)
  let V : ℝ := (q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs)
  let H : ℝ := ∑ j ∈ Icc 1 q, (1 : ℝ) / (j : ℝ)
  let L : ℝ := ((min (J + 1) q : ℕ) : ℝ)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hp : 0 < p := by dsimp [p]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hQ2 : Q ^ 2 = q := Real.sq_sqrt hq0.le
  have hp2 : p ^ 2 = A / (4 * (M : ℝ) ^ 3) := Real.sq_sqrt (by positivity)
  have hLc : L ≤ (q : ℝ) := by
    dsimp only [L]
    exact_mod_cast min_le_right (J + 1) q
  have hLc' : L ≤ 3 + (q : ℝ) * A / (M : ℝ) ^ 2 := by
    have hl : L ≤ (J : ℝ) + 1 := by
      dsimp only [L]
      exact_mod_cast min_le_left (J + 1) q
    linarith
  have hN' : (N : ℝ) - M ≤ M := by
    have h := show (N : ℝ) ≤ 2 * M by exact_mod_cast h2M
    linarith
  have hW := reciprocalShift_frequency_sum M N q J hM hN h2M hA z hD
  have hr : (A / (4 * (M : ℝ) ^ 3)) ^ (-(1 / 2 : ℝ)) = p⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  rw [← Real.sqrt_eq_rpow, hr] at hW
  have he (k n : ℕ) : A / (n : ℝ) - ((z + (k : ℤ) : ℤ) : ℝ) *
      (n : ℝ) / (q : ℝ) = reciprocalShift A (((z + (k : ℤ) : ℤ) : ℝ) / (q : ℝ)) n := by
    unfold reciprocalShift
    ring
  simp_rw [he, phase]
  calc
    _ ≤ V / Q * (L * (180 * (((N : ℝ) - M) * p + p⁻¹)) + 4 * (q : ℝ) * H) :=
      mul_le_mul_of_nonneg_left hW (div_nonneg hV hQ.le)
    _ = V * (180 * ((L / Q) * (((N : ℝ) - M) * p)) +
        180 * (L / (Q * p)) + 4 * Q * H) := by
      rw [← hQ2]
      field_simp [hQ.ne', hp.ne']
    _ ≤ V * (180 * (Q * ((M : ℝ) * p)) +
        180 * ((3 + (q : ℝ) * A / (M : ℝ) ^ 2) / (Q * p)) + 4 * Q * H) := by
      have hLQ : L / Q ≤ Q := by
        apply (div_le_iff₀ hQ).mpr
        rw [← pow_two, hQ2]
        exact hLc
      have hn : 0 ≤ (N : ℝ) - M := sub_nonneg.mpr (by exact_mod_cast (by omega : M ≤ N))
      gcongr
    _ = V * (900 * (Q * (M : ℝ) * p) +
        540 / (Q * p) + 4 * Q * H) := by
      have hp2' : A = 4 * (M : ℝ) ^ 3 * p ^ 2 := by
        have h := (eq_div_iff (by positivity : (4 * (M : ℝ) ^ 3) ≠ 0)).mp hp2
        nlinarith only [h]
      rw [hp2', ← hQ2]
      field_simp [hM0.ne', hQ.ne', hp.ne']
      ring
private theorem rowPhase_factor (q m h : ℕ) [NeZero q] (u : (ZMod q)ˣ)
    (Y : ℝ) (hm : m.Coprime q) :
    phase ((h : ℝ) * ((Y - (((u : ZMod q) * (m : ZMod q)⁻¹).val : ℝ)) / q)) =
      phase ((h : ℝ) * Y / q) *
        reciprocalPhase q (-((h : ℤ) * (((u : ZMod q).val : ℕ) : ℤ))) (m : ZMod q) := by
  let b := ((u : ZMod q) * (m : ZMod q)⁻¹).val
  have hz : ((-((h : ℤ) * (b : ℤ)) : ℤ) : ZMod q) =
      ((-((h : ℤ) * (((u : ZMod q).val : ℕ) : ℤ)) : ℤ) : ZMod q) * (m : ZMod q)⁻¹ := by
    push_cast
    dsimp [b]
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have he : (h : ℝ) * ((Y - (b : ℝ)) / q) =
      (h : ℝ) * Y / q + ((-((h : ℤ) * (b : ℤ)) : ℤ) : ℝ) / q := by
    push_cast
    ring
  rw [he, phase_mul, ← phase_stdAddChar, hz, reciprocalPhase,
    ite_eq_left ((ZMod.isUnit_iff_coprime m q).mpr hm)]

private theorem rowPhase_sum (q h : ℕ) [NeZero q] (u : (ZMod q)ˣ)
    (s : Finset ℕ) (Y : ℕ → ℝ) :
    (∑ m ∈ s.filter (fun m => m.Coprime q),
      phase ((h : ℝ) * ((Y m - (((u : ZMod q) * (m : ZMod q)⁻¹).val : ℝ)) / q))) =
      ∑ m ∈ s, phase ((h : ℝ) * Y m / q) *
        reciprocalPhase q (-((h : ℤ) * (((u : ZMod q).val : ℕ) : ℤ))) (m : ZMod q) := by
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hm : m.Coprime q
  · rw [ite_eq_left hm]
    exact rowPhase_factor q m h u (Y m) hm
  · rw [ite_eq_right hm, reciprocalPhase,
      ite_eq_right (mt (ZMod.isUnit_iff_coprime m q).mp hm), mul_zero]

private theorem rowPhase_gcd (q h : ℕ) [NeZero q] (u : (ZMod q)ˣ) :
    q.gcd (-((h : ℤ) * (((u : ZMod q).val : ℕ) : ℤ))).natAbs = q.gcd h := by
  simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  exact (ZMod.val_coe_unit_coprime u).gcd_mul_right_cancel_right _
private noncomputable def periodicFrac (q : ℕ) (u : (ZMod q)ˣ) (c : ℝ) (n : ℕ) : ℝ :=
  if n.Coprime q then Int.fract ((c - (((u : ZMod q) * (n : ZMod q)⁻¹).val : ℝ)) / q) else 0

private theorem periodicFrac_add_mul (q : ℕ) (u : (ZMod q)ˣ)
    (c : ℝ) (n k : ℕ) :
    periodicFrac q u c (n + q * k) = periodicFrac q u c n := by
  unfold periodicFrac
  have hc : ((n + q * k : ℕ) : ZMod q) = (n : ZMod q) := by push_cast; simp
  have h := (ZMod.isUnit_iff_coprime (n + q * k) q).symm.trans
    (hc ▸ ZMod.isUnit_iff_coprime n q)
  simp only [h, hc]

private theorem periodicFrac_full (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) (c : ℝ) :
    ∑ n ∈ range q, periodicFrac q u c n =
      ∑ v : (ZMod q)ˣ, Int.fract ((c - ((v : ZMod q).val : ℝ)) / q) := by
  classical
  unfold periodicFrac
  rw [← sum_filter]
  let toUnit (n : ℕ) (hn : n ∈ (range q).filter (fun n => n.Coprime q)) :
      (ZMod q)ˣ := u * (ZMod.unitOfCoprime n (mem_filter.mp hn).2)⁻¹
  apply sum_bij toUnit
  · exact fun _ _ => mem_univ _
  · intro n hn m hm he
    have hUnit : ZMod.unitOfCoprime n (mem_filter.mp hn).2 =
        ZMod.unitOfCoprime m (mem_filter.mp hm).2 := inv_injective (mul_left_cancel he)
    have hc : (n : ZMod q) = (m : ZMod q) := congrArg Units.val hUnit
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hn).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hm).1)] using congrArg ZMod.val hc
  · intro v _
    let a : (ZMod q)ˣ := (u⁻¹ * v)⁻¹
    let n := (a : ZMod q).val
    have hn : n ∈ (range q).filter (fun n => n.Coprime q) :=
      mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime a⟩
    refine ⟨n, hn, ?_⟩
    have ha : ZMod.unitOfCoprime n (mem_filter.mp hn).2 = a := by
      apply Units.ext
      exact ZMod.natCast_zmod_val _
    dsimp [toUnit]
    rw [ha]
    simp [a, ← mul_assoc]
  · intro n hn
    rfl

private theorem periodic_sum_range (q : ℕ) {f : ℕ → ℝ}
    (h : ∀ n k, f (n + q * k) = f n) (R : ℕ) :
    ∑ n ∈ range R, f n =
      (R / q : ℕ) * (∑ n ∈ range q, f n) + ∑ n ∈ range (Nat.mod R q), f n := by
  have hFull (k : ℕ) : ∑ n ∈ range (q * k), f n = k * ∑ n ∈ range q, f n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      apply congrArg (fun v : ℝ => (k : ℝ) * ∑ n ∈ range q, f n + v)
      apply sum_congr rfl
      intro n _
      rw [Nat.add_comm, h]
  conv_lhs => rw [← Nat.div_add_mod R q]
  rw [sum_range_add, hFull]
  apply congrArg (fun v : ℝ => ((R / q : ℕ) : ℝ) * ∑ n ∈ range q, f n + v)
  apply sum_congr rfl
  intro n _
  rw [Nat.add_comm, h]

private theorem rowFraction_const_remainder (q R : ℕ) (hq : 1 < q) [NeZero q]
    (u v : (ZMod q)ˣ) (c : ℝ) :
    rowFraction u R (fun _ => c) - rowFraction v R (fun _ => c) =
      (∑ n ∈ range (Nat.mod (R + 1) q), periodicFrac q u c n) -
      ∑ n ∈ range (Nat.mod (R + 1) q), periodicFrac q v c n := by
  have he (a : (ZMod q)ˣ) : rowFraction a R (fun _ => c) =
      ∑ n ∈ range (R + 1), periodicFrac q a c n := by
    rw [rowFraction, sum_filter]
    change ∑ n ∈ Icc 1 R, periodicFrac q a c n = _
    have hI : range (R + 1) = insert 0 (Icc 1 R) := by
      ext n
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hI, sum_insert (by simp)]
    have hq' : ¬ Nat.Coprime 0 q := by simpa using (show q ≠ 1 by omega)
    simp [periodicFrac, hq']
  rw [he u, he v, periodic_sum_range q (periodicFrac_add_mul q u c),
    periodic_sum_range q (periodicFrac_add_mul q v c),
    periodicFrac_full q u c, periodicFrac_full q v c]
  ring

open scoped BigOperators
open Finset

private theorem gcd_rescale_sum (q H : ℕ) (hq : 0 < q) (F : ℕ → ℝ)
    (hF : ∀ j, 0 ≤ F j) :
    (∑ h ∈ Icc 1 H, F (h / q.gcd h)) ≤
      (q.divisors.card : ℝ) * ∑ j ∈ Icc 1 H, F j := by
  classical
  let g (h : ℕ) : ℕ × ℕ := (q.gcd h, h / q.gcd h)
  have hmul (h : ℕ) : (g h).1 * (g h).2 = h := Nat.mul_div_cancel' (Nat.gcd_dvd_right q h)
  have hi : Set.InjOn g ↑(Icc 1 H) := by
    intro i _ j _ hij
    rw [← hmul i, ← hmul j, hij]
  have hs : (Icc 1 H).image g ⊆ q.divisors ×ˢ Icc 1 H := by
    intro p hp
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hp
    obtain ⟨hh1, hhH⟩ := mem_Icc.mp hh
    apply mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q h, hq.ne'⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have hh2 : (g h).2 ≠ 0 := by
        intro he
        have hz := hmul h
        rw [he, mul_zero] at hz
        omega
      exact Nat.one_le_iff_ne_zero.mpr hh2
    · exact (Nat.div_le_self _ _).trans hhH
  calc
    _ = ∑ p ∈ (Icc 1 H).image g, F p.2 := (sum_image hi).symm
    _ ≤ ∑ p ∈ q.divisors ×ˢ Icc 1 H, F p.2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => hF p.2)
    _ = _ := by
      rw [sum_product]
      simp [sum_const, nsmul_eq_mul]

private theorem gcd_sqrt_weight (q H : ℕ) (hq : 0 < q) :
    (∑ h ∈ Icc 1 H, Real.sqrt (q.gcd h) * Real.sqrt (h : ℝ) / h) ≤
      (q.divisors.card : ℝ) * ∑ j ∈ Icc 1 H, (Real.sqrt (j : ℝ))⁻¹ := by
  calc
    _ = ∑ h ∈ Icc 1 H, (Real.sqrt ((h / q.gcd h : ℕ) : ℝ))⁻¹ := by
      apply sum_congr rfl
      intro h hh
      have hh0 : (0 : ℝ) < h := by exact_mod_cast (mem_Icc.mp hh).1
      have hg0 : (0 : ℝ) < q.gcd h := by exact_mod_cast Nat.gcd_pos_of_pos_left h hq
      rw [Nat.cast_div (Nat.gcd_dvd_right q h) hg0.ne', Real.sqrt_div hh0.le, inv_div]
      field_simp [(Real.sqrt_pos.mpr hh0).ne']
      exact Real.sq_sqrt hh0.le
    _ ≤ _ := gcd_rescale_sum q H hq _ (by intros; positivity)

private theorem gcd_harmonic_weight (q H : ℕ) (hq : 0 < q) :
    (∑ h ∈ Icc 1 H, Real.sqrt (q.gcd h) / (h : ℝ)) ≤
      (q.divisors.card : ℝ) * ∑ j ∈ Icc 1 H, (1 : ℝ) / j := by
  calc
    _ ≤ ∑ h ∈ Icc 1 H, (1 : ℝ) / ((h / q.gcd h : ℕ) : ℝ) := by
      apply sum_le_sum
      intro h hh
      have hh0 : (0 : ℝ) < h := by exact_mod_cast (mem_Icc.mp hh).1
      have hG : 0 < q.gcd h := Nat.gcd_pos_of_pos_left h hq
      have hg0 : (0 : ℝ) < q.gcd h := by exact_mod_cast hG
      have h1 : 1 ≤ (q.gcd h : ℝ) := by exact_mod_cast hG
      rw [Nat.cast_div (Nat.gcd_dvd_right q h) hg0.ne', one_div_div]
      have hg := Real.sq_sqrt hg0.le
      have hsr : 1 ≤ Real.sqrt (q.gcd h : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt h1
      apply div_le_div_of_nonneg_right _ hh0.le
      nlinarith
    _ ≤ _ := gcd_rescale_sum q H hq _ (by intros; positivity)

private theorem gcd_inv_sqrt_weight (q H : ℕ) :
    (∑ h ∈ Icc 1 H, Real.sqrt (q.gcd h) / Real.sqrt (h : ℝ) / (h : ℝ)) ≤
      ∑ j ∈ Icc 1 H, (1 : ℝ) / j := by
  apply sum_le_sum
  intro h hh
  have hh0 : 0 < h := (mem_Icc.mp hh).1
  have hsq := Real.sqrt_pos.mpr (show (0 : ℝ) < h by exact_mod_cast hh0)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (div_le_one hsq).mpr (Real.sqrt_le_sqrt
    (by exact_mod_cast Nat.gcd_le_right q hh0))

open scoped BigOperators
open Finset

private theorem dyadic_bound_to_prefix (f : ℕ → ℝ) (R : ℕ)
    (A : ℝ) (hA : 0 ≤ A) (h1 : ∀ n, |f n| ≤ A)
    (h : ∀ M : ℕ, 1 ≤ M → 2 * M ≤ R → |∑ n ∈ Ioc M (2 * M), f n| ≤ A) :
    |∑ n ∈ Icc 1 R, f n| ≤ 2 * ((Nat.log2 R + 1 : ℕ) : ℝ) * A := by
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    rcases R with _ | R
    · simp [hA]
    rcases R with _ | R
    · exact (by simpa using h1 1 : |∑ n ∈ Icc 1 1, f n| ≤ A).trans (by
        norm_num [Nat.log2]; linarith)
    let N := R + 2
    let M := N / 2
    have hm0 : 1 ≤ M := by dsimp [M, N]; omega
    have hmN : M < N := by dsimp [M, N]; omega
    have h2MN : 2 * M ≤ N := by dsimp [M]; omega
    have hsplit : Icc 1 (2 * M) = Icc 1 M ∪ Ioc M (2 * M) := by
      ext n
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    have hd : Disjoint (Icc 1 M) (Ioc M (2 * M)) := by
      refine disjoint_left.mpr fun n hn hn' => ?_
      exact (not_lt_of_ge (mem_Icc.mp hn).2) (mem_Ioc.mp hn').1
    have hi := ih M hmN (fun m hm hmr => h m hm (hmr.trans hmN.le))
    have hpartial : |∑ n ∈ Icc 1 (2 * M), f n| ≤
        2 * ((Nat.log2 M + 1 : ℕ) : ℝ) * A + A := by
      rw [hsplit, sum_union hd]
      exact (abs_add_le _ _).trans (add_le_add hi (h M hm0 h2MN))
    have hmain : |∑ n ∈ Icc 1 N, f n| ≤
        2 * ((Nat.log2 M + 1 : ℕ) : ℝ) * A + 2 * A := by
      by_cases he : N = 2 * M
      · rw [he]
        linarith
      · have ho : N = 2 * M + 1 := by dsimp [M] at *; omega
        rw [ho, sum_Icc_succ_top (by omega : 1 ≤ 2 * M + 1)]
        exact (abs_add_le _ _).trans (by linarith [h1 (2 * M + 1)])
    have hlogs : Nat.log2 M + 1 ≤ Nat.log2 N := by
      rw [← Nat.log2_two_mul (by omega : M ≠ 0)]
      simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) h2MN)
    have hr : ((Nat.log2 M + 1 : ℕ) : ℝ) + 1 ≤ ((Nat.log2 N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ hlogs)
    exact hmain.trans (by nlinarith only [mul_le_mul_of_nonneg_right hr hA])

open scoped BigOperators
open Finset MeasureTheory

private noncomputable def fracIndicator (x t : ℝ) : ℝ := if x < t then 1 else 0

private theorem fracIndicator_integral (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ t in Set.Ioc (0 : ℝ) 1, fracIndicator x t = 1 - x := by
  have he : fracIndicator x = (Set.Ioi x).indicator (fun _ => (1 : ℝ)) := by
    ext t
    simp [fracIndicator, Set.indicator, Set.mem_Ioi]
  rw [he, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  have hI : Set.Ioi x ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc x 1 := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · tauto
    · rintro ⟨ht, ht1⟩
      exact ⟨ht, hx0.trans_lt ht, ht1⟩
  rw [hI, integral_const]
  simp [max_eq_left (sub_nonneg.mpr hx1)]

private theorem fracIndicator_integrable (x : ℝ) :
    IntegrableOn (fracIndicator x) (Set.Ioc (0 : ℝ) 1) := by
  have he : fracIndicator x = (Set.Ioi x).indicator (fun _ => (1 : ℝ)) := by
    ext t
    simp [fracIndicator, Set.indicator, Set.mem_Ioi]
  rw [he]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioi

private theorem saw_estimate_of_discrepancy {N : ℕ} (x : Fin N → ℝ) (B : ℝ)
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |(∑ i : Fin N, fracIndicator (Int.fract (x i)) t) - (N : ℝ) * t| ≤ B) :
    |∑ i : Fin N, (Int.fract (x i) - 1 / 2)| ≤ B := by
  let S := Set.Ioc (0 : ℝ) 1
  let E (t : ℝ) := (∑ i : Fin N, fracIndicator (Int.fract (x i)) t) - (N : ℝ) * t
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hItems (i : Fin N) :
      Integrable (fracIndicator (Int.fract (x i))) (volume.restrict S) :=
    fracIndicator_integrable _
  have hSumInt : Integrable (fun t => ∑ i : Fin N, fracIndicator (Int.fract (x i)) t)
      (volume.restrict S) := integrable_finsetSum univ (fun i _ => hItems i)
  have hLinInt : Integrable (fun t : ℝ => (N : ℝ) * t) (volume.restrict S) :=
    (continuous_const.mul (continuous_id : Continuous (id : ℝ → ℝ))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hInt : IntegrableOn E S := hSumInt.sub hLinInt
  have hnorm : |∫ t in S, E t| ≤ B := by
    change ‖∫ t in S, E t‖ ≤ B
    refine (norm_integral_le_integral_norm E).trans ?_
    calc
      _ ≤ ∫ _t in S, B := setIntegral_mono_on hInt.norm (integrable_const B)
        measurableSet_Ioc (fun t ht => h t ht)
      _ = _ := by simp [S, integral_const]
  have hE : ∫ t in S, E t = -∑ i : Fin N, (Int.fract (x i) - 1 / 2) := by
    have hLin : ∫ t in S, (N : ℝ) * t = (N : ℝ) / 2 := by
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_id]
      ring
    have hS : (∫ t in S, ∑ i : Fin N, fracIndicator (Int.fract (x i)) t) =
        ∑ i : Fin N, (1 - Int.fract (x i)) := by
      rw [integral_finsetSum univ (fun i _ => hItems i)]
      apply sum_congr rfl
      intro i _
      exact fracIndicator_integral _ (Int.fract_nonneg _) (Int.fract_lt_one _).le
    change (∫ t in S, (∑ i : Fin N, fracIndicator (Int.fract (x i)) t) - (N : ℝ) * t) = _
    rw [integral_sub hSumInt hLinInt, hS, hLin]
    simp [sum_sub_distrib, nsmul_eq_mul]
    ring
  rw [hE, abs_neg] at hnorm
  exact hnorm

private theorem sawtooth_discrepancy :
    ∃ C : ℝ, 0 < C ∧ ∀ (N H : ℕ) (_hH : 1 ≤ H) (x : Fin N → ℝ),
      |∑ i : Fin N, (Int.fract (x i) - 1 / 2)| ≤
        C * ((N : ℝ) / ((H : ℝ) + 1) +
          ∑ h ∈ Icc 1 H, ((1 : ℝ) / (h : ℝ)) *
            ‖∑ i : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * x i))‖) := by
  classical
  obtain ⟨C, hC, hET⟩ := Conjectures.Goldbach.ErdosTuran1948DiscrepancyExponentialSumInequality
  refine ⟨C, hC, ?_⟩
  intro N H hH x
  by_cases hN : N = 0
  · subst N
    simp
  have hNp : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  let V (h : ℕ) := ∑ i : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * x i))
  apply saw_estimate_of_discrepancy
  intro t ht
  have hh := hET N H (Nat.one_le_iff_ne_zero.mpr hN) hH x 0 t le_rfl ht.1.le ht.2
  let P (i : Fin N) := 0 ≤ Int.fract (x i) ∧ Int.fract (x i) < t
  let cardS : ℝ := ((@Finset.filter (Fin N) P (fun i => Classical.propDecidable (P i)) univ).card : ℝ)
  have he : (∑ i : Fin N, fracIndicator (Int.fract (x i)) t) = cardS := by
    dsimp only [cardS]
    rw [← sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases hi : Int.fract (x i) < t
    · rw [fracIndicator, ite_eq_left hi, ite_eq_left (show P i from ⟨Int.fract_nonneg _, hi⟩)]
    · rw [fracIndicator, ite_eq_right hi, ite_eq_right (show ¬ P i from fun hp => hi hp.2)]
  rw [he]
  have hh' : |cardS / (N : ℝ) - t| ≤
      C * (1 / ((H : ℝ) + 1) +
        ∑ h ∈ Icc 1 H, (1 / (h : ℝ)) * ‖V h / (N : ℂ)‖) := by
    simpa only [sub_zero] using hh
  have hmul := mul_le_mul_of_nonneg_left hh' hNp.le
  have hleft : (N : ℝ) * (cardS / (N : ℝ) - t) = cardS - (N : ℝ) * t := by
    field_simp
  calc
    _ = (N : ℝ) * |cardS / (N : ℝ) - t| := by rw [← hleft, abs_mul, abs_of_pos hNp]
    _ ≤ _ := hmul
    _ = _ := by
      change (N : ℝ) * (C * (1 / ((H : ℝ) + 1) +
        ∑ h ∈ Icc 1 H, (1 / (h : ℝ)) * ‖V h / (N : ℂ)‖)) =
        C * ((N : ℝ) / ((H : ℝ) + 1) +
          ∑ h ∈ Icc 1 H, (1 / (h : ℝ)) * ‖V h‖)
      simp_rw [norm_div, Complex.norm_natCast]
      rw [mul_left_comm]
      congr 1
      rw [mul_add, mul_sum]
      congr 1
      · ring
      · apply sum_congr rfl
        intro h _
        field_simp [hNp.ne']
private theorem sawtooth_finset :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (H : ℕ) (_hH : 1 ≤ H) (x : ℕ → ℝ),
      |∑ i ∈ s, (Int.fract (x i) - 1 / 2)| ≤
        C * ((s.card : ℝ) / ((H : ℝ) + 1) +
          ∑ h ∈ Icc 1 H, ((1 : ℝ) / (h : ℝ)) *
            ‖∑ i ∈ s, phase ((h : ℝ) * x i)‖) := by
  obtain ⟨C, hC, hbound⟩ := sawtooth_discrepancy
  refine ⟨C, hC, ?_⟩
  intro s H hH x
  let e : s ≃ Fin s.card := Finset.equivFin s
  have hs {E : Type} [AddCommMonoid E] (f : ℕ → E) :
      ∑ i : Fin s.card, f (e.symm i : ℕ) = ∑ i ∈ s, f i := by
    calc
      _ = ∑ i : s, f i := e.symm.sum_comp (fun i : s => f i)
      _ = _ := sum_attach s f
  have h := hbound s.card H hH (fun i => x (e.symm i))
  rw [hs (fun i => Int.fract (x i) - 1 / 2)] at h
  have he (j : ℕ) : (∑ i : Fin s.card, Complex.exp
      (2 * Real.pi * Complex.I * ((j : ℝ) * x (e.symm i)))) =
      ∑ i ∈ s, phase ((j : ℝ) * x i) := by
    rw [hs (fun i => Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) * x i)))]
    apply sum_congr rfl
    intro i _
    congr 1
    push_cast
    ring
  simp_rw [he] at h
  exact h

open scoped BigOperators
open Finset

private theorem harmonic_bound_by_log (n X : ℕ) (hn : 1 ≤ n) (hnX : n ≤ X) :
    (∑ j ∈ Icc 1 n, (1 : ℝ) / (j : ℝ)) ≤ 1 + Real.log (X : ℝ) := by
  have hs : (harmonic n : ℝ) = ∑ j ∈ Icc 1 n, (1 : ℝ) / (j : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp [Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [← hs]
  have h := harmonic_le_one_add_log n
  have h' : (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := by exact_mod_cast h
  exact h'.trans (by gcongr)

private theorem cube_scale (X : ℕ) (hX : 1 ≤ X) :
    1 ≤ (X : ℝ) ^ (1 / 3 : ℝ) ∧ ((X : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = X := by
  constructor
  · exact Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
  · rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    norm_num

private theorem reciprocal_scales {X M K h q : ℕ} {T : ℝ} (hT : 1 ≤ T)
    (hX : T ^ 3 = X) (hM : 1 ≤ M) (hM2 : M * M ≤ X) (hK : 1 ≤ K)
    (hKM : (K : ℝ) * T ≤ 2 * (M : ℝ)) (hh : 1 ≤ h) (hq : 1 ≤ q) :
    let A := (h : ℝ) * (X : ℝ) / (q : ℝ)
    let p := Real.sqrt (A / (4 * (M : ℝ) ^ 3))
    let Q := Real.sqrt (q : ℝ)
    Q * (M : ℝ) * p ≤ T * Real.sqrt (h : ℝ) / Real.sqrt (K : ℝ) ∧
      1 / (Q * p) ≤ 2 * T / Real.sqrt (h : ℝ) := by
  dsimp only
  let p := Real.sqrt ((h : ℝ) * (X : ℝ) / (q : ℝ) / (4 * (M : ℝ) ^ 3))
  let Q := Real.sqrt (q : ℝ)
  let K' := Real.sqrt (K : ℝ)
  let h' := Real.sqrt (h : ℝ)
  have hXp : (0 : ℝ) < X := by rw [← hX]; positivity
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hQ0 : 0 < Q := by dsimp [Q]; positivity
  have hk0 : 0 < K' := by dsimp [K']; positivity
  have hh' : 0 < h' := by dsimp [h']; positivity
  have hp2 : p ^ 2 = (h : ℝ) * (X : ℝ) / (q : ℝ) / (4 * (M : ℝ) ^ 3) :=
    Real.sq_sqrt (by positivity)
  have hQ2 : Q ^ 2 = q := Real.sq_sqrt hq0.le
  have hk2 : K' ^ 2 = K := Real.sq_sqrt hK0.le
  have hh2 : h' ^ 2 = h := Real.sq_sqrt hh0.le
  change Q * (M : ℝ) * p ≤ T * h' / K' ∧ 1 / (Q * p) ≤ 2 * T / h'
  constructor
  · apply (le_div_iff₀ hk0).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hQ2, hp2, hk2, hh2]
    field_simp [hq0.ne', hM0.ne']
    rw [← hX]
    nlinarith only [mul_le_mul_of_nonneg_right hKM (sq_nonneg T),
      mul_nonneg hM0.le (sq_nonneg T)]
  · apply (div_le_div_iff₀ (mul_pos hQ0 hp0) hh').mpr
    rw [one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, hh2, hQ2, hp2]
    have hm2 : (M : ℝ) ^ 2 ≤ X := by rw [sq]; exact_mod_cast hM2
    have hmT : (M : ℝ) ≤ T ^ 2 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [← hX] at hm2
      nlinarith only [hm2, mul_nonneg (show 0 ≤ T - 1 by linarith)
        (show 0 ≤ T ^ 3 by positivity)]
    have hM3 : (M : ℝ) ^ 3 ≤ T ^ 2 * X := by
      calc
        _ = (M : ℝ) ^ 2 * M := by ring
        _ ≤ (X : ℝ) * T ^ 2 := mul_le_mul hm2 hmT hM0.le hXp.le
        _ = _ := mul_comm _ _
    field_simp [hq0.ne', hM0.ne']
    linarith only [hM3]
private theorem weighted_mode_budget (q H X : ℕ) (hq : 1 ≤ q) (hH : 1 ≤ H)
    (hHX : H ≤ X) (hqX : q ≤ X) (T : ℝ) (hT : 1 ≤ T) (V : ℕ → ℝ)
    (hV : ∀ h ∈ Icc 1 H, V h ≤
      1100 * (q.divisors.card : ℝ) *
        (T / Real.sqrt H * (Real.sqrt (q.gcd h) * Real.sqrt h) +
          T * (Real.sqrt (q.gcd h) / Real.sqrt h) +
          Real.sqrt q * (1 + Real.log X) * Real.sqrt (q.gcd h))) :
    (∑ h ∈ Icc 1 H, (1 : ℝ) / h * V h) ≤
      4400 * (q.divisors.card : ℝ)^2 * (1 + Real.log X)^2 * (T + Real.sqrt q) := by
  let D : ℝ := q.divisors.card
  let L : ℝ := 1 + Real.log X
  let P : ℝ := Real.sqrt (H : ℝ)
  let Q : ℝ := Real.sqrt (q : ℝ)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hD : 1 ≤ D := by
    dsimp [D]
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hL : 1 ≤ L := by
    dsimp [L]
    have h := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hq.trans hqX)
    linarith
  let U := ∑ h ∈ Icc 1 H, Real.sqrt (q.gcd h) * Real.sqrt (h : ℝ) / h
  let W := ∑ h ∈ Icc 1 H, Real.sqrt (q.gcd h) / Real.sqrt (h : ℝ) / h
  let Z := ∑ h ∈ Icc 1 H, Real.sqrt (q.gcd h) / (h : ℝ)
  have hPos : 0 < q := by omega
  have hU : U ≤ D * (2 * P) :=
    (gcd_sqrt_weight q H hPos).trans (mul_le_mul_of_nonneg_left
      (Sierpinski1906GaussCircleOneThirdBoundAux.AnalyticTools.Summation.sum_Icc_inv_sqrt_le H)
      (by linarith))
  have hW : W ≤ L := (gcd_inv_sqrt_weight q H).trans (harmonic_bound_by_log H X hH hHX)
  have hZ : Z ≤ D * L := (gcd_harmonic_weight q H hPos).trans
    (mul_le_mul_of_nonneg_left (harmonic_bound_by_log H X hH hHX) (by linarith))
  calc
    _ ≤ ∑ h ∈ Icc 1 H, (1 : ℝ) / h * (1100 * D *
        (T / P * (Real.sqrt (q.gcd h) * Real.sqrt h) +
          T * (Real.sqrt (q.gcd h) / Real.sqrt h) + Q * L * Real.sqrt (q.gcd h))) :=
      sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hV h hh) (by positivity)
    _ = 1100 * D * ((T / P) * U + T * W + Q * L * Z) := by
      dsimp only [U, W, Z]
      simp_rw [mul_add, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro h _
      ring
    _ ≤ 1100 * D * ((T / P) * (D * (2 * P)) + T * L + Q * L * (D * L)) := by
      gcongr
    _ = 1100 * D * (2 * T * D + T * L + Q * (D * L ^ 2)) := by
      field_simp [hP.ne']
    _ ≤ 1100 * D * (2 * T * (D * L ^ 2) + T * (D * L ^ 2) + Q * (D * L ^ 2)) := by
      have hL2 : L ≤ L ^ 2 := by nlinarith
      have hd : 0 ≤ D := by linarith
      have hD2 : D ≤ D * L ^ 2 :=
        calc
          D = D * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hd
      have hL3 : L ≤ D * L ^ 2 := hL2.trans (le_mul_of_one_le_left (sq_nonneg L) hD)
      gcongr
    _ ≤ _ := by
      dsimp only [D, L, Q]
      have hT0 : 0 ≤ T := by linarith
      have h : 0 ≤ D ^ 2 * L ^ 2 * (T + 3 * Q) := by positivity
      dsimp only [D, L, Q] at h
      linarith only [h]
private theorem rowFrac_abs (t : ℝ) : |Int.fract t - 1 / 2| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]

private theorem card_divisors_ge_one (q : ℕ) [NeZero q] : 1 ≤ (q.divisors.card : ℝ) := by
  exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne q)⟩

private noncomputable def pointwiseBudget (X q : ℕ) : ℝ :=
  (q.divisors.card : ℝ) ^ 2 * (1 + Real.log X) ^ 2 * ((X : ℝ) ^ (1 / 3 : ℝ) + Real.sqrt q)

private theorem pointwiseBudget_ge_cube (X q : ℕ) [NeZero q] (hX : 1 ≤ X) :
    (X : ℝ) ^ (1 / 3 : ℝ) ≤ pointwiseBudget X q := by
  have hD := card_divisors_ge_one q
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hX)
  let T := (X : ℝ) ^ (1 / 3 : ℝ)
  change T ≤ _
  have hT : 0 ≤ T := by dsimp [T]; positivity
  calc
    _ = (1 : ℝ) ^ 2 * 1 ^ 2 * (T + 0) := by ring
    _ ≤ _ := by
      unfold pointwiseBudget
      dsimp only [T]
      have := Real.sqrt_nonneg (q : ℝ)
      gcongr; linarith

set_option maxHeartbeats 2000000 in
private theorem reciprocal_block (C : ℝ) (hC : 0 < C)
    (hSaw : ∀ (s : Finset ℕ) (H : ℕ) (_hH : 1 ≤ H) (x : ℕ → ℝ),
      |∑ i ∈ s, (Int.fract (x i) - 1 / 2)| ≤
        C * ((s.card : ℝ) / ((H : ℝ) + 1) +
          ∑ h ∈ Icc 1 H, ((1 : ℝ) / (h : ℝ)) *
            ‖∑ i ∈ s, phase ((h : ℝ) * x i)‖))
    (X q M : ℕ) [NeZero q] (hX : 2 ≤ X) (hqX : q ≤ X)
    (hM : 1 ≤ M) (h2M : 2 * M ≤ X.sqrt) (u : (ZMod q)ˣ) :
    |∑ m ∈ (Ioc M (2 * M)).filter (fun m => m.Coprime q),
      (Int.fract (((X : ℝ) / m - (((u : ZMod q) * (m : ZMod q)⁻¹).val : ℝ)) / q) - 1 / 2)| ≤
      (4401 * C + 1) * pointwiseBudget X q := by
  let T : ℝ := (X : ℝ) ^ (1 / 3 : ℝ)
  let S := (Ioc M (2 * M)).filter (fun m => m.Coprime q)
  let x (m : ℕ) := ((X : ℝ) / m - (((u : ZMod q) * (m : ZMod q)⁻¹).val : ℝ)) / q
  have hB := pointwiseBudget_ge_cube X q (by omega)
  have hT := (cube_scale X (by omega)).1
  have hT3 := (cube_scale X (by omega)).2
  change 1 ≤ T at hT
  change T ^ 3 = X at hT3
  have hB0 : 0 ≤ pointwiseBudget X q := by linarith
  have hcard : S.card ≤ M := by
    have h := card_filter_le (s := Ioc M (2 * M)) (fun m => m.Coprime q)
    change S.card ≤ (Ioc M (2 * M)).card at h
    rw [Nat.card_Ioc] at h
    omega
  have hcardR : (S.card : ℝ) ≤ M := by exact_mod_cast hcard
  change |∑ m ∈ S, (Int.fract (x m) - 1 / 2)| ≤ _
  by_cases hMT : (M : ℝ) ≤ T
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m _ => rowFrac_abs (x m)).trans ?_)
    simp only [sum_const, nsmul_eq_mul, mul_one]
    calc
      _ ≤ T := hcardR.trans hMT
      _ ≤ _ := hB.trans (by nlinarith [mul_nonneg hC.le hB0])
  let H : ℕ := ⌊(M : ℝ) / T⌋₊ + 1
  have hH : 1 ≤ H := by dsimp [H]; omega
  have hHR : (M : ℝ) / T ≤ H := by
    dsimp only [H]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hHT : (H : ℝ) * T ≤ 2 * (M : ℝ) := by
    have hM0 : 0 ≤ (M : ℝ) / T := by positivity
    have h := Nat.floor_le hM0
    have hm : (M : ℝ) / T + 1 ≤ (2 * (M : ℝ)) / T := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) / T :=
        (le_div_iff₀ (by linarith : 0 < T)).mpr (by linarith)
      rw [mul_div_assoc]
      linarith only [h1]
    apply (le_div_iff₀ (by linarith : 0 < T)).mp
    dsimp only [H]
    push_cast
    linarith
  have hHX : H ≤ X := by
    have hH2M : H ≤ 2 * M := by
      have h := le_mul_of_one_le_right (show (0 : ℝ) ≤ H by positivity) hT
      exact_mod_cast h.trans hHT
    exact hH2M.trans (h2M.trans (Nat.sqrt_le_self X))
  have hM2 : M * M ≤ X :=
    (Nat.mul_le_mul (by omega : M ≤ X.sqrt) (by omega : M ≤ X.sqrt)).trans (Nat.sqrt_le X)
  have hc : (S.card : ℝ) / ((H : ℝ) + 1) ≤ T := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := (div_le_iff₀ (by linarith : 0 < T)).mp hHR
    nlinarith
  let V (h : ℕ) := ‖∑ i ∈ S, phase ((h : ℝ) * x i)‖
  have hV (h : ℕ) (hh : h ∈ Icc 1 H) : V h ≤
      1100 * (q.divisors.card : ℝ) *
        (T / Real.sqrt H * (Real.sqrt (q.gcd h) * Real.sqrt h) +
          T * (Real.sqrt (q.gcd h) / Real.sqrt h) +
          Real.sqrt q * (1 + Real.log X) * Real.sqrt (q.gcd h)) := by
    obtain ⟨hh1, _⟩ := mem_Icc.mp hh
    let A : ℝ := (h : ℝ) * (X : ℝ) / (q : ℝ)
    let d : ℤ := -((h : ℤ) * (((u : ZMod q).val : ℕ) : ℤ))
    have hA : 0 < A := by
      have hhR : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
      have hXR : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      exact div_pos (mul_pos hhR hXR) (by exact_mod_cast NeZero.pos q)
    have hv : V h =
        ‖∑ n ∈ Ioc M (2 * M), phase (A / (n : ℝ)) * reciprocalPhase q d n‖ := by
      dsimp only [V, S, x]
      rw [rowPhase_sum q h u (Ioc M (2 * M)) (fun n => (X : ℝ) / n)]
      apply congrArg norm
      apply sum_congr rfl
      intro n _
      dsimp only [A, d]
      have he : (h : ℝ) * ((X : ℝ) / n) / (q : ℝ) =
          ((h : ℝ) * (X : ℝ) / (q : ℝ)) / n := by ring
      rw [he]
    rw [hv]
    have hg : q.gcd d.natAbs = q.gcd h := rowPhase_gcd q h u
    have he := hybrid_reciprocal_bound q M (2 * M) d hM (by omega) le_rfl A hA
    rw [hg] at he
    obtain ⟨he1, he2⟩ := reciprocal_scales hT hT3 hM hM2 hH hHT hh1
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    have hharm := harmonic_bound_by_log q X (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) hqX
    refine he.trans ?_
    calc
      _ ≤ (q.divisors.card : ℝ) * Real.sqrt (q.gcd h) *
          (900 * (T * Real.sqrt h / Real.sqrt H) +
            540 * (2 * T / Real.sqrt h) + 4 * Real.sqrt q * (1 + Real.log X)) := by
        gcongr
        simpa only [← mul_div_assoc, mul_one] using
          (mul_le_mul_of_nonneg_left he2 (by norm_num : (0 : ℝ) ≤ 540))
      _ ≤ _ := by
        have h1 : 0 ≤ T * Real.sqrt (h : ℝ) / Real.sqrt (H : ℝ) := by positivity
        have h2 : 0 ≤ T / Real.sqrt (h : ℝ) := by positivity
        have h3 : 0 ≤ Real.sqrt (q : ℝ) * (1 + Real.log X) := by positivity
        have he : (q.divisors.card : ℝ) * Real.sqrt (q.gcd h) *
            (900 * (T * Real.sqrt h / Real.sqrt H) +
              540 * (2 * T / Real.sqrt h) + 4 * Real.sqrt q * (1 + Real.log X)) ≤
            (q.divisors.card : ℝ) * Real.sqrt (q.gcd h) *
              (1100 * (T * Real.sqrt h / Real.sqrt H +
                T / Real.sqrt h + Real.sqrt q * (1 + Real.log X))) :=
          mul_le_mul_of_nonneg_left (by
            rw [mul_div_assoc (2 : ℝ) T]
            linarith only [h1, h2, h3]) (by positivity)
        exact he.trans_eq (by ring)
  have hsum := weighted_mode_budget q H X (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    hH hHX hqX T hT V hV
  have hsum' : (∑ h ∈ Icc 1 H, (1 : ℝ) / h * V h) ≤ 4400 * pointwiseBudget X q :=
    hsum.trans_eq (by unfold pointwiseBudget; dsimp only [T]; ring)
  refine (hSaw S H hH x).trans ?_
  calc
    _ ≤ C * (T + 4400 * pointwiseBudget X q) :=
      mul_le_mul_of_nonneg_left (add_le_add hc hsum') hC.le
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hB hC.le, hB0]
private theorem abs_difference_le (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

set_option maxHeartbeats 2000000 in
private theorem fixed_boundary_estimate (C : ℝ) (hC : 0 < C)
    (hSaw : ∀ (s : Finset ℕ) (H : ℕ) (_hH : 1 ≤ H) (x : ℕ → ℝ),
      |∑ i ∈ s, (Int.fract (x i) - 1 / 2)| ≤
        C * ((s.card : ℝ) / ((H : ℝ) + 1) +
          ∑ h ∈ Icc 1 H, ((1 : ℝ) / (h : ℝ)) *
            ‖∑ i ∈ s, phase ((h : ℝ) * x i)‖))
    (X q R : ℕ) [NeZero q] (hX : 2 ≤ X) (hq : 1 < q) (hqX : q ≤ X)
    (u v : (ZMod q)ˣ) (c : ℝ) :
    |rowFraction u R (fun _ => c) - rowFraction v R (fun _ => c)| ≤
      2 * (4401 * C + 1) * pointwiseBudget X q := by
  let T := (X : ℝ) ^ (1 / 3 : ℝ)
  let E := pointwiseBudget X q
  let L := Nat.mod (R + 1) q
  let S := (range L).filter (fun n => n.Coprime q)
  let x (a : (ZMod q)ˣ) (n : ℕ) := (c - (((a : ZMod q) * (n : ZMod q)⁻¹).val : ℝ)) / q
  let V (a : (ZMod q)ˣ) (h : ℕ) := ‖∑ i ∈ S, phase ((h : ℝ) * x a i)‖
  have hT : 1 ≤ T := (cube_scale X (by omega)).1
  have hE : T ≤ E := pointwiseBudget_ge_cube X q (by omega)
  have hE0 : 0 ≤ E := by linarith
  have hL : L < q := Nat.mod_lt _ (by omega)
  have hV (a : (ZMod q)ˣ) (h : ℕ) (_hh : h ∈ Icc 1 q) : V a h ≤
      1100 * (q.divisors.card : ℝ) *
        (T / Real.sqrt q * (Real.sqrt (q.gcd h) * Real.sqrt h) +
          T * (Real.sqrt (q.gcd h) / Real.sqrt h) +
          Real.sqrt q * (1 + Real.log X) * Real.sqrt (q.gcd h)) := by
    let d : ℤ := -((h : ℤ) * (((a : ZMod q).val : ℕ) : ℤ))
    have hv : V a h = ‖incompleteReciprocal q d 0 L‖ := by
      dsimp only [V, S, x]
      rw [rowPhase_sum q h a (range L) (fun _ => c)]
      unfold incompleteReciprocal
      simp only [Int.cast_zero, zero_add, ← mul_sum, norm_mul]
      have hp : ‖phase ((h : ℝ) * c / (q : ℝ))‖ = 1 := by
        rw [phase, Complex.norm_exp]
        simp
      rw [hp, one_mul]
    rw [hv]
    have hg := rowPhase_gcd q h a
    have hbound := incompleteReciprocal_norm_le_log d 0 L hL.le _
      (completeKloosterman_gcd_envelope d (fun m => completeKloosterman_weil_zmod q m d))
    rw [show q.gcd d.natAbs = q.gcd h from hg] at hbound
    have hlogq := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by omega))
    have hlog := Real.log_le_log (show (0 : ℝ) < q by exact_mod_cast (show 0 < q by omega))
      (show (q : ℝ) ≤ X by exact_mod_cast hqX)
    refine hbound.trans ?_
    have hb : (3 + 2 * Real.log q) ≤ 1100 * (1 + Real.log X) := by linarith
    have h1 : 0 ≤ T / Real.sqrt (q : ℝ) * (Real.sqrt (q.gcd h) * Real.sqrt h) := by positivity
    have h2 : 0 ≤ T * (Real.sqrt (q.gcd h) / Real.sqrt (h : ℝ)) := by positivity
    calc
      _ ≤ (1100 * (1 + Real.log X)) *
          ((q.divisors.card : ℝ) * Real.sqrt (q.gcd h) * Real.sqrt q) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ _ := by
        have he : (1100 * (1 + Real.log X)) *
            ((q.divisors.card : ℝ) * Real.sqrt (q.gcd h) * Real.sqrt q) =
            1100 * (q.divisors.card : ℝ) *
              (Real.sqrt q * (1 + Real.log X) * Real.sqrt (q.gcd h)) := by ring
        rw [he]
        gcongr
        linarith
  have hcard : (S.card : ℝ) ≤ q := by
    exact_mod_cast ((card_filter_le (s := range L) (fun n => n.Coprime q)).trans
      (by simpa using hL.le))
  have hc : (S.card : ℝ) / ((q : ℝ) + 1) ≤ T := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hT (show 0 ≤ (q : ℝ) + 1 by positivity)
    linarith
  have hs (a : (ZMod q)ˣ) : |∑ n ∈ S, (Int.fract (x a n) - 1 / 2)| ≤ (4401 * C + 1) * E := by
    have hsum := weighted_mode_budget q q X (by omega) (by omega) hqX hqX T hT (V a) (hV a)
    have hsum' : (∑ h ∈ Icc 1 q, (1 : ℝ) / h * V a h) ≤ 4400 * E :=
      hsum.trans_eq (by dsimp only [E, pointwiseBudget, T]; ring)
    refine (hSaw S q (by omega) (x a)).trans ?_
    calc
      _ ≤ C * (T + 4400 * E) := mul_le_mul_of_nonneg_left (add_le_add hc hsum') hC.le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hE hC.le, hE0]
  rw [rowFraction_const_remainder q R hq u v c]
  have hsplit (a : (ZMod q)ˣ) :
      ∑ n ∈ range L, periodicFrac q a c n =
        (∑ n ∈ S, (Int.fract (x a n) - 1 / 2)) + (S.card : ℝ) / 2 := by
    dsimp [periodicFrac, S, x]
    rw [← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  change |(∑ n ∈ range L, periodicFrac q u c n) - ∑ n ∈ range L, periodicFrac q v c n| ≤ _
  rw [hsplit u, hsplit v, add_sub_add_right_eq_sub]
  exact (abs_difference_le _ _).trans (by linarith [hs u, hs v])

set_option maxHeartbeats 2000000 in
private theorem reciprocal_prefix_bound (C : ℝ) (hC : 0 < C)
    (hSaw : ∀ (s : Finset ℕ) (H : ℕ) (_hH : 1 ≤ H) (x : ℕ → ℝ),
      |∑ i ∈ s, (Int.fract (x i) - 1 / 2)| ≤
        C * ((s.card : ℝ) / ((H : ℝ) + 1) +
          ∑ h ∈ Icc 1 H, ((1 : ℝ) / (h : ℝ)) *
            ‖∑ i ∈ s, phase ((h : ℝ) * x i)‖))
    (X q : ℕ) [NeZero q] (hX : 2 ≤ X) (hqX : q ≤ X) (u v : (ZMod q)ˣ) :
    |rowFraction u X.sqrt (fun m => (X : ℝ) / m) -
      rowFraction v X.sqrt (fun m => (X : ℝ) / m)| ≤
      4 * ((Nat.log2 X.sqrt + 1 : ℕ) : ℝ) * ((4401 * C + 1) * pointwiseBudget X q) := by
  let x (a : (ZMod q)ˣ) (n : ℕ) := ((X : ℝ) / n - (((a : ZMod q) * (n : ZMod q)⁻¹).val : ℝ)) / q
  let f (a : (ZMod q)ˣ) (n : ℕ) := if n.Coprime q then Int.fract (x a n) - 1 / 2 else 0
  let A := (4401 * C + 1) * pointwiseBudget X q
  have hA : 1 ≤ A := by
    have hT := (cube_scale X (by omega)).1.trans (pointwiseBudget_ge_cube X q (by omega))
    dsimp [A]
    nlinarith [mul_pos hC (show 0 < pointwiseBudget X q by linarith)]
  have hb (a : (ZMod q)ˣ) : |∑ n ∈ Icc 1 X.sqrt, f a n| ≤
      2 * ((Nat.log2 X.sqrt + 1 : ℕ) : ℝ) * A := by
    apply dyadic_bound_to_prefix _ _ _ (by linarith)
    · intro n
      by_cases hn : n.Coprime q
      · unfold f
        rw [ite_eq_left hn]
        exact (rowFrac_abs _).trans hA
      · unfold f
        rw [ite_eq_right hn, abs_zero]
        linarith
    · intro M hM h2M
      dsimp only [f, x]
      rw [← sum_filter]
      exact reciprocal_block C hC hSaw X q M hX hqX hM h2M a
  have hh (a : (ZMod q)ˣ) : rowFraction a X.sqrt (fun m => (X : ℝ) / m) =
      (∑ n ∈ Icc 1 X.sqrt, f a n) +
        (((Icc 1 X.sqrt).filter (fun n => n.Coprime q)).card : ℝ) / 2 := by
    dsimp [rowFraction, f, x]
    rw [← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [hh u, hh v, add_sub_add_right_eq_sub]
  exact (abs_difference_le _ _).trans (by linarith [hb u, hb v])
set_option maxHeartbeats 2000000 in
private theorem log2_sqrt_bound (X : ℕ) (hX : 2 ≤ X) :
    ((Nat.log2 X.sqrt + 1 : ℕ) : ℝ) ≤
      (1 + 1 / Real.log 2) * (1 + Real.log X) := by
  have hp : (2 : ℕ) ^ Nat.log2 X ≤ X := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self _ (by omega)
  have hpR : (2 : ℝ) ^ Nat.log2 X ≤ X := by exact_mod_cast hp
  have hlog := Real.log_le_log
    (show (0 : ℝ) < (2 : ℝ) ^ Nat.log2 X by positivity) hpR
  rw [Real.log_pow] at hlog
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hx := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega))
  have hlog' : (Nat.log2 X : ℝ) ≤ Real.log X / Real.log 2 := (le_div_iff₀ h2).mpr hlog
  have hsub : (Nat.log2 X.sqrt : ℝ) ≤ Nat.log2 X := by
    have hn : Nat.log2 X.sqrt ≤ Nat.log2 X := by
      simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) (Nat.sqrt_le_self X))
    exact_mod_cast hn
  have he : (1 + 1 / Real.log 2) * (1 + Real.log X) =
      1 + Real.log X / Real.log 2 + (1 / Real.log 2 + Real.log X) := by ring
  rw [he, Nat.cast_add, Nat.cast_one]
  linarith [one_div_pos.mpr h2]

set_option maxHeartbeats 2000000 in
private theorem analytic_pairwise (C : ℝ) (hC : 0 < C)
    (hSaw : ∀ (s : Finset ℕ) (H : ℕ) (_hH : 1 ≤ H) (x : ℕ → ℝ),
      |∑ i ∈ s, (Int.fract (x i) - 1 / 2)| ≤
        C * ((s.card : ℝ) / ((H : ℝ) + 1) +
          ∑ h ∈ Icc 1 H, ((1 : ℝ) / (h : ℝ)) *
            ‖∑ i ∈ s, phase ((h : ℝ) * x i)‖))
    (X q : ℕ) [NeZero q] (hX : 2 ≤ X) (hq : 1 < q) (hqX : q ≤ X)
    (u v : (ZMod q)ˣ) :
    |divisorClass X q u - divisorClass X q v| ≤
      12 * (4401 * C + 1) * (1 + 1 / Real.log 2) *
        ((q.divisors.card : ℝ)^2 * (1 + Real.log X)^3) *
          ((X : ℝ)^(1/3 : ℝ) + Real.sqrt q) := by
  rw [divisorClass_pairwise_rows]
  let A := (4401 * C + 1) * pointwiseBudget X q
  let L : ℝ := ((Nat.log2 X.sqrt + 1 : ℕ) : ℝ)
  have hA : 0 ≤ A := by dsimp [A, pointwiseBudget]; positivity
  have hL : 1 ≤ L := by dsimp [L]; exact_mod_cast (show 1 ≤ Nat.log2 X.sqrt + 1 by omega)
  have h0 := fixed_boundary_estimate C hC hSaw X q X.sqrt hX hq hqX u v 0
  have h1 := fixed_boundary_estimate C hC hSaw X q X.sqrt hX hq hqX u v (X.sqrt : ℝ)
  have h2 := reciprocal_prefix_bound C hC hSaw X q hX hqX u v
  let b0 := rowFraction u X.sqrt (fun _ => 0) - rowFraction v X.sqrt (fun _ => 0)
  let b1 := rowFraction u X.sqrt (fun _ => (X.sqrt : ℝ)) -
    rowFraction v X.sqrt (fun _ => (X.sqrt : ℝ))
  let b2 := rowFraction u X.sqrt (fun m => (X : ℝ) / m) -
    rowFraction v X.sqrt (fun m => (X : ℝ) / m)
  have h0' : |b0| ≤ 2 * A := h0.trans_eq (by dsimp [A]; ring)
  have h1' : |b1| ≤ 2 * A := h1.trans_eq (by dsimp [A]; ring)
  change |b2| ≤ 4 * L * A at h2
  change |b0 + b1 - 2 * b2| ≤ _
  calc
    _ ≤ |b0 + b1| + |2 * b2| := abs_difference_le _ _
    _ ≤ 12 * L * A := by
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      linarith only [abs_add_le b0 b1, h0', h1', h2,
        mul_le_mul_of_nonneg_right hL hA]
    _ ≤ 12 * ((1 + 1 / Real.log 2) * (1 + Real.log X)) * A := by
      gcongr
      exact log2_sqrt_bound X hX
    _ = _ := by dsimp [A, pointwiseBudget]; ring

set_option maxHeartbeats 2000000 in
private theorem small_modulus_estimate (ε D C : ℝ) (hε : 0 < ε) (hD : 0 < D) (hC : 0 < C)
    (hDiv : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ D * (n : ℝ)^(ε / 5))
    (hSaw : ∀ (s : Finset ℕ) (H : ℕ) (_hH : 1 ≤ H) (x : ℕ → ℝ),
      |∑ i ∈ s, (Int.fract (x i) - 1 / 2)| ≤
        C * ((s.card : ℝ) / ((H : ℝ) + 1) +
          ∑ h ∈ Icc 1 H, ((1 : ℝ) / (h : ℝ)) *
            ‖∑ i ∈ s, phase ((h : ℝ) * x i)‖))
    (X q : ℕ) [NeZero q] (hX : 2 ≤ X) (hq : 1 < q) (hqX : q ≤ X)
    (u v : (ZMod q)ˣ) :
    |divisorClass X q u - divisorClass X q v| ≤
      (12 * (4401 * C + 1) * (1 + 1 / Real.log 2) * D ^ 2 * (1 + 1 / (ε / 5)) ^ 3) *
        (X : ℝ)^ε * (Real.sqrt q + (X : ℝ)^(1/3 : ℝ)) := by
  have hδ : 0 < ε / 5 := by positivity
  let P := (X : ℝ) ^ (ε / 5)
  have hP : 1 ≤ P := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) hδ.le
  have hqR : (q : ℝ) ≤ X := by exact_mod_cast hqX
  have hDiv' : (q.divisors.card : ℝ) ≤ D * P :=
    (hDiv q (NeZero.pos q)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      hqR hδ.le) hD.le)
  have hlog : 1 + Real.log (X : ℝ) ≤ (1 + 1 / (ε / 5)) * P := by
    have h : Real.log (X : ℝ) ≤ P / (ε / 5) := Real.log_natCast_le_rpow_div X hδ
    calc
      _ ≤ P + P / (ε / 5) := add_le_add hP h
      _ = _ := by ring
  have hp5 : P ^ (5 : ℕ) = (X : ℝ) ^ ε := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    congr 1
    push_cast
    ring
  refine (analytic_pairwise C hC hSaw X q hX hq hqX u v).trans ?_
  calc
    _ ≤ 12 * (4401 * C + 1) * (1 + 1 / Real.log 2) *
        ((D * P)^2 * (((1 + 1 / (ε / 5)) * P)^3)) *
          ((X : ℝ)^(1/3 : ℝ) + Real.sqrt q) := by
      have hlog2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      gcongr
    _ = _ := by rw [← hp5]; ring

set_option maxHeartbeats 2000000 in
private theorem pointwise_bound :
    ∀ (ε : ℝ), 0 < ε →
      ∃ (C : ℝ), 0 < C ∧
        ∀ (X q : ℕ) (a : ℤ),
          2 ≤ X → 1 ≤ q → Nat.Coprime a.natAbs q →
          |(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
              (n.divisors.card : ℝ)) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
               (n.divisors.card : ℝ))| ≤
            C * (X : ℝ)^ε * (Real.sqrt (q : ℝ) + (X : ℝ)^(1/3 : ℝ)) := by
  intro ε hε
  obtain ⟨D, hD, hDiv⟩ := Conjectures.Goldbach.DivisorCountSubpower (ε / 5) (by positivity)
  obtain ⟨C, hC, hSaw⟩ := sawtooth_finset
  let K := 12 * (4401 * C + 1) * (1 + 1 / Real.log 2) * D ^ 2 * (1 + 1 / (ε / 5)) ^ 3
  have hK : 0 < K := by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); dsimp [K]; positivity
  refine ⟨K + 2 * D, by positivity, ?_⟩
  intro X q a hX hq ha
  have : NeZero q := ⟨by omega⟩
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hu : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
    exact ha
  by_cases hlarge : (X : ℝ) ≤ (q : ℝ) * Real.sqrt (q : ℝ)
  · have hDiv' (n : ℕ) (hn : 0 < n) : (n.divisors.card : ℝ) ≤ D * (n : ℝ) ^ ε :=
      (hDiv n hn).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hn) (by linarith)) hD.le)
    refine (large_modulus_bound ε D hε hD hDiv' X q a hX hq ha hlarge).trans ?_
    gcongr
    linarith
  by_cases hq1 : q = 1
  · subst q
    simp
    positivity
  have hqs : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hqR
  have hqX : q ≤ X := by
    exact_mod_cast (le_trans (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ q) hqs) (lt_of_not_ge hlarge).le)
  rw [← class_int, ← hu.unit_spec]
  refine (center_of_pairwise X q hu.unit _ (fun b =>
    small_modulus_estimate ε D C hε hD hC hDiv hSaw X q hX (by omega) hqX hu.unit b)).trans ?_
  change K * (X : ℝ)^ε * (Real.sqrt (q : ℝ) + (X : ℝ)^(1/3 : ℝ)) ≤ _
  gcongr
  linarith
theorem Conjectures.Goldbach.DivisorApSelbergHooleyPointwise : (by
  classical
  exact
    ∀ (ε : ℝ), 0 < ε →
      ∃ (C : ℝ), 0 < C ∧
        ∀ (X q : ℕ) (a : ℤ),
          2 ≤ X → 1 ≤ q → Nat.Coprime a.natAbs q →
          |(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
              (n.divisors.card : ℝ)) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
               (n.divisors.card : ℝ))| ≤
            C * (X : ℝ)^ε * (Real.sqrt (q : ℝ) + (X : ℝ)^(1/3 : ℝ))) := by
  exact pointwise_bound

