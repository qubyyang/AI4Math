import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.NatDivisors

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section
namespace CentralTwoRootSieve

-- Finite Selberg weights, using the divisor inversion from Erdos/EpsMrtMajorArc/P001.
theorem sum_lambdaSquared_mul (P : ℕ) (hP : P ≠ 0)
    (lam f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, BoundingSieve.lambdaSquared lam d * f d) =
      ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        lam a * lam b * f (Nat.lcm a b) := by
  have henlarge (g : ℕ → ℕ → ℕ → ℝ) :
      (∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then g a b d else 0) =
      ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then g a b d else 0 := by
    congr! 1 with d hd
    rw [Nat.mem_divisors] at hd
    have heq : ∀ a b, (a ∣ d ∧ b ∣ d ∧ d = Nat.lcm a b) =
        (d = Nat.lcm a b) := by
      simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1,
      sum_filter, ite_sum_zero, ← ite_and, heq]
  calc
    _ = ∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := by
      simp [BoundingSieve.lambdaSquared, sum_mul]
    _ = ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := henlarge _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      have hlcm : Nat.lcm a b ∈ P.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr
          ⟨Nat.dvd_of_mem_divisors ha, Nat.dvd_of_mem_divisors hb⟩, hP⟩
      rw [sum_ite_eq_of_mem' _ _ _ hlcm]

theorem abs_lambdaSquared_le (lam : ℕ → ℝ) (d : ℕ) :
    |BoundingSieve.lambdaSquared lam d| ≤
      BoundingSieve.lambdaSquared (fun n => |lam n|) d := by
  unfold BoundingSieve.lambdaSquared
  calc
    _ ≤ ∑ a ∈ d.divisors, |∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        |if d = Nat.lcm a b then lam a * lam b else 0| := by
      apply sum_le_sum
      intro a ha
      exact abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_ite, abs_mul, abs_zero]

theorem errSum_lambdaSquared_le (s : BoundingSieve) (lam : ℕ → ℝ) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := by
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
        BoundingSieve.lambdaSquared (fun n => |lam n|) d * |s.rem d| := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_right (abs_lambdaSquared_le lam d) (abs_nonneg _)
    _ = _ := sum_lambdaSquared_mul s.prodPrimes
      BoundingSieve.prodPrimes_ne_zero _ _

theorem errSum_lambdaSquared_le_sq (s : BoundingSieve) (lam w : ℕ → ℝ)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤ w a * w b) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      (∑ d ∈ s.prodPrimes.divisors, |lam d| * w d) ^ 2 := by
  calc
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := errSum_lambdaSquared_le s lam
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * (w a * w b) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_left (hrem a ha b hb) (by positivity)
    _ = _ := by
      rw [sq, sum_mul_sum]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      ring

theorem sum_multiples_complement (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) =
      ∑ d ∈ (P / l).divisors, f d := by
  calc
    _ = ∑ d ∈ P.divisors, if l ∣ P / d then f d else 0 := by
      rw [← Nat.sum_div_divisors P (fun d => if l ∣ d then f (P / d) else 0)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
    _ = ∑ d ∈ (P / l).divisors, f d := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hld⟩
        refine ⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))⟩
        apply (Nat.dvd_div_iff_mul_dvd hl).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd).1 hld
      · rintro ⟨hd, _⟩
        have hdP : d ∣ P := hd.trans (Nat.div_dvd_of_dvd hl)
        refine ⟨⟨hdP, hP⟩, ?_⟩
        apply (Nat.dvd_div_iff_mul_dvd hdP).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hl).1 hd

def upperInverse (P : ℕ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ x ∈ (P / d).divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)

theorem sum_upperInverse (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (y : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then upperInverse P y d else 0) = y l := by
  let f : ℕ → ℝ := fun n =>
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)
  have hmob : ∀ n > 0, ∑ d ∈ n.divisors, f d = y (P / n) := by
    apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr
    intro n hn
    rfl
  change (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) = y l
  rw [sum_multiples_complement P l hP hl f]
  rw [hmob (P / l) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))]
  rw [Nat.div_div_self hl hP]

theorem upperInverse_one (P : ℕ) (hP : P ≠ 0) (y : ℕ → ℝ) :
    upperInverse P y 1 = ∑ d ∈ P.divisors, (μ d : ℝ) * y d := by
  unfold upperInverse
  rw [Nat.div_one, Nat.sum_divisorsAntidiagonal (f := fun d e => (μ d : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]

def normalizer (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0

theorem normalizer_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < normalizer s z := by
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl
  · refine ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, ?_⟩
    rw [ite_eq_left hz]
    exact s.selbergTerms_pos (one_dvd _)

def optimalDiagonal (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ≤ z then (μ d : ℝ) * s.selbergTerms d / normalizer s z else 0

def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    upperInverse s.prodPrimes (optimalDiagonal s z) d / s.nu d else 0

theorem optimalWeight_transform (s : BoundingSieve) (z l : ℕ)
    (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors,
      if l ∣ d then s.nu d * optimalWeight s z d else 0) =
      optimalDiagonal s z l := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d then upperInverse s.prodPrimes (optimalDiagonal s z) d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      rw [optimalWeight, ite_eq_left hdP]
      have hnu := s.nu_ne_zero hdP
      congr 1
      field_simp
    _ = _ := sum_upperInverse _ _ s.prodPrimes_ne_zero hl _

theorem optimalWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  rw [optimalWeight, ite_eq_left (one_dvd _), s.nu_mult.map_one, div_one,
    upperInverse_one _ s.prodPrimes_ne_zero]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs with he
      · rw [mul_div_assoc, ← mul_assoc, ← pow_two, hmu, one_mul]
      · simp
    _ = 1 := div_self hG

theorem mainSum_optimalWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) =
      1 / normalizer s z := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      have hg : s.selbergTerms d ≠ 0 := (s.selbergTerms_pos hdP).ne'
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      rw [optimalWeight_transform s z d hdP]
      unfold optimalDiagonal
      split_ifs with he
      · rw [div_pow, mul_pow, hmu, one_mul]
        field_simp
      · simp
    _ = 1 / normalizer s z := by
      change normalizer s z / normalizer s z ^ 2 = _
      field_simp

theorem upperInverse_eq_sum_multiples (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (y : ℕ → ℝ) :
    upperInverse P y d =
      ∑ e ∈ P.divisors, if d ∣ e then (μ (e / d) : ℝ) * y e else 0 := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℝ) * y (P / b)),
    ← sum_multiples_complement P d hP hd
      (fun e => (μ ((P / d) / e) : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro e he
  have heP := Nat.dvd_of_mem_divisors he
  rw [Nat.div_div_self heP hP]
  split_ifs with hde
  · have hPe : 0 < P / e := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) heP)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP heP))
    have hquot : (P / d) / (P / e) = e / d := by
      rw [← Nat.div_mul_div heP hde, Nat.mul_comm, Nat.mul_div_cancel _ hPe]
    rw [hquot]
  · rfl

theorem sum_multiples_eq (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (f : ℕ → ℝ) :
    (∑ e ∈ P.divisors, if d ∣ e then f e else 0) =
      ∑ t ∈ (P / d).divisors, f (d * t) := by
  calc
    _ = ∑ e ∈ P.divisors, if d ∣ e then f (P / (P / e)) else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hP]
    _ = ∑ t ∈ (P / d).divisors, f (P / t) :=
      sum_multiples_complement P d hP hd (fun t => f (P / t))
    _ = ∑ t ∈ (P / d).divisors, f (d * t) := by
      rw [← Nat.sum_div_divisors (P / d) (fun t => f (P / t))]
      apply Finset.sum_congr rfl
      intro t ht
      have htQ := Nat.dvd_of_mem_divisors ht
      have hQpos : 0 < P / d := Nat.div_pos
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hd)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hd))
      have hQt : 0 < (P / d) / t := Nat.div_pos (Nat.le_of_dvd hQpos htQ)
        (Nat.pos_of_mem_divisors ht)
      have hprod : ((P / d) / t) * (d * t) = P := by
        calc
          _ = d * (((P / d) / t) * t) := by ring
          _ = d * (P / d) := by rw [Nat.div_mul_cancel htQ]
          _ = P := Nat.mul_div_cancel' hd
      congr 1
      conv_lhs => arg 1; rw [← hprod]
      exact Nat.mul_div_cancel_left (d * t) hQt

theorem moebius_div_mul (e d : ℕ) (he : Squarefree e) (hd : d ∣ e) :
    (μ (e / d) : ℝ) * (μ e : ℝ) = (μ d : ℝ) := by
  have hm : d * (e / d) = e := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (e / d) := Nat.coprime_of_squarefree_mul (hm.symm ▸ he)
  have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [hm] at hmu
  have heq : (μ e : ℝ) = (μ d : ℝ) * (μ (e / d) : ℝ) := by exact_mod_cast hmu
  have hsquare : (μ (e / d) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
      (he.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [heq]
  calc
    _ = (μ d : ℝ) * (μ (e / d) : ℝ) ^ 2 := by ring
    _ = _ := by rw [hsquare, mul_one]

def complementNormalizer (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ t ∈ (s.prodPrimes / d).divisors, if t ≤ z / d then s.selbergTerms t else 0

theorem optimalWeight_formula (s : BoundingSieve) (z d : ℕ)
    (hd : d ∣ s.prodPrimes) :
    optimalWeight s z d = (μ d : ℝ) * s.selbergTerms d / s.nu d *
      (complementNormalizer s z d / normalizer s z) := by
  rw [optimalWeight, ite_eq_left hd,
    upperInverse_eq_sum_multiples _ _ s.prodPrimes_ne_zero hd]
  have hdpos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  have hsum :
      (∑ e ∈ s.prodPrimes.divisors,
        if d ∣ e then (μ (e / d) : ℝ) * optimalDiagonal s z e else 0) =
      (μ d : ℝ) / normalizer s z *
        (s.selbergTerms d * complementNormalizer s z d) := by
    calc
      _ = (μ d : ℝ) / normalizer s z *
          (∑ e ∈ s.prodPrimes.divisors,
            if d ∣ e then (if e ≤ z then s.selbergTerms e else 0) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hde : d ∣ e
        · rw [ite_eq_left hde, ite_eq_left hde]
          unfold optimalDiagonal
          split_ifs with hez
          · rw [mul_div_assoc, ← mul_assoc,
              moebius_div_mul e d (s.squarefree_of_mem_divisors_prodPrimes he) hde]
            ring
          · simp
        · simp [hde]
      _ = (μ d : ℝ) / normalizer s z *
          (∑ t ∈ (s.prodPrimes / d).divisors,
            if d * t ≤ z then s.selbergTerms (d * t) else 0) := by
        rw [sum_multiples_eq _ _ s.prodPrimes_ne_zero hd]
      _ = _ := by
        congr 1
        unfold complementNormalizer
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have htQ := Nat.dvd_of_mem_divisors ht
        have hdt : d * t ∣ s.prodPrimes := by
          simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hd).1 htQ
        have hcop : d.Coprime t := Nat.coprime_of_squarefree_mul
          (s.squarefree_of_dvd_prodPrimes hdt)
        have hiff : d * t ≤ z ↔ t ≤ z / d := by
          rw [Nat.le_div_iff_mul_le hdpos, Nat.mul_comm]
        simp only [hiff]
        split_ifs
        · exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
        · simp
  rw [hsum]
  ring

-- The complementary divisor sum bound from Erdos/EpsMrtMajorArc/P006.
theorem sum_coprime_divisors {a b : ℕ} (hab : a.Coprime b) (f : ℕ → ℝ) :
    (∑ d ∈ (a * b).divisors, f d) =
      ∑ e ∈ a.divisors, ∑ t ∈ b.divisors, f (e * t) := by
  rw [hab.divisors_mul]
  simp only [sum_map]
  exact (sum_attach (a.divisors ×ˢ b.divisors)
    (fun p : ℕ × ℕ => f (p.1 * p.2))).trans (sum_product _ _ _)

theorem coprime_complement (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    d.Coprime (s.prodPrimes / d) := by
  apply Nat.coprime_of_squarefree_mul
  simpa only [Nat.mul_div_cancel' hd] using s.prodPrimes_squarefree

theorem normalizer_decompose (s : BoundingSieve) (z : ℕ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    normalizer s z =
      ∑ e ∈ d.divisors, ∑ t ∈ (s.prodPrimes / d).divisors,
        if e * t ≤ z then s.selbergTerms e * s.selbergTerms t else 0 := by
  have hcop := coprime_complement s hd
  unfold normalizer
  conv_lhs => rw [← Nat.mul_div_cancel' hd]
  rw [sum_coprime_divisors hcop]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro t ht
  rw [s.selbergTerms_isMultiplicative.map_mul_of_coprime
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors he) |>.coprime_dvd_right
      (Nat.dvd_of_mem_divisors ht))]

theorem sum_selbergTerms_divisors (s : BoundingSieve) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    (∑ e ∈ d.divisors, s.selbergTerms e) = s.selbergTerms d / s.nu d := by
  have h := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
  rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd] at h
  simpa only [div_eq_mul_inv] using h

theorem truncated_complement_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if d * t ≤ z then s.selbergTerms t else 0) ≤ normalizer s z := by
  rw [← sum_selbergTerms_divisors s hd, sum_mul,
    normalizer_decompose s z hd]
  apply sum_le_sum
  intro e he
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have heP := (Nat.dvd_of_mem_divisors he).trans hd
  have htP := (Nat.dvd_of_mem_divisors ht).trans (Nat.div_dvd_of_dvd hd)
  have he0 := (s.selbergTerms_pos heP).le
  have ht0 := (s.selbergTerms_pos htP).le
  by_cases hdt : d * t ≤ z
  · have het : e * t ≤ z :=
      (Nat.mul_le_mul_right t (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd))
        (Nat.dvd_of_mem_divisors he))).trans hdt
    simp only [ite_eq_left hdt, ite_eq_left het, le_refl]
  · simp only [ite_eq_right hdt, mul_zero]
    split_ifs <;> positivity

theorem truncated_div_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0) ≤ normalizer s z := by
  have hd0 : 0 < d :=
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  simpa only [Nat.le_div_iff_mul_le hd0, Nat.mul_comm] using
    truncated_complement_sum_le_normalizer s z hd

theorem abs_normalized_complement_le_one (s : BoundingSieve) {z : ℕ}
    (hz : 1 ≤ z) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    |(μ d : ℝ) * (s.selbergTerms d / s.nu d) /
        normalizer s z *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0)| ≤ 1 := by
  have hG := normalizer_pos s hz
  have hnu := s.nu_pos_of_dvd_prodPrimes hd
  have hg := s.selbergTerms_pos hd
  have hsum : 0 ≤ ∑ t ∈ (s.prodPrimes / d).divisors,
      if t ≤ z / d then s.selbergTerms t else 0 := by
    apply sum_nonneg
    intro t ht
    split_ifs
    · exact (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors ht).trans
        (Nat.div_dvd_of_dvd hd))).le
    · exact le_rfl
  have hmu : |(μ d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (s.squarefree_of_dvd_prodPrimes hd)
  rw [abs_mul, abs_div, abs_mul, hmu, one_mul,
    abs_of_pos (div_pos hg hnu), abs_of_pos hG, abs_of_nonneg hsum]
  rw [div_mul_eq_mul_div, div_le_one hG]
  exact truncated_div_sum_le_normalizer s z hd


end CentralTwoRootSieve

namespace CentralTwoRootSieve

theorem weight_abs_le_one (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z)
    (hd : d ∣ s.prodPrimes) : |optimalWeight s z d| ≤ 1 := by
  rw [optimalWeight_formula s z d hd]
  convert abs_normalized_complement_le_one s hz hd using 2
  unfold complementNormalizer
  ring

theorem weight_zero (s : BoundingSieve) {z d : ℕ} (hd : d ∣ s.prodPrimes)
    (hlt : z < d) : optimalWeight s z d = 0 := by
  have hpos : 0 < d := Nat.pos_of_ne_zero
    (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  have hdiv : z / d = 0 := Nat.div_eq_of_lt hlt
  rw [optimalWeight_formula s z d hd, complementNormalizer, hdiv, sum_eq_zero]
  · simp
  · intro t ht
    rw [ite_eq_right (by have := Nat.pos_of_mem_divisors ht; omega)]

theorem integer_interval_error {a b : ℝ} (hab : a ≤ b) :
    |((Icc ⌈a⌉ ⌊b⌋).card : ℝ) - (b - a)| ≤ 1 := by
  have hends : ⌈a⌉ ≤ ⌊b⌋ + 1 :=
    Int.ceil_le.mpr (hab.trans (Int.lt_floor_add_one b).le |>.trans_eq (by push_cast; rfl))
  have hcard : ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) =
      (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
    exact_mod_cast Int.card_Icc_of_le _ _ hends
  rw [hcard, abs_le]
  constructor <;> linarith [Int.floor_le b, Int.lt_floor_add_one b,
    Int.le_ceil a, Int.ceil_lt_add_one a]

theorem residue_interval_error (I : Finset ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hI : ∀ r : ℕ, r ∈ I ↔ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b)
    {d : ℕ} [NeZero d] (x : ZMod d) :
    |(((I.filter fun r : ℕ => (r : ZMod d) = x).card : ℕ) : ℝ) -
      (b - a) / d| ≤ 1 := by
  let A : ℝ := (a - x.val) / d
  let B : ℝ := (b - x.val) / d
  let f : ℤ → ℤ := fun k => (x.val : ℤ) + (d : ℤ) * k
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hf (k : ℤ) : ((f k : ℤ) : ℝ) = x.val + (d : ℝ) * k := by push_cast [f]; rfl
  have hmem (k : ℤ) : k ∈ Icc ⌈A⌉ ⌊B⌋ ↔ a ≤ (f k : ℝ) ∧ (f k : ℝ) ≤ b := by
    rw [mem_Icc, Int.ceil_le, Int.le_floor, hf]
    dsimp [A, B]
    rw [div_le_iff₀ hd, le_div_iff₀ hd]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hnonneg (k : ℤ) (hk : k ∈ Icc ⌈A⌉ ⌊B⌋) : 0 ≤ f k := by
    exact_mod_cast ha.trans ((hmem k).1 hk).1
  have hcast (k : ℤ) (hk : k ∈ Icc ⌈A⌉ ⌊B⌋) : ((f k).toNat : ℤ) = f k :=
    Int.toNat_of_nonneg (hnonneg k hk)
  have hc : (I.filter fun r : ℕ => (r : ZMod d) = x).card =
      (Icc ⌈A⌉ ⌊B⌋).card := by
    symm
    apply card_bij (fun k _ => (f k).toNat)
    · intro k hk
      rw [mem_filter, hI]
      refine ⟨?_, ?_⟩
      · have he : ((f k).toNat : ℝ) = (f k : ℝ) := by exact_mod_cast hcast k hk
        rw [he]
        exact (hmem k).1 hk
      · rw [← Int.cast_natCast, hcast k hk]
        simp [f]
    · intro k hk l hl h
      have he : f k = f l := by
        rw [← hcast k hk, ← hcast l hl, h]
      dsimp [f] at he
      exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne d) (add_left_cancel he)
    · intro r hr
      rw [mem_filter, hI] at hr
      have hz : (((r : ℤ) - (x.val : ℤ) : ℤ) : ZMod d) = 0 := by
        push_cast
        rw [hr.2, ZMod.natCast_zmod_val, sub_self]
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz
      have he : f k = (r : ℤ) := by dsimp [f]; linarith
      refine ⟨k, (hmem k).2 ?_, by simp [he]⟩
      simpa [he] using hr.1
  rw [hc]
  have hAB : A ≤ B := div_le_div_of_nonneg_right (sub_le_sub_right hab _) hd.le
  have hlen : B - A = (b - a) / d := by dsimp [A, B]; ring
  simpa only [hlen] using integer_interval_error hAB

end CentralTwoRootSieve

namespace CentralTwoRootSieve

def rootNumber (N c p : ℕ) : ℕ := if p ∣ N * c then 1 else 2

def roots (N c d : ℕ) [NeZero d] : Finset (ZMod d) :=
  univ.filter (fun x => x * ((N : ZMod d) - (c : ZMod d) * x) = 0)

theorem roots_prime (N c p : ℕ) (hc : N.Coprime c) (hp : p.Prime) [NeZero p] :
    (roots N c p).card = rootNumber N c p := by
  let : Fact p.Prime := ⟨hp⟩
  let n : ZMod p := N
  let k : ZMod p := c
  have hz : ∀ x : ZMod p, x ∈ roots N c p ↔ x = 0 ∨ k * x = n := by
    intro x
    simp only [roots, mem_filter, mem_univ, true_and, mul_eq_zero, sub_eq_zero, n, k]
    rw [eq_comm (a := (N : ZMod p))]
  have hn : n = 0 ↔ p ∣ N := ZMod.natCast_eq_zero_iff N p
  have hk : k = 0 ↔ p ∣ c := ZMod.natCast_eq_zero_iff c p
  by_cases hk0 : k = 0
  · have hn0 : n ≠ 0 := by
      intro hn0
      have h := Nat.dvd_gcd (hn.mp hn0) (hk.mp hk0)
      rw [hc.gcd_eq_one] at h
      exact hp.not_dvd_one h
    have he : roots N c p = {0} := by
      ext x
      simp [hz, hk0, Ne.symm hn0]
    rw [he, card_singleton, rootNumber, ite_eq_left (dvd_mul_of_dvd_right (hk.mp hk0) N)]
  · have heq (x : ZMod p) : k * x = n ↔ x = n / k := by
      rw [eq_div_iff hk0, mul_comm]
    have he : roots N c p = {0, n / k} := by
      ext x
      simp [hz, heq]
    rw [he, rootNumber]
    simp only [hp.dvd_mul, ← hn, ← hk, or_iff_left hk0]
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hneq : (0 : ZMod p) ≠ n / k := by
        exact Ne.symm (div_ne_zero hn0 hk0)
      simp [hn0, hneq]

theorem roots_mul (N c u v : ℕ) [NeZero u] [NeZero v] [NeZero (u * v)]
    (h : u.Coprime v) :
    (roots N c (u * v)).card = (roots N c u).card * (roots N c v).card := by
  classical
  let e := ZMod.chineseRemainder h
  have he : (roots N c (u * v)).map e.toEquiv.toEmbedding =
      (roots N c u) ×ˢ (roots N c v) := by
    ext x
    rw [mem_map_equiv, mem_product]
    simp only [roots, mem_filter, mem_univ, true_and]
    rw [← e.injective.eq_iff, ZeroHomClass.map_zero, map_mul, map_sub, map_mul, map_natCast,
      map_natCast]
    change e (e.symm x) * ((N : ZMod u × ZMod v) - (c : ZMod u × ZMod v) *
      e (e.symm x)) = 0 ↔ _
    rw [RingEquiv.apply_symm_apply]
    exact Prod.ext_iff
  rw [← card_map e.toEquiv.toEmbedding, he, card_product]

def density (N c : ℕ) : ArithmeticFunction ℝ :=
  .prodPrimeFactors (fun p => (rootNumber N c p : ℝ) / p)

theorem density_mult (N c : ℕ) : (density N c).IsMultiplicative :=
  IsMultiplicative.prodPrimeFactors _

theorem density_prime (N c p : ℕ) (hp : p.Prime) :
    density N c p = (rootNumber N c p : ℝ) / p := by
  simp [density, hp.ne_zero, hp.primeFactors]

theorem roots_density (N c d : ℕ) (hc : N.Coprime c) (hd : Squarefree d)
    [NeZero d] : ((roots N c d).card : ℝ) / d = density N c d := by
  suffices ∀ d, ∀ h : Squarefree d, ∀ i : NeZero d,
      ((@roots N c d i).card : ℝ) / d = density N c d by exact this d hd inferInstance
  apply Nat.recOnMul
  · intro h
    exact (h.ne_zero rfl).elim
  · intro _ _
    have he : roots N c 1 = univ := by
      ext x
      simp only [roots, mem_filter, mem_univ, true_and, iff_true]
      exact Subsingleton.elim _ _
    rw [he, card_univ, ZMod.card, (density_mult N c).map_one]
    norm_num
  · intro p hp _ _
    rw [roots_prime N c p hc hp, density_prime N c p hp]
  · intro u v hu hv hsq _
    obtain ⟨huv, hsu, hsv⟩ := Nat.squarefree_mul_iff.mp hsq
    let : NeZero u := ⟨hsu.ne_zero⟩
    let : NeZero v := ⟨hsv.ne_zero⟩
    rw [roots_mul N c u v huv, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm,
      hu hsu inferInstance, hv hsv inferInstance, (density_mult N c).map_mul_of_coprime huv]

theorem roots_le_divisors (N c d : ℕ) (hc : N.Coprime c) (hd : Squarefree d)
    [NeZero d] : (roots N c d).card ≤ d.divisors.card := by
  suffices ∀ d, Squarefree d → ∀ i : NeZero d,
      (@roots N c d i).card ≤ d.divisors.card by exact this d hd inferInstance
  apply Nat.recOnMul
  · intro h
    exact (h.ne_zero rfl).elim
  · intro _ _
    simpa using (card_le_univ (roots N c 1))
  · intro p hp _ _
    rw [roots_prime N c p hc hp, hp.divisors, card_pair hp.ne_one.symm]
    unfold rootNumber
    split_ifs <;> omega
  · intro u v hu hv hsq _
    obtain ⟨huv, hsu, hsv⟩ := Nat.squarefree_mul_iff.mp hsq
    let : NeZero u := ⟨hsu.ne_zero⟩
    let : NeZero v := ⟨hsv.ne_zero⟩
    rw [roots_mul N c u v huv, huv.card_divisors_mul]
    exact Nat.mul_le_mul (hu hsu inferInstance) (hv hsv inferInstance)

theorem interval_error (I : Finset ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hI : ∀ r : ℕ, r ∈ I ↔ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b)
    (N c d : ℕ) [NeZero d] (hsub : ∀ r ∈ I, c * r ≤ N) :
    |(((I.filter fun r => d ∣ r * (N - c * r)).card : ℕ) : ℝ) -
      (b - a) * ((roots N c d).card : ℝ) / d| ≤ (roots N c d).card := by
  let J := I.filter (fun r => d ∣ r * (N - c * r))
  have hm (r : ℕ) (hr : r ∈ I) :
      (r : ZMod d) ∈ roots N c d ↔ d ∣ r * (N - c * r) := by
    simp only [roots, mem_filter, mem_univ, true_and]
    rw [← Nat.cast_mul, ← Nat.cast_sub (hsub r hr), ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff]
  have hcard : J.card = ∑ x ∈ roots N c d, (I.filter fun r : ℕ => (r : ZMod d) = x).card := by
    rw [card_eq_sum_card_fiberwise (f := fun r : ℕ => (r : ZMod d)) (t := roots N c d)
      (fun r hr => (hm r (mem_filter.mp hr).1).mpr (mem_filter.mp hr).2)]
    apply sum_congr rfl
    intro x hx
    congr 1
    ext r
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, (hm r h.1).mp (h.2.symm ▸ hx)⟩, h.2⟩⟩
  change |(J.card : ℝ) - _| ≤ _
  rw [hcard, Nat.cast_sum]
  have he : (b - a) * ((roots N c d).card : ℝ) / d =
      ∑ _x ∈ roots N c d, (b - a) / d := by
    rw [sum_const, nsmul_eq_mul]
    ring
  rw [he, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum fun x (_ : x ∈ roots N c d) =>
    residue_interval_error I ha hab hI x)

end CentralTwoRootSieve

namespace CentralTwoRootSieve

open scoped Pointwise

theorem divisors_lcm_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a.lcm b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  calc
    _ ≤ (a * b).divisors.card := by
      apply card_le_card
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans
        (Nat.lcm_dvd_mul a b), mul_ne_zero ha hb⟩
    _ ≤ _ := by rw [Nat.divisors_mul]; exact card_mul_le

theorem sum_divisor_count_le (R : ℕ) :
    (∑ d ∈ Icc 1 R, (d.divisors.card : ℝ)) ≤ (R : ℝ) * (1 + Real.log R) := by
  have hmap : (range R).map ⟨Nat.succ, Nat.succ_injective⟩ = Icc 1 R := by
    ext d
    simp only [mem_map, Function.Embedding.coeFn_mk, mem_range, mem_Icc, Nat.succ_eq_add_one]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hd
      exact ⟨d - 1, by omega, by omega⟩
  have hdiv (j : ℕ) (hj : j ∈ range R) :
      (j + 1).divisors = ((range R).filter (fun i => i + 1 ∣ j + 1)).map
        ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext d
    simp only [Nat.mem_divisors,
      mem_map, mem_filter, mem_range, Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
    constructor
    · rintro ⟨hd, _⟩
      have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos j)
      have hle := Nat.le_of_dvd (Nat.succ_pos j) hd
      exact ⟨d - 1, ⟨by simp only [mem_range] at hj; omega, by simpa [show d - 1 + 1 = d by omega]⟩,
        by omega⟩
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      exact ⟨hi, Nat.succ_ne_zero j⟩
  calc
    _ = ∑ j ∈ range R, ∑ i ∈ range R, if i + 1 ∣ j + 1 then (1 : ℝ) else 0 := by
      rw [← hmap, sum_map]
      apply sum_congr rfl
      intro j hj
      simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, hdiv j hj,
        card_map, ← sum_filter, sum_const, nsmul_one]
    _ = ∑ i ∈ range R, (↑(R / (i + 1)) : ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter, sum_const, nsmul_one, Nat.card_multiples]
    _ ≤ ∑ i ∈ range R, (R : ℝ) * (↑(i + 1) : ℝ)⁻¹ := by
      exact sum_le_sum fun i _ => by
        rw [← div_eq_mul_inv]
        exact Nat.cast_div_le
    _ = (R : ℝ) * (harmonic R : ℝ) := by
      rw [harmonic, Rat.cast_sum, mul_sum]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log R) (Nat.cast_nonneg _)

theorem sieve_with_divisor_error (s : BoundingSieve) {R : ℕ} (hR : 1 ≤ R)
    (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ (d.divisors.card : ℝ)) :
    s.siftedSum ≤ s.totalMass / normalizer s R + ((R : ℝ) * (1 + Real.log R)) ^ 2 := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (optimalWeight s R))
    (BoundingSieve.upperMoebius_lambdaSquared _ (optimalWeight_one s hR))
  rw [mainSum_optimalWeight s hR, mul_one_div] at h
  refine h.trans (add_le_add le_rfl ?_)
  refine (errSum_lambdaSquared_le_sq s _ (fun d => (d.divisors.card : ℝ)) ?_).trans ?_
  · intro a ha b hb
    have hlcm := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    have hτ := divisors_lcm_le (Nat.pos_of_mem_divisors ha).ne'
      (Nat.pos_of_mem_divisors hb).ne'
    exact (hrem _ hlcm).trans (by exact_mod_cast hτ)
  · apply pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) _ 2
    refine le_trans ?_ (sum_divisor_count_le R)
    calc
      _ ≤ ∑ d ∈ s.prodPrimes.divisors, if d ≤ R then (d.divisors.card : ℝ) else 0 := by
        apply sum_le_sum
        intro d hd
        have hdP := Nat.dvd_of_mem_divisors hd
        split_ifs with hdz
        · simpa using mul_le_mul_of_nonneg_right (weight_abs_le_one s hR hdP)
            (Nat.cast_nonneg (α := ℝ) d.divisors.card)
        · simp [weight_zero s hdP (lt_of_not_ge hdz)]
      _ ≤ _ := by
        rw [← sum_filter]
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,
            (mem_filter.mp hd).2⟩
        · intros
          positivity

theorem weigh_image (I : Finset ℕ) (F : ℕ → ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (∑ n ∈ I.image F, if q n then ((I.filter fun r => F r = n).card : ℝ) else 0) =
      ((I.filter fun r => q (F r)).card : ℝ) := by
  classical
  rw [← sum_filter, ← Nat.cast_sum, Nat.cast_inj]
  symm
  rw [card_eq_sum_card_fiberwise (f := F) (t := (I.image F).filter q)
    (fun r hr => mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hr).1,
      (mem_filter.mp hr).2⟩)]
  apply sum_congr rfl
  intro n hn
  congr 1
  ext r
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ (mem_filter.mp hn).2⟩, h.2⟩⟩

end CentralTwoRootSieve

theorem Conjectures.Goldbach.FixedEvenTwoRootSieveCentralIntervalError : (by
  classical
  exact ∀ (N c R : ℕ), Even N → 0 < c → Nat.Coprime N c → 1 ≤ R → 4*c*R < N →
    let ν := fun p : ℕ => if p ∣ N*c then (1 : ℝ) else 2
    let G := ∑ d ∈ (Finset.Icc 1 R).filter Squarefree,
      ∏ p ∈ d.primeFactors, ν p / ((p : ℝ) - ν p)
    let I := (Finset.range (N+1)).filter
      (fun r => N ≤ 4*c*r ∧ 4*c*r ≤ 3*N)
    let C := (I.filter (fun r => r.Prime ∧ (N-c*r).Prime)).card
    (C : ℝ) ≤ (N : ℝ) / (2 * c * G) + ((R : ℝ) * (1 + Real.log R))^2) := by
  classical
  intro N c R hN hc hcop hR hcut
  let ν : ℕ → ℝ := fun p => if p ∣ N * c then 1 else 2
  let G := ∑ d ∈ (Icc 1 R).filter Squarefree,
    ∏ p ∈ d.primeFactors, ν p / ((p : ℝ) - ν p)
  let I := (range (N + 1)).filter (fun r => N ≤ 4 * c * r ∧ 4 * c * r ≤ 3 * N)
  let C := (I.filter (fun r => r.Prime ∧ (N - c * r).Prime)).card
  change (C : ℝ) ≤ (N : ℝ) / (2 * c * G) + ((R : ℝ) * (1 + Real.log R)) ^ 2
  open CentralTwoRootSieve in
  have hν (p : ℕ) : (rootNumber N c p : ℝ) = ν p := by
    by_cases h : p ∣ N * c <;> simp [rootNumber, ν, h]
  open CentralTwoRootSieve in
  have hpν (p : ℕ) (hp : p.Prime) : 0 < ν p ∧ ν p < (p : ℝ) := by
    have hp2 : 2 ≤ p := hp.two_le
    by_cases h : p ∣ N * c
    · have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      simp only [ν, ite_eq_left h]
      constructor <;> linarith
    · have hp3 : 3 ≤ p := by
        by_contra! hlt
        have he : p = 2 := by omega
        have h2 : 2 ∣ N := even_iff_two_dvd.mp hN
        exact h (he ▸ dvd_mul_of_dvd_left h2 c)
      have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      simp only [ν, ite_eq_right h]
      constructor <;> linarith
  let a : ℝ := (N : ℝ) / (4 * c)
  let b : ℝ := (3 * (N : ℝ)) / (4 * c)
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hden : 0 < (4 : ℝ) * c := by positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N]) hden.le
  have hb : b ≤ (N : ℝ) := by
    rw [show b = 3 * (N : ℝ) / (4 * c) by rfl, div_le_iff₀ hden]
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (Nat.cast_nonneg (α := ℝ) N)]
  have hI (r : ℕ) : r ∈ I ↔ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ b := by
    simp only [I, mem_filter, mem_range, a, b, div_le_iff₀ hden, le_div_iff₀ hden]
    have hl : (↑N : ℝ) ≤ (↑r : ℝ) * (4 * ↑c) ↔ N ≤ 4 * c * r := by
      rw [mul_comm (↑r : ℝ)]
      norm_cast
    have hu : (↑r : ℝ) * (4 * ↑c) ≤ 3 * ↑N ↔ 4 * c * r ≤ 3 * N := by
      rw [mul_comm (↑r : ℝ)]
      norm_cast
    rw [hl, hu]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    have hr : (r : ℝ) ≤ N := ((le_div_iff₀ hden).mpr (hu.mpr h.2)).trans hb
    exact Nat.lt_succ_of_le (by exact_mod_cast hr)
  have hsub (r : ℕ) (hr : r ∈ I) : c * r ≤ N := by
    have h := (mem_filter.mp hr).2.2
    rw [mul_assoc] at h
    omega
  let F (r : ℕ) := r * (N - c * r)
  let P := primorial R
  open CentralTwoRootSieve in
  let s : BoundingSieve :=
    { support := I.image F
      prodPrimes := P
      prodPrimes_squarefree := squarefree_primorial R
      weights := fun n => ((I.filter fun r => F r = n).card : ℝ)
      weights_nonneg := fun _ => Nat.cast_nonneg _
      totalMass := b - a
      nu := density N c
      nu_mult := density_mult N c
      nu_pos_of_prime := fun p hp _ => by
        rw [density_prime N c p hp, hν p]
        exact div_pos (hpν p hp).1 (by exact_mod_cast hp.pos)
      nu_lt_one_of_prime := fun p hp _ => by
        rw [density_prime N c p hp, hν p, div_lt_one (by exact_mod_cast hp.pos)]
        exact (hpν p hp).2 }
  open CentralTwoRootSieve in
  have hrem (d : ℕ) (hd : d ∣ s.prodPrimes) : |s.rem d| ≤ (d.divisors.card : ℝ) := by
    have hsq := s.squarefree_of_dvd_prodPrimes hd
    let : NeZero d := ⟨hsq.ne_zero⟩
    have he := interval_error I ha hab hI N c d hsub
    rw [mul_div_assoc, roots_density N c d hcop hsq, mul_comm (b - a)] at he
    have hm : s.multSum d = ((I.filter fun r => d ∣ F r).card : ℝ) :=
      weigh_image I F (fun n => d ∣ n)
    rw [BoundingSieve.rem, hm]
    exact he.trans (by exact_mod_cast roots_le_divisors N c d hcop hsq)
  open CentralTwoRootSieve in
  have hG : normalizer s R = G := by
    unfold normalizer
    rw [← sum_filter]
    have hs : (s.prodPrimes.divisors.filter fun d => d ≤ R) = (Icc 1 R).filter Squarefree := by
      ext d
      simp only [mem_filter, mem_Icc]
      refine ⟨fun h => ⟨⟨Nat.pos_of_mem_divisors h.1, h.2⟩,
        s.squarefree_of_mem_divisors_prodPrimes h.1⟩, fun h => ⟨?_, h.1.2⟩⟩
      exact Nat.mem_divisors.mpr ⟨h.2.dvd_primorial.trans
        (primorial_dvd_primorial h.1.2), s.prodPrimes_ne_zero⟩
    apply sum_congr hs
    intro d hd
    have hdP : d ∣ s.prodPrimes := (mem_filter.mp hd).2.dvd_primorial.trans
      (primorial_dvd_primorial (mem_Icc.mp (mem_filter.mp hd).1).2)
    rw [BoundingSieve.selbergTerms_apply, ← s.prod_primeFactors_nu hdP, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    change density N c p * (1 - density N c p)⁻¹ = _
    rw [density_prime N c p hpp, hν p]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hp1 := (hpν p hpp).2
    field_simp
  open CentralTwoRootSieve in
  have hC : (C : ℝ) ≤ s.siftedSum := by
    have hs : s.siftedSum = ((I.filter fun r => P.Coprime (F r)).card : ℝ) :=
      weigh_image I F (fun n => P.Coprime n)
    rw [hs, Nat.cast_le]
    apply card_le_card
    intro r hr
    obtain ⟨hrI, hrp, hsp⟩ := mem_filter.mp hr
    apply mem_filter.mpr
    refine ⟨hrI, ?_⟩
    have hleft := (mem_filter.mp hrI).2.1
    have hright := (mem_filter.mp hrI).2.2
    have hRr : R < r := by
      by_contra! h
      exact (not_lt_of_ge hleft) ((Nat.mul_le_mul_left (4 * c) h).trans_lt hcut)
    have hRs : R < N - c * r := by
      have hcr := hsub r hrI
      have hR4 : 4 * R ≤ 4 * c * R := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left 4 (by simpa using Nat.mul_le_mul_right R hc)
      rw [mul_assoc] at hright
      omega
    by_contra h
    obtain ⟨p, hp, hpP, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpR : p ≤ R := hp.dvd_primorial_iff.mp hpP
    rcases hp.dvd_mul.mp hpd with hpr | hps
    · exact (not_lt_of_ge hpR) ((Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr ▸ hRr)
    · exact (not_lt_of_ge hpR) ((Nat.prime_dvd_prime_iff_eq hp hsp).mp hps ▸ hRs)
  open CentralTwoRootSieve in
  have hs := hC.trans (sieve_with_divisor_error s hR hrem)
  rw [hG] at hs
  change (C : ℝ) ≤ (b - a) / G + ((R : ℝ) * (1 + Real.log R)) ^ 2 at hs
  have hlen : (b - a) / G = (N : ℝ) / (2 * c * G) := by
    have hlen' : b - a = (N : ℝ) / (2 * c) := by
      dsimp [a, b]
      field_simp
      ring
    rw [hlen', div_div]
  rwa [hlen] at hs
