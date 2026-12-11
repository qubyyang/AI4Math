import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Tactic.LinearCombination

namespace HalfIntegerMonic

open Polynomial

private abbrev Order (m : ℕ) := QuadraticAlgebra ℤ (-(m : ℤ)) 1

private theorem orderDomain {m : ℕ} (hm : 1 ≤ m) : IsDomain (Order m) := by
  have norm_zero_imp (z : Order m) (hz : z.norm = 0) : z = 0 := by
    have hm' : (0 : ℤ) ≤ (m : ℤ) - 1 := by omega
    have him : 0 ≤ ((m : ℤ) - 1) * z.im ^ 2 := mul_nonneg hm' (sq_nonneg _)
    rw [QuadraticAlgebra.norm_def] at hz
    have hre0 : z.re ^ 2 = 0 := by
      nlinarith only [hz, him, sq_nonneg (z.re + z.im), sq_nonneg z.re, sq_nonneg z.im]
    have him0 : z.im ^ 2 = 0 := by
      nlinarith only [hz, him, sq_nonneg (z.re + z.im), sq_nonneg z.re, sq_nonneg z.im]
    ext
    · exact mul_self_eq_zero.mp (by simpa [pow_two] using hre0)
    · exact mul_self_eq_zero.mp (by simpa [pow_two] using him0)
  have : NoZeroDivisors (Order m) := ⟨fun {x y} h => by
    have hn : x.norm * y.norm = 0 := by rw [← map_mul, h, QuadraticAlgebra.norm_zero]
    exact (mul_eq_zero.mp hn).imp (norm_zero_imp x) (norm_zero_imp y)⟩
  exact NoZeroDivisors.to_isDomain _

-- A prime factor of 1 + B! (m B! - 1) exceeds B and gives a root.
private theorem splitPrime {m B : ℕ} (hm : 1 ≤ m) (hB : 2 ≤ B) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - r + m := by
  let k := B.factorial
  have hk : 2 ≤ k := hB.trans B.self_le_factorial
  have hmk : 2 ≤ m * k := le_trans hk (by simpa using Nat.mul_le_mul_right k hm)
  let v := k * (m * k - 1) + 1
  have hv : v ≠ 1 := by
    have hpos : 0 < k * (m * k - 1) := Nat.mul_pos (by omega) (by omega)
    dsimp [v]
    omega
  obtain ⟨p, hp, hpv⟩ := Nat.exists_prime_and_dvd hv
  have hpB : B < p := by
    by_contra! h
    have hpk : p ∣ k := Nat.dvd_factorial hp.pos h
    have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpk (m * k - 1))).mp hpv
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have hv' : (v : ℤ) = (k : ℤ) * ((m : ℤ) * k - 1) + 1 := by
    dsimp only [v]
    push_cast [Nat.cast_sub (show 1 ≤ m * k by omega)]
    rfl
  refine ⟨p, hpB, hp, (m : ℤ) * k, ?_⟩
  have heq : ((m : ℤ) * k) ^ 2 - (m : ℤ) * k + m = m * (v : ℤ) := by
    rw [hv']
    ring
  rw [heq]
  exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpv) _

private def evalRoot {m N : ℕ} (r : ℤ) (hr : (N : ℤ) ∣ r ^ 2 - r + m) :
    Order m →+* ZMod N :=
  (QuadraticAlgebra.lift ⟨(r : ZMod N), by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 hr
    push_cast at hz
    simp only [Algebra.smul_def, map_neg, map_natCast, map_one, mul_one, one_mul]
    linear_combination hz⟩).toRingHom

-- Lift the simple root modulo p². The resulting map annihilates the
-- square of the prime ideal, while the image of p is still nonzero.
private theorem primeIdeal {m B : ℕ} (hm : 1 ≤ m) (hB : 4 * m ≤ B) :
    ∃ (p : ℕ) (P : Ideal (Order m)), B < p ∧ p.Prime ∧ P.IsPrime ∧
      (p : Order m) ∈ P ∧ (p : Order m) ∉ P ^ 2 := by
  obtain ⟨p, hpB, hp, r, hr⟩ := splitPrime hm (show 2 ≤ B by omega)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hr
  have hz : (r : ZMod p) ^ 2 - r + m = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (show (p : ℤ) ∣ _ from ⟨k, hk⟩)
  let d : ZMod p := 2 * (r : ZMod p) - 1
  have hd : d ≠ 0 := by
    intro h
    have hdisc : (4 * m - 1 : ZMod p) = 0 := by
      dsimp only [d] at h
      linear_combination 4 * hz - (2 * (r : ZMod p) - 1) * h
    have hnat : ((4 * m - 1 : ℕ) : ZMod p) = 0 := by
      push_cast [Nat.cast_sub (show 1 ≤ 4 * m by omega)]
      exact hdisc
    have hle := Nat.le_of_dvd (show 0 < 4 * m - 1 by omega)
      ((ZMod.natCast_eq_zero_iff _ p).1 hnat)
    omega
  let w : ℤ := ((k : ZMod p) / d).val
  have hw : (p : ℤ) ∣ (2 * r - 1) * w - k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    have hwcast : (w : ZMod p) = (k : ZMod p) / d := by simp [w]
    rw [hwcast]
    change d * ((k : ZMod p) / d) - k = 0
    rw [mul_comm d, div_mul_cancel₀ _ hd, sub_self]
  obtain ⟨l, hl⟩ := hw
  let s : ℤ := r - (p : ℤ) * w
  have hs : ((p ^ 2 : ℕ) : ℤ) ∣ s ^ 2 - s + m := by
    refine ⟨w ^ 2 - l, ?_⟩
    dsimp only [s]
    push_cast
    linear_combination hk - (p : ℤ) * hl
  let red : ZMod (p ^ 2) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  let φ : Order m →+* ZMod (p ^ 2) := evalRoot s hs
  let P := RingHom.ker (red.comp φ)
  have hpP : (p : Order m) ∈ P := by
    rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  refine ⟨p, P, hpB, hp, RingHom.ker_isPrime _, hpP, ?_⟩
  have hdiv (x : Order m) (hx : x ∈ P) : (p : ZMod (p ^ 2)) ∣ φ x := by
    have hzred : red (φ x) = 0 := hx
    have hv : p ∣ (φ x).val := by
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      rw [← map_natCast red, ZMod.natCast_zmod_val]
      exact hzred
    obtain ⟨a, ha⟩ := hv
    refine ⟨(a : ZMod (p ^ 2)), ?_⟩
    calc
      φ x = ((φ x).val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val _).symm
      _ = _ := by rw [ha, Nat.cast_mul]
  have hvanish (x : Order m) (hx : x ∈ P ^ 2) : φ x = 0 := by
    rw [sq] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨u, hu⟩ := hdiv a ha
      obtain ⟨v, hv⟩ := hdiv b hb
      have hpzero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
        exact_mod_cast ZMod.natCast_self (p ^ 2)
      rw [map_mul, hu, hv]
      linear_combination (u * v) * hpzero
    · intro a b ha hb
      rw [map_add, ha, hb, add_zero]
  intro hx
  have hpzero := hvanish _ hx
  rw [map_natCast] at hpzero
  have hle := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hpzero)
  nlinarith only [hp.two_le, hle]

private theorem coeff_taylor_pred {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.Monic) (hn : 1 ≤ f.natDegree) (a : R) :
    (f.taylor a).coeff (f.natDegree - 1) =
      f.coeff (f.natDegree - 1) + (f.natDegree : R) * a := by
  let n := f.natDegree
  have hsum : 1 + (n - 1) = n := by dsimp [n] at *; omega
  have hdeg : (hasseDeriv (n - 1) f).natDegree < 2 := by
    have h := natDegree_hasseDeriv_le f (n - 1)
    change _ ≤ n - (n - 1) at h
    omega
  change (f.taylor a).coeff (n - 1) = f.coeff (n - 1) + (n : R) * a
  rw [taylor_coeff, eval_eq_sum_range' hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
    pow_one, hsum]
  rw [← Nat.choose_symm (show n - 1 ≤ n by omega), show n - (n - 1) = 1 by omega,
    Nat.choose_one_right]
  change _ + _ * (f.coeff f.natDegree) * a = _
  rw [hf.coeff_natDegree, mul_one, mul_one]

private theorem monicEisenstein {R : Type*} [CommRing R] [IsDomain R] {P : Ideal R}
    {f : R[X]} (hf : f.Monic) (hP : P.IsPrime) (hdeg : 0 < f.natDegree)
    (hmem : ∀ i < f.natDegree, f.coeff i ∈ P) (hconstant : f.coeff 0 ∉ P ^ 2) :
    Irreducible f :=
  irreducible_of_eisenstein_criterion hP
    (hf.leadingCoeff.symm ▸ (Ideal.ne_top_iff_one P).mp hP.ne_top)
    (fun i hi => hmem i (coe_lt_degree.mp hi)) (natDegree_pos_iff_degree_pos.mp hdeg)
    hconstant hf.isPrimitive

private theorem splitPolynomial {m : ℕ} (hm : 1 ≤ m) (f : (Order m)[X])
    (hf : f.Monic) (hn : 2 ≤ f.natDegree) :
    ∃ g h : (Order m)[X], g.Monic ∧ h.Monic ∧ Irreducible g ∧ Irreducible h ∧
      f = g + h := by
  classical
  let : IsDomain (Order m) := orderDomain hm
  let n := f.natDegree
  let k := n - 1
  change 2 ≤ n at hn
  obtain ⟨p, P, hpB, hp, hP, hpP, hpP₂⟩ :=
    primeIdeal hm (Nat.le_add_left (4 * m) n)
  obtain ⟨q, Q, hqB, hq, hQ, hqQ, hqQ₂⟩ :=
    primeIdeal hm (show 4 * m ≤ p by omega)
  have hpn : Nat.Coprime p n := hp.coprime_iff_not_dvd.2 fun h =>
    (show ¬ p ≤ n by omega) (Nat.le_of_dvd (by omega) h)
  obtain ⟨u, v, huv⟩ := hpn.isCoprime.map (Int.castRingHom (Order m))
  simp only [map_natCast] at huv
  let a : Order m := v * (1 - f.coeff k)
  let F := f.taylor a
  have hF : F.Monic := hf.comp_X_add_C a
  have hFn : F.natDegree = n := natDegree_taylor f a
  have hFk : F.coeff k - 1 ∈ P := by
    have heq : F.coeff k - 1 = (-(1 - f.coeff k) * u) * (p : Order m) := by
      change (f.taylor a).coeff (f.natDegree - 1) - 1 = _
      rw [coeff_taylor_pred hf (by omega)]
      change f.coeff k + (n : Order m) * a - 1 = _
      dsimp only [a]
      linear_combination (1 - f.coeff k) * huv
    rw [heq]
    exact P.mul_mem_left _ hpP
  -- Bezout coefficients for p² and q² give the two CRT weights.
  have hpq : Nat.Coprime p q := hp.coprime_iff_not_dvd.2 fun h => by
    rcases hq.eq_one_or_self_of_dvd p h with h | h
    · exact hp.ne_one h
    · omega
  have hcop : IsCoprime ((p : Order m) ^ 2) ((q : Order m) ^ 2) :=
    (hpq.isCoprime.map (Int.castRingHom (Order m)) : _).pow
  obtain ⟨s, t, hst⟩ := hcop
  let e := s * (p : Order m) ^ 2
  let d := t * (q : Order m) ^ 2
  have he : e ∈ P ^ 2 := (P ^ 2).mul_mem_left _ (Ideal.pow_mem_pow hpP 2)
  have hd : d ∈ Q ^ 2 := (Q ^ 2).mul_mem_left _ (Ideal.pow_mem_pow hqQ 2)
  let x (i : ℕ) : Order m := if i = 0 then p else 0
  let y (i : ℕ) : Order m := if i = 0 then q else 0
  let b (i : ℕ) := d * (F.coeff i - x i) + e * y i
  have hbP (i : ℕ) : F.coeff i - b i - x i ∈ P ^ 2 := by
    have h : F.coeff i - b i - x i = (F.coeff i - x i - y i) * e := by
      change F.coeff i - (d * (F.coeff i - x i) + e * y i) - x i = _
      change e + d = 1 at hst
      linear_combination -(F.coeff i - x i) * hst
    rw [h]
    exact (P ^ 2).mul_mem_left _ he
  have hbQ (i : ℕ) : b i - y i ∈ Q ^ 2 := by
    have h : b i - y i = (F.coeff i - x i - y i) * d := by
      change d * (F.coeff i - x i) + e * y i - y i = _
      change e + d = 1 at hst
      linear_combination y i * hst
    rw [h]
    exact (Q ^ 2).mul_mem_left _ hd
  let H : (Order m)[X] := X ^ k + ∑ i ∈ Finset.range k, monomial i (b i)
  let G := F - H
  have hHcoeff (i : ℕ) : H.coeff i = if i = k then 1 else if i < k then b i else 0 := by
    classical
    simp only [H, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_monomial_apply]
    simp only [Finset.sum_ite_eq', Finset.mem_range]
    rcases lt_trichotomy i k with h | h | h
    · simp [h, ne_of_lt h]
    · simp [h]
    · simp [not_lt_of_gt h, ne_of_gt h]
  have hHle : H.natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    simp [hHcoeff, ne_of_gt hi, not_lt_of_gt hi]
  have hHk : H.coeff k = 1 := by simp [hHcoeff]
  have hH := monic_of_natDegree_le_of_coeff_eq_one k hHle hHk
  have hHdeg : H.natDegree = k := natDegree_eq_of_le_of_coeff_ne_zero hHle (by simp [hHk])
  have hlt : H.natDegree < F.natDegree := by rw [hHdeg, hFn]; dsimp [k]; omega
  have hGdeg : G.natDegree = n := (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hFn
  have hG : G.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one n hGdeg.le
    change (F - H).coeff n = 1
    have hHn : H.natDegree < n := hlt.trans_le hFn.le
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt hHn, sub_zero, ← hFn]
    exact hF.coeff_natDegree
  have hkpos : 0 < k := by dsimp [k]; omega
  have hH0 : H.coeff 0 = b 0 := by simp [hHcoeff, hkpos, Nat.ne_of_lt hkpos]
  have hG0 : G.coeff 0 = F.coeff 0 - b 0 := by simp [G, hH0]
  have hxmem (i : ℕ) : x i ∈ P := by by_cases h : i = 0 <;> simp [x, h, hpP]
  have hymem (i : ℕ) : y i ∈ Q := by by_cases h : i = 0 <;> simp [y, h, hqQ]
  have hGirr : Irreducible G := by
    refine monicEisenstein hG hP (hGdeg ▸ by omega) ?_ ?_
    · intro i hi
      rw [hGdeg] at hi
      change F.coeff i - H.coeff i ∈ P
      have hik : i ≤ k := by dsimp [k]; omega
      rcases hik.eq_or_lt with h | h
      · simpa [h, hHk] using hFk
      · rw [hHcoeff, ite_eq_right h.ne, ite_eq_left h]
        exact (P.sub_mem_iff_left (hxmem i)).mp (Ideal.pow_le_self two_ne_zero (hbP i))
    · intro h
      apply hpP₂
      have hdif := (P ^ 2).sub_mem h (hbP 0)
      rw [hG0, sub_sub_cancel] at hdif
      simpa [x] using hdif
  have hHirr : Irreducible H := by
    refine monicEisenstein hH hQ (hHdeg ▸ hkpos) ?_ ?_
    · intro i hi
      rw [hHdeg] at hi
      rw [hHcoeff, ite_eq_right hi.ne, ite_eq_left hi]
      exact (Q.sub_mem_iff_left (hymem i)).mp (Ideal.pow_le_self two_ne_zero (hbQ i))
    · intro h
      apply hqQ₂
      have hdif := (Q ^ 2).sub_mem h (hbQ 0)
      rw [hH0, sub_sub_cancel] at hdif
      simpa [y] using hdif
  have hsum : F = G + H := (sub_add_cancel F H).symm
  refine ⟨G.taylor (-a), H.taylor (-a), hG.comp_X_add_C _, hH.comp_X_add_C _,
    hGirr.map (taylorEquiv (-a)).toMulEquiv, hHirr.map (taylorEquiv (-a)).toMulEquiv, ?_⟩
  rw [← map_add, ← hsum, show F = f.taylor a from rfl, taylor_taylor,
    neg_add_cancel, taylor_zero]

end HalfIntegerMonic

theorem Conjectures.Goldbach.AntOkpolyLemosAraujoHalfIntegerMonic : (by
  classical
  exact ∀ (m : ℕ), 1 ≤ m → Squarefree (4 * m - 1) →
    ∀ f : Polynomial (QuadraticAlgebra ℤ (-(m : ℤ)) 1),
      f.Monic → 2 ≤ f.natDegree →
      ∃ g h : Polynomial (QuadraticAlgebra ℤ (-(m : ℤ)) 1),
        g.Monic ∧ h.Monic ∧ Irreducible g ∧ Irreducible h ∧
        f = g + h) := by
  intro m hm _ f hf hn
  exact HalfIntegerMonic.splitPolynomial hm f hf hn
