import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

theorem Conjectures.Goldbach.SurplusAffinePhase : (by
  classical
  exact
    ∀ (N k d e : ℕ) (j : ℤ), 0 < k → k ∣ N → 0 < d → 0 < e → (k*d).Coprime e →
      let r : ℕ := ((d : ZMod e)⁻¹).val
      let H : ℤ := N - (e:ℤ)*N*Int.gcdA (e:ℤ) ((k*d:ℕ):ℤ)
      ∃ m : ℤ, j*H - j*((N/k:ℕ):ℤ)*r*k*d = m*k*d*e) := by
  intro N k d e j _ hkN _ he hc r H
  letI : NeZero e := ⟨Nat.ne_of_gt he⟩
  let a := Int.gcdA (e : ℤ) ((k*d : ℕ) : ℤ)
  let b := Int.gcdB (e : ℤ) ((k*d : ℕ) : ℤ)
  let q : ℤ := ((N/k : ℕ) : ℤ)
  have hN : q * (k : ℤ) = (N : ℤ) := by
    simpa only [q, Nat.cast_mul] using
      congrArg (fun n : ℕ => (n : ℤ)) (Nat.div_mul_cancel hkN)
  have hg : Int.gcd (e : ℤ) ((k*d : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hc.symm.gcd_eq_one
  have hbez : (e : ℤ) * a + (k : ℤ) * d * b = 1 := by
    have h := (Int.gcd_eq_gcd_ab (e : ℤ) ((k*d : ℕ) : ℤ)).symm
    rw [hg] at h
    simpa only [a, b, Nat.cast_mul, Nat.cast_one] using h
  have hbmod : (k : ZMod e) * d * (b : ZMod e) = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      ZMod.natCast_self, zero_mul, zero_add] using
      congrArg (fun x : ℤ => (x : ZMod e)) hbez
  have hd : d.Coprime e := hc.coprime_dvd_left ⟨k, Nat.mul_comm k d⟩
  have hr : (d : ZMod e) * (r : ZMod e) = 1 := by
    change (d : ZMod e) * (↑(((d : ZMod e)⁻¹).val) : ZMod e) = 1
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one d hd
  have hquot : (k : ZMod e) * (b : ZMod e) = (r : ZMod e) := calc
    _ = ((k : ZMod e) * b) * 1 := (mul_one _).symm
    _ = ((k : ZMod e) * b) * ((d : ZMod e) * r) := by rw [hr]
    _ = ((k : ZMod e) * d * b) * r := by ac_rfl
    _ = _ := by rw [hbmod, one_mul]
  have hdiv : (e : ℤ) ∣ (k : ℤ) * b - (r : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).mp
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_eq_zero] using hquot
  obtain ⟨t, ht⟩ := hdiv
  have hH : H = (N : ℤ) * ((k : ℤ) * d * b) := by
    change (N : ℤ) - (e : ℤ) * N * a = _
    linear_combination -(N : ℤ) * hbez
  refine ⟨j * q * t, ?_⟩
  change j * H - j * q * (r : ℤ) * k * d = (j * q * t) * k * d * e
  rw [hH, ← hN]
  linear_combination (j * q * (k : ℤ) * d) * ht
