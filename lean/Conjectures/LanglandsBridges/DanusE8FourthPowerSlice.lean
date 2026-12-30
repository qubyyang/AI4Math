import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.SimpleRing.Basic

theorem Conjectures.LanglandsBridges.DanusE8FourthPowerSlice : (by
  classical
  exact
    ∀ (K L : Type) [Field K] [Field L] [CharP L 2] [Algebra K L]
      (x y z w : L) (a b c d : K),
      let i := algebraMap K L
      x ^ 8 = i a → y ^ 4 = i b → z ^ 2 = i c → w ^ 2 = i d →
      ((x ^ 2 ∈ i.range ∧ y ^ 2 ∈ i.range ∧ w + x ^ 2 * z ∈ i.range) ↔
        ∃ u v t : K, a = u ^ 4 ∧ b = v ^ 2 ∧ d + u ^ 2 * c = t ^ 2) ∧
      ((x ^ 4 ∈ i.range ∧ y ^ 2 ∈ i.range ∧ z ∈ i.range ∧ w ∈ i.range) ↔
        ∃ u v s t : K, a = u ^ 2 ∧ b = v ^ 2 ∧ c = s ^ 2 ∧ d = t ^ 2)) := by
  intro K L _ _ _ _ x y z w a b c d i hx hy hz hw
  have squareInjective : Function.Injective (fun r : L => r ^ (2 : ℕ)) :=
    frobenius_inj L 2
  have fourthInjective : Function.Injective (fun r : L => r ^ (4 : ℕ)) :=
    iterateFrobenius_inj L 2 2
  have powerDescent (n : ℕ) (hn : Function.Injective (fun r : L => r ^ n))
      {r : L} {k : K} (u : K) (hr : r ^ n = i k) : i u = r ↔ k = u ^ n := by
    constructor
    · intro hu
      apply i.injective
      rw [map_pow, hu, hr]
    · intro hk
      apply hn
      change (i u) ^ n = r ^ n
      rw [hr, hk, map_pow]
  have hxFourth : (x ^ 2) ^ 4 = i a := (pow_mul x 2 4).symm.trans hx
  have hxSquare : (x ^ 4) ^ 2 = i a := (pow_mul x 4 2).symm.trans hx
  have hySquare : (y ^ 2) ^ 2 = i b := (pow_mul y 2 2).symm.trans hy
  have mixedSquare (u : K) (hu : i u = x ^ 2) :
      (w + x ^ 2 * z) ^ 2 = i (d + u ^ 2 * c) := by
    rw [add_pow_expChar _ _ 2, mul_pow, hw, hz, ← hu, map_add, map_mul, map_pow]
  constructor
  · constructor
    · rintro ⟨hu, hv, ht⟩
      obtain ⟨u, hu⟩ := RingHom.mem_range.mp hu
      obtain ⟨v, hv⟩ := RingHom.mem_range.mp hv
      obtain ⟨t, ht⟩ := RingHom.mem_range.mp ht
      exact ⟨u, v, t, (powerDescent 4 fourthInjective u hxFourth).mp hu,
        (powerDescent 2 squareInjective v hySquare).mp hv,
        (powerDescent 2 squareInjective t (mixedSquare u hu)).mp ht⟩
    · rintro ⟨u, v, t, hu, hv, ht⟩
      have hxu := (powerDescent 4 fourthInjective u hxFourth).mpr hu
      exact ⟨RingHom.mem_range.mpr ⟨u, hxu⟩,
        RingHom.mem_range.mpr ⟨v, (powerDescent 2 squareInjective v hySquare).mpr hv⟩,
        RingHom.mem_range.mpr ⟨t, (powerDescent 2 squareInjective t (mixedSquare u hxu)).mpr ht⟩⟩
  · constructor
    · rintro ⟨hu, hv, hs, ht⟩
      obtain ⟨u, hu⟩ := RingHom.mem_range.mp hu
      obtain ⟨v, hv⟩ := RingHom.mem_range.mp hv
      obtain ⟨s, hs⟩ := RingHom.mem_range.mp hs
      obtain ⟨t, ht⟩ := RingHom.mem_range.mp ht
      exact ⟨u, v, s, t, (powerDescent 2 squareInjective u hxSquare).mp hu,
        (powerDescent 2 squareInjective v hySquare).mp hv,
        (powerDescent 2 squareInjective s hz).mp hs,
        (powerDescent 2 squareInjective t hw).mp ht⟩
    · rintro ⟨u, v, s, t, hu, hv, hs, ht⟩
      exact ⟨RingHom.mem_range.mpr ⟨u, (powerDescent 2 squareInjective u hxSquare).mpr hu⟩,
        RingHom.mem_range.mpr ⟨v, (powerDescent 2 squareInjective v hySquare).mpr hv⟩,
        RingHom.mem_range.mpr ⟨s, (powerDescent 2 squareInjective s hz).mpr hs⟩,
        RingHom.mem_range.mpr ⟨t, (powerDescent 2 squareInjective t hw).mpr ht⟩⟩
