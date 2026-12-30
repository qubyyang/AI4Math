import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusCubicJetDerivative : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharP K 3] (z : K) (D : K →+ K),
      (∀ a b, D (a*b) = a * D b + b * D a) → D z = 1 →
      (∀ x, ∃ a b c : K, x = a^3 + b^3*z + c^3*z^2) →
      (∀ x, (D x = 0 ↔ ∃ a, x = a^3)) ∧
        ∀ x u : K, u ≠ 0 → D (u^12 * x) = 0 → ∃ a, x = a^3) := by
  intro K _ _ z D hprod hz hexpand
  have hthree : (3 : K) = 0 := CharP.ofNat_eq_zero K 3
  have htwo : (1 : K) + 1 ≠ 0 := by
    intro h
    apply (one_ne_zero : (1 : K) ≠ 0)
    calc
      (1 : K) = 3 - (1 + 1) := by ring
      _ = 0 := by rw [hthree, h, sub_zero]
  have hcube (a : K) : D (a ^ 3) = 0 := by
    calc
      D (a ^ 3) = D ((a * a) * a) := by rw [pow_succ a 2, pow_two]
      _ = (a * a) * D a + a * (a * D a + a * D a) := by
        rw [hprod (a * a) a, hprod a a]
      _ = 3 * ((a * a) * D a) := by ring
      _ = 0 := by rw [hthree, zero_mul]
  have hzsq : D (z ^ 2) = z + z := by
    simp only [pow_two, hprod, hz, mul_one]
  have hkernel : ∀ x : K, D x = 0 ↔ ∃ a : K, x = a ^ 3 := by
    intro x
    constructor
    · intro hx
      obtain ⟨a, b, c, hex⟩ := hexpand x
      have hfirst : D x = b ^ 3 + c ^ 3 * (z + z) := by
        rw [hex]
        simp only [map_add, hprod, hcube, hz, hzsq, mul_one, mul_zero, zero_add, add_zero]
      have hsum : b ^ 3 + c ^ 3 * (z + z) = 0 := hfirst.symm.trans hx
      have hsecond : c ^ 3 * ((1 : K) + 1) = 0 := by
        simpa only [map_add, hprod, hcube, hz, mul_zero, zero_add, add_zero, map_zero]
          using congrArg (fun t : K => D t) hsum
      have hc : c ^ 3 = 0 := (mul_eq_zero.mp hsecond).resolve_right htwo
      have hb : b ^ 3 = 0 := by
        simpa only [hc, zero_mul, add_zero] using hsum
      exact ⟨a, by simpa only [hb, hc, zero_mul, add_zero] using hex⟩
    · rintro ⟨a, rfl⟩
      exact hcube a
  refine ⟨hkernel, ?_⟩
  intro x u hu hux
  have hframe : D (u ^ 12) = 0 := by
    rw [show u ^ 12 = (u ^ 4) ^ 3 from pow_mul u 4 3]
    exact hcube (u ^ 4)
  have hmul : u ^ 12 * D x = 0 := by
    simpa only [hprod, hframe, mul_zero, add_zero] using hux
  exact (hkernel x).mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 12 hu))
