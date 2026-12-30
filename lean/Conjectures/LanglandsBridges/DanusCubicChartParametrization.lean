import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusCubicChartParametrization : (∀ (k : Type) [Field k] [IsAlgClosed k] (X t d U : k),
    (X*d = t^2 ∧ t*U = d^2 ∧ X*U = t*d ↔
     ∃ p q : k, X = p^3 ∧ t = p^2*q ∧ d = p*q^2 ∧ U = q^3)) := by
  intro k _ _ X t d U
  constructor
  · rintro ⟨hXt, htU, hXU⟩
    by_cases hX : X = 0
    · have ht : t = 0 := by
        apply sq_eq_zero_iff.mp
        simpa only [hX, zero_mul] using hXt.symm
      have hd : d = 0 := by
        apply sq_eq_zero_iff.mp
        simpa only [ht, zero_mul] using htU.symm
      obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq U (n := 3) (by decide)
      exact ⟨0, q, by simpa using hX, by simpa using ht, by simpa using hd, hq.symm⟩
    · obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq X (n := 3) (by decide)
      have hp0 : p ≠ 0 := by
        intro hpzero
        apply hX
        simpa [hpzero] using hp.symm
      let q : k := t / p ^ 2
      have ht : t = p ^ 2 * q := (mul_div_cancel₀ t (pow_ne_zero 2 hp0)).symm
      have hd : d = p * q ^ 2 := by
        apply mul_left_cancel₀ hX
        calc
          X * d = t ^ 2 := hXt
          _ = (p ^ 2 * q) ^ 2 := congrArg (fun z : k => z ^ 2) ht
          _ = p ^ 3 * (p * q ^ 2) := by ring
          _ = X * (p * q ^ 2) := by rw [hp]
      have hU : U = q ^ 3 := by
        apply mul_left_cancel₀ hX
        calc
          X * U = t * d := hXU
          _ = (p ^ 2 * q) * (p * q ^ 2) := by rw [ht, hd]
          _ = p ^ 3 * q ^ 3 := by ring
          _ = X * q ^ 3 := by rw [hp]
      exact ⟨p, q, hp.symm, ht, hd, hU⟩
  · rintro ⟨p, q, rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> ring
