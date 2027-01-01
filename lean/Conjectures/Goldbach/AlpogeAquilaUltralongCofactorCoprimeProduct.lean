import Mathlib

theorem Conjectures.Goldbach.AlpogeAquilaUltralongCofactorCoprimeProduct : (∀ d b h : ℕ,
  Nat.Coprime d h → Nat.Coprime b h → 1 ≤ d → 1 ≤ b →
  Nat.Coprime (d * b) h ∧ 1 ≤ d * b ∧ d ≤ d * b) := by
  intro d b h hd hb hd₁ hb₁
  have hle : d ≤ d * b := by
    simpa only [mul_one] using (Nat.mul_le_mul_left d hb₁)
  refine ⟨?_, hd₁.trans hle, hle⟩
  first
  | exact hd.mul_left hb
  | exact Nat.Coprime.mul_left hd hb
  | exact (hd.symm.mul_right hb.symm).symm
  | exact (Nat.Coprime.mul_right hd.symm hb.symm).symm
  | exact Nat.coprime_mul_iff_left.mpr ⟨hd, hb⟩
  | exact (Nat.coprime_mul_iff_right.mpr ⟨hd.symm, hb.symm⟩).symm
  | solve_by_elim [Nat.Coprime.symm, Nat.Coprime.mul_left, Nat.Coprime.mul_right]
