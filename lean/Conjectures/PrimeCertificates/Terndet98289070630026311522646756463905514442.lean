import Mathlib.Tactic.NormNum

theorem Conjectures.PrimeCertificates.Terndet98289070630026311522646756463905514442 : (∃ a b c d e f : ℤ, 10 ^ 11 < a ∧ 10 ^ 11 < b ∧ 10 ^ 11 < c ∧ 10 ^ 11 < d ∧ 10 ^ 11 < e ∧ 10 ^ 11 < f ∧ a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2 = 9828907063002631152264675646390551444225436024505164) := by
  let n : ℤ := 9828907063002631152264675646390551444225436024505164
  refine ⟨n + 1, n + 1, 9 * n + 2, n, 3 * n + 1, 3 * n + 1, ?_⟩
  norm_num [n]
