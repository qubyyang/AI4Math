import Mathlib

theorem Conjectures.MolsTen.MerkleTreeProofCountingBound : (∀ (h leaves nodes : ℕ), leaves = 2 ^ h → nodes = 2 ^ (h + 1) - 1 → 1 ≤ leaves ∧ nodes + 1 = 2 * leaves ∧ h + 1 ≤ nodes + 1 ∧ leaves ≤ nodes + 1) := by
  intro h leaves nodes hleaves hnodes
  subst leaves
  subst nodes
  have hpowpos : (0 : ℕ) < 2 ^ (h + 1) := pow_pos (by norm_num) _
  have hbound : ∀ n : ℕ, n + 1 ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (0 : ℕ) < 2 ^ h := pow_pos (by norm_num) h
    omega
  · rw [Nat.sub_add_cancel (by omega), pow_succ]
    ring
  · rw [Nat.sub_add_cancel (by omega)]
    exact hbound h
  · rw [Nat.sub_add_cancel (by omega), pow_succ]
    have : (0 : ℕ) < 2 ^ h := pow_pos (by norm_num) h
    omega
