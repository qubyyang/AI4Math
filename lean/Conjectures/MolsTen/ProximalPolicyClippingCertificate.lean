import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.MolsTen.ProximalPolicyClippingCertificate : (∀ (r A ε : ℝ), 0 ≤ ε → min (r * A) (min (max r (1 - ε)) (1 + ε) * A) ≤ r * A ∧ r * A ≤ max (r * A) (min (max r (1 - ε)) (1 + ε) * A) ∧ (1 - ε ≤ r → r ≤ 1 + ε → min (max r (1 - ε)) (1 + ε) = r) ∧ (1 - ε ≤ r → r ≤ 1 + ε → min (r * A) (min (max r (1 - ε)) (1 + ε) * A) = r * A) ∧ 1 - ε ≤ min (max r (1 - ε)) (1 + ε) ∧ min (max r (1 - ε)) (1 + ε) ≤ 1 + ε) := by
  intro r A ε hε
  have hbounds : 1 - ε ≤ 1 + ε := by linarith
  have hclip (hl : 1 - ε ≤ r) (hu : r ≤ 1 + ε) :
      min (max r (1 - ε)) (1 + ε) = r := by
    rw [max_eq_left hl, min_eq_left hu]
  refine ⟨min_le_left _ _, le_max_left _ _, hclip, ?_,
    le_min (le_max_right _ _) hbounds, min_le_right _ _⟩
  intro hl hu
  rw [hclip hl hu, min_self]
