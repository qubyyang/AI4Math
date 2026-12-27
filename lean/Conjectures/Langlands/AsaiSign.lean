import Mathlib

/-- The sign step in the unitary-descent manuscript: on a nonzero eigenline,
the relation `S (S x) = x` forces the eigenvalue to be exactly one of `1` and `-1`.
https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f7e39277b2/papers/function-field-ramanujan-and-reciprocity/08-unitary-descent/paper.md
-/
theorem Conjectures.Langlands.AsaiSign : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (S : Module.End ℂ V) (x : V), x ≠ 0 → (∃ c : ℂ, S x=c • x) → S (S x)=x → (S x=x ∨ S x= -x) ∧ ¬(S x=x ∧ S x= -x)) := by
  intro V _ _ S x hx heigen hinvolution
  obtain ⟨c, hc⟩ := heigen
  have hcancel := smul_left_injective ℂ hx
  have hcc : c * c = 1 := hcancel (show (c * c) • x = (1 : ℂ) • x from calc
    (c * c) • x = c • (c • x) := mul_smul c c x
    _ = c • S x := congrArg (fun y : V => c • y) hc.symm
    _ = S (c • x) := (S.map_smul c x).symm
    _ = S (S x) := congrArg (fun y : V => S y) hc.symm
    _ = x := hinvolution
    _ = (1 : ℂ) • x := (one_smul ℂ x).symm)
  have hfactor : (c + 1) * (c - 1) = 0 := by
    rw [← mul_self_sub_one, hcc, sub_self]
  constructor
  · rcases mul_eq_zero.mp hfactor with hneg | hpos
    · have h : c = -1 := eq_neg_of_add_eq_zero_left hneg
      exact Or.inr (by simpa only [h, neg_one_smul] using hc)
    · have h : c = 1 := sub_eq_zero.mp hpos
      exact Or.inl (by simpa only [h, one_smul] using hc)
  · rintro ⟨hpos, hneg⟩
    have h : (1 : ℂ) = -1 := hcancel (show (1 : ℂ) • x = (-1 : ℂ) • x from calc
      (1 : ℂ) • x = x := one_smul ℂ x
      _ = -x := hpos.symm.trans hneg
      _ = (-1 : ℂ) • x := (neg_one_smul ℂ x).symm)
    norm_num at h
