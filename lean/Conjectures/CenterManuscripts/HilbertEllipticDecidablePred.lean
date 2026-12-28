import Mathlib

theorem Conjectures.CenterManuscripts.HilbertEllipticDecidablePred : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); Nonempty (DecidablePred (fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (W a).IsElliptic))) := by
  exact ⟨Classical.decPred _⟩
