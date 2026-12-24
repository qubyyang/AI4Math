import Conjectures.Bsd.ClosureExportRadcomC04Exact3

theorem Conjectures.Bsd.ClosureP15RfBound : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here] {F : W.C.Map V.C} {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z) {Y : W.C.RF} {K : ℝ} (h : Y.Bound K), (F.table Y).Bound K) := by
  intro W V _ _ F z H Y K h B w
  change V.d (F.ob (Y.S B w)) ≤ (F.table Y).ρ * B.vol * (w + K * B.allowance)
  have hr : (F.table Y).ρ = Y.ρ * z := H.r (Y.obj (.tape 1))
  rw [H.d (Y.S B w), hr, mul_right_comm Y.ρ z B.vol, mul_right_comm (Y.ρ * B.vol) z]
  exact mul_le_mul_of_nonneg_right (h B w) H.nonneg
