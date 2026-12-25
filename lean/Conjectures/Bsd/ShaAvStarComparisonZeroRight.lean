import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

theorem Conjectures.Bsd.ShaAvStarComparisonZeroRight : (∀ {S X Y : Type} [Finite X] [Finite Y] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (M : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t M 0 → t = 0) := by
  intro S X Y _ _ L t M h
  funext x
  change t x = 0
  by_contra hx
  have hp : 0 < |t x| := abs_pos.mpr hx
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt
    (max 1 (max (2 * |t x|) (|t x|)⁻¹)) (show (1 : ℚ) < 2 by norm_num)
  obtain ⟨h₁, h₂, h₃⟩ := (max_lt_iff.mp hc).imp_right max_lt_iff.mp
  have hcpos : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro e
    simp [e] at h₁
  obtain ⟨k, hk⟩ := h c hcpos
  obtain ⟨n, ha, hn⟩ := (hk.and (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨f, _, herr⟩ := ha
  obtain ⟨z, hz⟩ := herr (fun _ => x)
  have hzero : tpow (0 : Y → ℚ) n = 0 := by
    funext y
    simp [tpow_apply, hn.ne']
  rw [hzero] at hz
  have he : |t x ^ n - (2 : ℚ) ^ (c * n) * z| ≤ ((2 : ℚ) ^ (c * n))⁻¹ := by
    simpa [applyK, tpow_apply] using hz
  have hsmall : ((2 : ℚ) ^ (c * n))⁻¹ < |t x ^ n| := by
    rw [pow_mul, ← inv_pow, abs_pow]
    exact pow_lt_pow_left₀ ((inv_lt_comm₀ (by positivity) hp).mpr h₃)
      (by positivity) hn.ne'
  have hlarge : 2 * |t x ^ n| < (2 : ℚ) ^ (c * n) := by
    rw [abs_pow, pow_mul]
    calc
      _ ≤ (2 : ℚ) ^ n * |t x| ^ n :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hn.ne') (by positivity)
      _ = (2 * |t x|) ^ n := (mul_pow _ _ _).symm
      _ < _ := pow_lt_pow_left₀ h₂ (by positivity) hn.ne'
  by_cases ez : z = 0
  · exact (not_le_of_gt hsmall) (by simpa [ez] using he)
  have hz₁ : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs ez
  have hb : 0 < (2 : ℚ) ^ (c * n) := by positivity
  have htri := abs_sub (t x ^ n) (t x ^ n - (2 : ℚ) ^ (c * n) * z)
  rw [sub_sub_cancel, abs_mul, abs_of_pos hb] at htri
  have hlow := mul_le_mul_of_nonneg_left hz₁ hb.le
  linarith only [hlow, htri, he, hsmall, hlarge]
