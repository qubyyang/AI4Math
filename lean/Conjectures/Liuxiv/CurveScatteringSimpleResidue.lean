import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

theorem Conjectures.Liuxiv.CurveScatteringSimpleResidue : (∀ (Q g : ℕ) (P : Polynomial ℤ), 1 < Q → P.natDegree = 2 * g → P.eval 0 = 1 →
  let q : ℂ := Q
  let F := fun t : ℂ => P.eval₂ (Int.castRingHom ℂ) t
  (∀ t : ℂ, t ≠ 0 → F t = q ^ g * t ^ (2 * g) * F ((q * t)⁻¹)) →
  (∀ t : ℂ, F t = 0 → ‖t‖ ^ 2 = (Q : ℝ)⁻¹) →
  let N := fun t : ℂ => (q - t) * F t
  let B := fun t : ℂ => q ^ g * F (t / q)
  let D := fun t : ℂ => (1 - q * t) * B t
  let M := fun t : ℂ => N t / D t
  let a := q⁻¹
  let c := -N a / (q * B a)
  (∀ t : ℂ, ‖t‖ < (Q : ℝ)⁻¹ → D t ≠ 0) ∧
  (∀ t : ℂ, t ≠ 0 → D t ≠ 0 → D (t⁻¹) ≠ 0 → M t * M (t⁻¹) = 1) ∧
  D a = 0 ∧ N a ≠ 0 ∧ c ≠ 0 ∧ meromorphicOrderAt M a = -1 ∧
  Filter.Tendsto (fun t => (t - a) * M t) (nhdsWithin a {a}ᶜ) (nhds c)) := by
  intro Q g P hQ _hdegree _hconstant q F hFE hroots N B D M a c
  have hQreal : 1 < (Q : ℝ) := Nat.one_lt_cast.mpr hQ
  have hQpos : 0 < (Q : ℝ) := zero_lt_one.trans hQreal
  have hq : q ≠ 0 := by
    change (Q : ℂ) ≠ 0
    exact Nat.cast_ne_zero.mpr (ne_of_gt (Nat.zero_lt_one.trans hQ))
  have hnormq : ‖q‖ = (Q : ℝ) := Complex.norm_natCast Q
  have hnorma : ‖a‖ = (Q : ℝ)⁻¹ := by
    change ‖q⁻¹‖ = (Q : ℝ)⁻¹
    rw [norm_inv, hnormq]
  have hrpos : 0 < (Q : ℝ)⁻¹ := inv_pos.mpr hQpos
  have hrlt : (Q : ℝ)⁻¹ < 1 := (inv_lt_one₀ hQpos).mpr hQreal
  have hrsq : ((Q : ℝ)⁻¹) ^ 2 < (Q : ℝ)⁻¹ := by
    simpa only [pow_two, mul_one] using mul_lt_mul_of_pos_left hrlt hrpos
  have hF_ne (z : ℂ) (hz : ‖z‖ ≤ (Q : ℝ)⁻¹) : F z ≠ 0 := by
    intro hzero
    have hsq : ‖z‖ ^ 2 ≤ ((Q : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    exact (hsq.trans_lt hrsq).ne (hroots z hzero)
  have hB_ne (z : ℂ) (hz : ‖z‖ ≤ (Q : ℝ)⁻¹) : B z ≠ 0 := by
    have hdiv : ‖z / q‖ ≤ (Q : ℝ)⁻¹ := by
      rw [norm_div, hnormq]
      exact (div_le_self (norm_nonneg z) hQreal.le).trans hz
    exact mul_ne_zero (pow_ne_zero g hq) (hF_ne (z / q) hdiv)
  have hqa : q * a = 1 := mul_inv_cancel₀ hq
  have hD_factor (z : ℂ) : D z = (z - a) * (-(q * B z)) := by
    change (1 - q * z) * B z = (z - a) * (-(q * B z))
    rw [← hqa]
    ring
  have hD_disk : ∀ z : ℂ, ‖z‖ < (Q : ℝ)⁻¹ → D z ≠ 0 := by
    intro z hz
    have hza : z ≠ a := by
      intro heq
      rw [heq, hnorma] at hz
      exact (lt_irrefl _) hz
    rw [hD_factor z]
    exact mul_ne_zero (sub_ne_zero.mpr hza) (neg_ne_zero.mpr (mul_ne_zero hq (hB_ne z hz.le)))
  have hF_inv (z : ℂ) (hz : z ≠ 0) : F z = z ^ (2 * g) * B (z⁻¹) := by
    have hinv : (q * z)⁻¹ = z⁻¹ / q := by rw [mul_inv_rev, div_eq_mul_inv]
    calc
      F z = q ^ g * z ^ (2 * g) * F ((q * z)⁻¹) := hFE z hz
      _ = z ^ (2 * g) * B (z⁻¹) := by
        rw [hinv]
        change q ^ g * z ^ (2 * g) * F (z⁻¹ / q) =
          z ^ (2 * g) * (q ^ g * F (z⁻¹ / q))
        ring
  have hN_inv (z : ℂ) (hz : z ≠ 0) : N z = -(z ^ (2 * g + 1)) * D (z⁻¹) := by
    have hlin : q - z = -z * (1 - q * z⁻¹) := by
      calc
        q - z = q * (z * z⁻¹) - z := by rw [mul_inv_cancel₀ hz, mul_one]
        _ = -z * (1 - q * z⁻¹) := by ring
    change (q - z) * F z = -(z ^ (2 * g + 1)) * ((1 - q * z⁻¹) * B (z⁻¹))
    rw [hlin, hF_inv z hz, pow_succ z (2 * g)]
    ring
  have hM_inv : ∀ z : ℂ, z ≠ 0 → D z ≠ 0 → D (z⁻¹) ≠ 0 → M z * M (z⁻¹) = 1 := by
    intro z hz hDz hDinv
    have hprod : N z * N (z⁻¹) = D z * D (z⁻¹) := by
      calc
        N z * N (z⁻¹) =
            (-(z ^ (2 * g + 1)) * D (z⁻¹)) * (-((z⁻¹) ^ (2 * g + 1)) * D z) := by
          rw [hN_inv z hz, hN_inv (z⁻¹) (inv_ne_zero hz), inv_inv]
        _ = (z ^ (2 * g + 1) * (z⁻¹) ^ (2 * g + 1)) * (D z * D (z⁻¹)) := by ring
        _ = D z * D (z⁻¹) := by
          rw [← mul_pow z (z⁻¹) (2 * g + 1), mul_inv_cancel₀ hz, one_pow, one_mul]
    change N z / D z * (N (z⁻¹) / D (z⁻¹)) = 1
    rw [div_mul_div_comm, hprod, div_self (mul_ne_zero hDz hDinv)]
  have hDa : D a = 0 := by rw [hD_factor a, sub_self, zero_mul]
  have hNa : N a ≠ 0 := by
    have hne : q ≠ a := by
      intro heq
      have he : ‖q‖ = ‖a‖ := congrArg (fun z : ℂ => ‖z‖) heq
      rw [hnormq, hnorma] at he
      exact (hrlt.trans hQreal).ne he.symm
    exact mul_ne_zero (sub_ne_zero.mpr hne) (hF_ne a hnorma.le)
  have hqBa : q * B a ≠ 0 := mul_ne_zero hq (hB_ne a hnorma.le)
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hNa) hqBa
  let G : ℂ → ℂ := fun z => -N z / (q * B z)
  have hF_analytic (z : ℂ) : AnalyticAt ℂ F z := by
    simpa only [F, Polynomial.eval₂_eq_eval_map] using
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (P.map (Int.castRingHom ℂ))) z (Set.mem_univ z)
  have hN_analytic : AnalyticAt ℂ N a := by
    have hlin : AnalyticAt ℂ (fun z : ℂ => q - z) a :=
      (analyticAt_const (v := q)).sub analyticAt_id
    exact hlin.mul (hF_analytic a)
  have hB_analytic : AnalyticAt ℂ B a := by
    have hdiv : AnalyticAt ℂ (fun z : ℂ => z / q) a := analyticAt_id.div_const
    have hcomp : AnalyticAt ℂ (fun z : ℂ => F (z / q)) a :=
      AnalyticAt.comp (g := F) (f := fun z : ℂ => z / q) (x := a)
        (hF_analytic (a / q)) hdiv
    exact (analyticAt_const (v := q ^ g)).mul hcomp
  have hden_analytic : AnalyticAt ℂ (fun z => q * B z) a :=
    (analyticAt_const (v := q)).mul hB_analytic
  have hG_analytic : AnalyticAt ℂ G a := hN_analytic.neg.div hden_analytic hqBa
  have hM_factor (z : ℂ) : M z = (z - a)⁻¹ * G z := by
    change N z / D z = (z - a)⁻¹ * (-N z / (q * B z))
    simp only [hD_factor, div_eq_mul_inv, mul_inv_rev, inv_neg] <;> ring
  have hM_smul : ∀ᶠ z in nhdsWithin a {a}ᶜ, M z = (z - a) ^ (-1 : ℤ) • G z :=
    Filter.Eventually.of_forall fun z => by
      simpa only [zpow_neg_one, smul_eq_mul] using hM_factor z
  have hM_meromorphic : MeromorphicAt M a :=
    MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-1, G, hG_analytic, hM_smul⟩
  have horder : meromorphicOrderAt M a = -1 := by
    change meromorphicOrderAt M a = ((-1 : ℤ) : WithTop ℤ)
    exact (meromorphicOrderAt_eq_int_iff (n := -1) hM_meromorphic).mpr ⟨G, hG_analytic, hc, hM_smul⟩
  refine ⟨hD_disk, hM_inv, hDa, hNa, hc, horder, ?_⟩
  have hlim : Filter.Tendsto G (nhdsWithin a {a}ᶜ) (nhds c) :=
    hG_analytic.continuousAt.continuousWithinAt.tendsto
  refine hlim.congr' (Filter.eventually_of_mem
    (self_mem_nhdsWithin (a := a) (s := ({a} : Set ℂ)ᶜ)) ?_)
  intro z hz
  have hza : z ≠ a := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz
  change G z = (z - a) * M z
  rw [hM_factor z, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hza), one_mul]
