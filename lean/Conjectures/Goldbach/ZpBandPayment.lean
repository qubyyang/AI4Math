import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ZpBandPayment : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let ok := fun m : ℕ => m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m:ℝ)
    let D := fun m : ℕ => if m.Prime then (1:ℝ) else 0
    let J := fun (k m : ℕ) => if ok m then (x m)^k else (0:ℝ)
    let W := fun (g : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ I, (g m : ℂ) * star (χ m)
    let C := fun k : ℕ => (∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ)).re / (N.totient : ℝ)
    let A := I.filter (fun m => ok m ∧ (N-m).Prime)
    let B := A.filter (fun m => m.Prime)
    let Q := A.filter (fun m => ¬ m.Prime)
    ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 →
    let S := Q.filter (fun m => x m ≤ t)
    (B.card:ℝ) - (S.card:ℝ)*t^4 - ((Q \ S).card:ℝ)*(1-2*t)/16 ≤ 2*C 5 - C 4) := by
  classical
  intro N hN hN8 _hNeven
  dsimp only
  set I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
  set ok := fun m : ℕ => m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b
  set x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m:ℝ)
  set D := fun m : ℕ => if m.Prime then (1:ℝ) else 0
  set J := fun (k m : ℕ) => if ok m then (x m)^k else (0:ℝ)
  set W := fun (g : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ I, (g m : ℂ) * star (χ m)
  set C := fun k : ℕ => (∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ)).re / (N.totient : ℝ)
  set A := I.filter (fun m => ok m ∧ (N-m).Prime)
  set B := A.filter (fun m => m.Prime)
  set Q := A.filter (fun m => ¬ m.Prime)
  intro t ht0 ht1
  set S := Q.filter (fun m => x m ≤ t)
  have hI_bounds : ∀ m ∈ I, 2 ≤ m ∧ m < N ∧ N ≤ 4 * m ∧ 4 * m ≤ 3 * N ∧ m.Coprime N := by
    intro m hm
    simp only [I, Finset.mem_filter, Finset.mem_range] at hm
    exact ⟨by omega, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  have hI_reflect : ∀ m ∈ I, N - m ∈ I := by
    intro m hm
    obtain ⟨hm2, hmN, h1, h2, hcop⟩ := hI_bounds m hm
    simp only [I, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [Nat.Coprime, Nat.gcd_comm]
    have hd : Nat.gcd N (N - m) ∣ Nat.gcd m N := by
      refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left _ _)
      have h := Nat.dvd_sub (Nat.gcd_dvd_left N (N - m)) (Nat.gcd_dvd_right N (N - m))
      rwa [Nat.sub_sub_self hmN.le] at h
    exact Nat.dvd_one.mp (hcop ▸ hd)
  have hfactor_prime : ∀ m : ℕ, m.Prime → x m = 1 := by
    intro m hm
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm.one_lt
    have hlog : Real.log (m : ℝ) ≠ 0 := (Real.log_pos hm1).ne'
    simp only [x, hm.minFac_eq, div_self hlog]
  have hfactor_comp : ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → 0 < x m ∧ x m ≤ 1 / 2 := by
    intro m hm2 hnp
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hp1 : (1 : ℝ) < (m.minFac : ℝ) := by exact_mod_cast hp.one_lt
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    have hlogp : 0 < Real.log (m.minFac : ℝ) := Real.log_pos hp1
    have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hm1
    have hle : Real.log ((m.minFac : ℝ) ^ 2) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hsq)
    rw [Real.log_pow] at hle
    have hle' : 2 * Real.log (m.minFac : ℝ) ≤ Real.log (m : ℝ) := by
      push_cast at hle
      linarith
    refine ⟨div_pos hlogp hlogm, ?_⟩
    rw [div_le_iff₀ hlogm]
    linarith
  have hmoment : ∀ k : ℕ, C k = ∑ m ∈ A, (x m) ^ k := by
    intro k
    have hphi_pos : (0 : ℝ) < (N.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hsum_eq :
        ∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ) =
          ∑ m ∈ I, (J k m : ℂ) * (D (N - m) : ℂ) * (N.totient : ℂ) := by
      have hexpand :
          ∀ χ : DirichletCharacter ℂ N,
            χ (-1) * W (J k) χ * star (W D χ) =
              ∑ m ∈ I, ∑ r ∈ I,
                (J k m : ℂ) * (D r : ℂ) * (χ (m : ZMod N)⁻¹ * χ ((N - r : ℕ) : ZMod N)) := by
        intro χ
        simp only [W, star_sum, star_mul, star_star]
        simp only [Complex.star_def, Complex.conj_ofReal]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        refine Finset.sum_congr rfl fun r hr => ?_
        obtain ⟨_, _, _, _, hcopm⟩ := hI_bounds m hm
        obtain ⟨_, hrN, _, _, _⟩ := hI_bounds r hr
        have hm_unit : IsUnit (m : ZMod N) := (ZMod.isUnit_iff_coprime m N).mpr hcopm
        have hstar : starRingEnd ℂ (χ (m : ZMod N)) = χ (m : ZMod N)⁻¹ := by
          have h1 : starRingEnd ℂ (χ (m : ZMod N)) = (χ (m : ZMod N))⁻¹ := by
            rw [← Complex.star_def, MulChar.star_apply', MulChar.inv_apply_eq_inv']
          rw [h1]
          symm
          exact eq_inv_of_mul_eq_one_right (by
            rw [← map_mul, ZMod.mul_inv_of_unit _ hm_unit, map_one])
        have hneg : χ (-1) * χ (r : ZMod N) = χ ((N - r : ℕ) : ZMod N) := by
          rw [← map_mul]
          congr 1
          rw [Nat.cast_sub hrN.le, ZMod.natCast_self, zero_sub]
          ring
        rw [hstar, ← hneg]
        ring
      simp_rw [hexpand]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.sum_comm]
      obtain ⟨hm2, hmN, _, _, hcopm⟩ := hI_bounds m hm
      have hm_unit : IsUnit (m : ZMod N) := (ZMod.isUnit_iff_coprime m N).mpr hcopm
      have hinner :
          ∀ r ∈ I,
            ∑ χ : DirichletCharacter ℂ N,
              (J k m : ℂ) * (D r : ℂ) * (χ (m : ZMod N)⁻¹ * χ ((N - r : ℕ) : ZMod N)) =
              if r = N - m then (J k m : ℂ) * (D r : ℂ) * (N.totient : ℂ) else 0 := by
        intro r hr
        rw [← Finset.mul_sum]
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hm_unit ((N - r : ℕ) : ZMod N)]
        obtain ⟨hr2, hrN, _, _, _⟩ := hI_bounds r hr
        have heq_iff : (m : ZMod N) = ((N - r : ℕ) : ZMod N) ↔ r = N - m := by
          rw [ZMod.natCast_eq_natCast_iff]
          constructor
          · intro hmod
            have : m % N = (N - r) % N := hmod
            rw [Nat.mod_eq_of_lt hmN, Nat.mod_eq_of_lt (by omega)] at this
            omega
          · intro hreq
            rw [show N - r = m by omega]
        by_cases h : r = N - m
        · simp [h, heq_iff.mpr h]
        · simp [h, mt heq_iff.mp h]
      rw [Finset.sum_congr rfl hinner]
      rw [Finset.sum_ite_eq' I (N - m)]
      simp [hI_reflect m hm]
    simp only [C]
    rw [hsum_eq]
    have hre :
        (∑ m ∈ I, (J k m : ℂ) * (D (N - m) : ℂ) * (N.totient : ℂ)).re =
          (∑ m ∈ I, J k m * D (N - m)) * (N.totient : ℝ) := by
      have hcast :
          ∑ m ∈ I, (J k m : ℂ) * (D (N - m) : ℂ) * (N.totient : ℂ) =
            (((∑ m ∈ I, J k m * D (N - m)) * (N.totient : ℝ) : ℝ) : ℂ) := by
        push_cast
        rw [Finset.sum_mul]
      rw [hcast, Complex.ofReal_re]
    rw [hre, mul_div_cancel_right₀ _ hphi_pos.ne']
    have hfilter : ∑ m ∈ I, J k m * D (N - m) = ∑ m ∈ A, (x m) ^ k := by
      have hterm : ∀ m ∈ I, J k m * D (N - m) = if ok m ∧ (N - m).Prime then (x m) ^ k else 0 := by
        intro m _
        simp only [J, D]
        by_cases h1 : ok m <;> by_cases h2 : (N - m).Prime <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    exact hfilter
  have hsplitA : ∀ f : ℕ → ℝ, ∑ m ∈ A, f m = (∑ m ∈ B, f m) + ∑ m ∈ Q, f m := by
    intro f
    simpa [B, Q] using (Finset.sum_filter_add_sum_filter_not A (fun m => m.Prime) f).symm
  have hsplitQ : ∀ f : ℕ → ℝ, ∑ m ∈ Q, f m = (∑ m ∈ S, f m) + ∑ m ∈ Q \ S, f m := by
    intro f
    have hsub : S ⊆ Q := Finset.filter_subset _ _
    linarith [Finset.sum_sdiff (f := f) hsub]
  change (B.card : ℝ) - (S.card : ℝ) * t ^ 4 - ((Q \ S).card : ℝ) * (1 - 2 * t) / 16 ≤ 2 * C 5 - C 4
  rw [hmoment 5, hmoment 4, hsplitA (fun m => (x m) ^ 5), hsplitA (fun m => (x m) ^ 4)]
  have hB_eq : 2 * ∑ m ∈ B, (x m) ^ 5 - ∑ m ∈ B, (x m) ^ 4 = (B.card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      ∑ m ∈ B, (2 * (x m) ^ 5 - (x m) ^ 4) = ∑ _m ∈ B, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmp : m.Prime := (Finset.mem_filter.mp hm).2
        rw [hfactor_prime m hmp]
        norm_num
      _ = (B.card : ℝ) := by simp
  have hS_bound : -(S.card : ℝ) * t ^ 4 ≤ 2 * ∑ m ∈ S, (x m) ^ 5 - ∑ m ∈ S, (x m) ^ 4 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hlhs : -(S.card : ℝ) * t ^ 4 = ∑ _m ∈ S, -(t ^ 4) := by
      simp [mul_comm]
    rw [hlhs]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmS := Finset.mem_filter.mp hm
    have hmQ := Finset.mem_filter.mp hmS.1
    have hmI : m ∈ I := (Finset.mem_filter.mp hmQ.1).1
    have ⟨hxpos, hxhalf⟩ := hfactor_comp m (hI_bounds m hmI).1 hmQ.2
    have hxt : x m ≤ t := hmS.2
    have hpow : (x m) ^ 4 ≤ t ^ 4 := by gcongr
    have h1 : 0 ≤ (x m) ^ 4 := by positivity
    have h2 : 0 ≤ 2 * (x m) := by linarith
    have h3 : (x m) ^ 4 * (1 - 2 * x m) ≤ (x m) ^ 4 := by nlinarith
    nlinarith
  have hQS_bound :
      -((Q \ S).card : ℝ) * (1 - 2 * t) / 16 ≤
        2 * ∑ m ∈ Q \ S, (x m) ^ 5 - ∑ m ∈ Q \ S, (x m) ^ 4 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hlhs : -((Q \ S).card : ℝ) * (1 - 2 * t) / 16 = ∑ _m ∈ Q \ S, -((1 - 2 * t) / 16) := by
      simp
      ring
    rw [hlhs]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_sdiff := Finset.mem_sdiff.mp hm
    have hmQ := Finset.mem_filter.mp hm_sdiff.1
    have hnotS : ¬ x m ≤ t := fun hle => hm_sdiff.2 (Finset.mem_filter.mpr ⟨hm_sdiff.1, hle⟩)
    have htx : t < x m := lt_of_not_ge hnotS
    have hmI : m ∈ I := (Finset.mem_filter.mp hmQ.1).1
    have ⟨hxpos, hxhalf⟩ := hfactor_comp m (hI_bounds m hmI).1 hmQ.2
    have hpow : (x m) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := by gcongr
    have hfac : 0 ≤ 1 - 2 * x m := by linarith
    have hfac_le : 1 - 2 * x m ≤ 1 - 2 * t := by linarith
    have hprod : (x m) ^ 4 * (1 - 2 * x m) ≤ (1 - 2 * t) / 16 := by nlinarith
    nlinarith
  have hQ5 := hsplitQ (fun m => (x m) ^ 5)
  have hQ4 := hsplitQ (fun m => (x m) ^ 4)
  linarith
