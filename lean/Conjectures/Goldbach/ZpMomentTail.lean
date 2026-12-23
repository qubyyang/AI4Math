import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ZpMomentTail : (by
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
    ∀ k : ℕ, (B.card:ℝ) ≤ C k ∧ C k ≤ (B.card:ℝ) + (Q.card:ℝ) / 2^k) := by
  classical
  intro N _ hN _hEven I ok x D J W C A B Q k
  have hNpos : 0 < N := by omega
  have htot_pos : (0 : ℝ) < (N.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hNpos
  have hstar_char : ∀ (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ),
      star (χ (u : ZMod N)) = χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    intro χ u
    have hnorm : ‖χ (u : ZMod N)‖ = 1 := χ.unit_norm_eq_one u
    have hmul_star : χ (u : ZMod N) * star (χ (u : ZMod N)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hmul_inv : χ (u : ZMod N) * χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have hne : χ (u : ZMod N) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hmul_inv
      exact zero_ne_one hmul_inv
    exact mul_left_cancel₀ hne (hmul_star.trans hmul_inv.symm)
  have horth : ∀ (m r : ℕ), m.Coprime N → r.Coprime N →
      ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ (m : ZMod N)) * χ (r : ZMod N) =
        if (m : ZMod N) + (r : ZMod N) = 0 then (N.totient : ℂ) else 0 := by
    intro m r hm hr
    let u : (ZMod N)ˣ := ZMod.unitOfCoprime m hm
    let v : (ZMod N)ˣ := ZMod.unitOfCoprime r hr
    have hu : (u : ZMod N) = (m : ZMod N) := ZMod.coe_unitOfCoprime m hm
    have hv : (v : ZMod N) = (r : ZMod N) := ZMod.coe_unitOfCoprime r hr
    have hsum_eq :
        ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ (m : ZMod N)) * χ (r : ZMod N) =
        ∑ χ : DirichletCharacter ℂ N,
          χ ((-1 : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (v : ZMod N)) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [← hu, ← hv, hstar_char χ u, ← map_mul, ← map_mul]
    rw [hsum_eq, DirichletCharacter.sum_characters_eq ℂ]
    have hiff : ((-1 : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (v : ZMod N) = 1) ↔
        ((m : ZMod N) + (r : ZMod N) = 0) := by
      rw [← hu, ← hv]
      constructor
      · intro h
        have h' : (u : ZMod N) * ((-1 : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (v : ZMod N)) =
            (u : ZMod N) * 1 := congrArg (fun z => (u : ZMod N) * z) h
        have hcancel : (u : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        calc (u : ZMod N) + (v : ZMod N)
            = (u : ZMod N) * 1 + (v : ZMod N) := by ring
          _ = (u : ZMod N) * ((-1 : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (v : ZMod N)) +
                (v : ZMod N) := by rw [← h']
          _ = -((u : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) * (v : ZMod N) + (v : ZMod N) := by ring
          _ = 0 := by rw [hcancel]; ring
      · intro h
        have hv_eq : (v : ZMod N) = -(u : ZMod N) := eq_neg_of_add_eq_zero_right h
        have hcancel : ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [hv_eq]
        calc (-1 : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * -(u : ZMod N)
            = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N) := by ring
          _ = 1 := hcancel
    simp only [hiff]
  have hI_refl : ∀ m ∈ I, N - m ∈ I := by
    intro m hm
    simp only [I, Finset.mem_filter, Finset.mem_range] at hm ⊢
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (Nat.coprime_self_sub_left (by omega)).mpr hm.2.2.2
  have hcond_eq : ∀ m ∈ I, ∀ r ∈ I, ((m : ZMod N) + (r : ZMod N) = 0) ↔ r = N - m := by
    intro m hm r hr
    simp only [I, Finset.mem_filter, Finset.mem_range] at hm hr
    constructor
    · intro h
      have hcast : ((m + r : ℕ) : ZMod N) = 0 := by simpa [Nat.cast_add] using h
      have hdvd : N ∣ m + r := (ZMod.natCast_eq_zero_iff (m + r) N).mp hcast
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by
        by_cases h0 : q = 0
        · subst h0; simp at hq; omega
        · have hge : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr h0
          have hlt : q < 2 := by nlinarith
          omega
      subst hq1; omega
    · intro h
      have hsum : m + r = N := by omega
      have : ((m + r : ℕ) : ZMod N) = (N : ZMod N) := congrArg Nat.cast hsum
      simpa [Nat.cast_add, ZMod.natCast_self] using this
  have hinv : C k = ∑ m ∈ A, (x m) ^ k := by
    have hexpand :
        ∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ) =
        ∑ m ∈ I, (J k m : ℂ) * (D (N - m) : ℂ) * (N.totient : ℂ) := by
      calc
        ∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ)
            = ∑ χ : DirichletCharacter ℂ N,
                ∑ m ∈ I, ∑ r ∈ I,
                  (J k m : ℂ) * (D r : ℂ) * (χ (-1) * star (χ (m : ZMod N)) * χ (r : ZMod N)) := by
              refine Finset.sum_congr rfl fun χ _ => ?_
              simp only [W, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
                Complex.conj_conj]
              rw [Finset.mul_sum]
              have hswap :
                  ∑ r ∈ I, (χ (-1) * ∑ m ∈ I, ↑(J k m) * (starRingEnd ℂ) (χ ↑m)) * (χ ↑r * ↑(D r)) =
                  ∑ r ∈ I, ∑ m ∈ I, ↑(J k m) * ↑(D r) * (χ (-1) * (starRingEnd ℂ) (χ ↑m) * χ ↑r) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun m _ => ?_
                ring
              rw [hswap, Finset.sum_comm]
        _ = ∑ m ∈ I, ∑ χ : DirichletCharacter ℂ N,
              ∑ r ∈ I,
                (J k m : ℂ) * (D r : ℂ) * (χ (-1) * star (χ (m : ZMod N)) * χ (r : ZMod N)) := by
              exact Finset.sum_comm
        _ = ∑ m ∈ I, ∑ r ∈ I,
              (J k m : ℂ) * (D r : ℂ) *
                (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ (m : ZMod N)) * χ (r : ZMod N)) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ m ∈ I, (J k m : ℂ) * (D (N - m) : ℂ) * (N.totient : ℂ) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              have hm_cop : m.Coprime N := (Finset.mem_filter.mp hm).2.2.2
              have hinner :
                  ∑ r ∈ I,
                    (J k m : ℂ) * (D r : ℂ) *
                      (∑ χ : DirichletCharacter ℂ N,
                        χ (-1) * star (χ (m : ZMod N)) * χ (r : ZMod N)) =
                  ∑ r ∈ I,
                    if r = N - m then (J k m : ℂ) * (D r : ℂ) * (N.totient : ℂ) else 0 := by
                refine Finset.sum_congr rfl fun r hr => ?_
                have hr_cop : r.Coprime N := (Finset.mem_filter.mp hr).2.2.2
                rw [horth m r hm_cop hr_cop]
                simp only [hcond_eq m hm r hr]
                split_ifs <;> simp
              rw [hinner, Finset.sum_ite_eq']
              simp [hI_refl m hm]
    have hre :
        (∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ)).re =
        (∑ m ∈ I, J k m * D (N - m)) * (N.totient : ℝ) := by
      rw [hexpand, ← Finset.sum_mul]
      have hcast :
          (∑ m ∈ I, (J k m : ℂ) * (D (N - m) : ℂ)) * (N.totient : ℂ) =
          (((∑ m ∈ I, J k m * D (N - m)) * (N.totient : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.ofReal_re]
    change (∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ)).re / (N.totient : ℝ) =
      ∑ m ∈ A, (x m) ^ k
    rw [hre, mul_div_cancel_right₀ _ htot_pos.ne']
    have hfilt :
        ∑ m ∈ I, J k m * D (N - m) =
        ∑ m ∈ I, if ok m ∧ (N - m).Prime then (x m) ^ k else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [J, D]
      by_cases h1 : ok m <;> by_cases h2 : (N - m).Prime <;> simp [h1, h2]
    rw [hfilt, ← Finset.sum_filter]
  have hsplit : ∑ m ∈ A, (x m) ^ k = (∑ m ∈ B, (x m) ^ k) + (∑ m ∈ Q, (x m) ^ k) := by
    exact (Finset.sum_filter_add_sum_filter_not A (fun m => m.Prime) (fun m => (x m) ^ k)).symm
  have hB : ∑ m ∈ B, (x m) ^ k = (B.card : ℝ) := by
    have h1 : ∑ m ∈ B, (x m) ^ k = ∑ _m ∈ B, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hp : m.Prime := (Finset.mem_filter.mp hm).2
      have hlog_ne : Real.log (m : ℝ) ≠ 0 := by
        exact (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      have hx1 : x m = 1 := by
        dsimp only [x]
        rw [hp.minFac_eq, div_self hlog_ne]
      rw [hx1, one_pow]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hQ_low : 0 ≤ ∑ m ∈ Q, (x m) ^ k := by
    refine Finset.sum_nonneg fun m hm => ?_
    have hmA : m ∈ A := (Finset.mem_filter.mp hm).1
    have hmI : m ∈ I := (Finset.mem_filter.mp hmA).1
    have hbound : N ≤ 4 * m := (Finset.mem_filter.mp hmI).2.1
    have hm2 : 2 ≤ m := by omega
    have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hlog_num : 0 ≤ Real.log (m.minFac : ℝ) :=
      (Real.log_pos (by exact_mod_cast hmp.one_lt)).le
    have hlog_den : 0 < Real.log (m : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have hx_nonneg : 0 ≤ x m := div_nonneg hlog_num hlog_den.le
    exact pow_nonneg hx_nonneg k
  have hQ_high : ∑ m ∈ Q, (x m) ^ k ≤ (Q.card : ℝ) / 2 ^ k := by
    have hle : ∑ m ∈ Q, (x m) ^ k ≤ ∑ _m ∈ Q, ((1 : ℝ) / 2 ^ k) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hmA : m ∈ A := (Finset.mem_filter.mp hm).1
      have hm_np : ¬ m.Prime := (Finset.mem_filter.mp hm).2
      have hmI : m ∈ I := (Finset.mem_filter.mp hmA).1
      have hbound : N ≤ 4 * m := (Finset.mem_filter.mp hmI).2.1
      have hm2 : 2 ≤ m := by omega
      have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_pos : (0 : ℝ) < (m.minFac : ℝ) := by exact_mod_cast hmp.pos
      have hlog_num : 0 ≤ Real.log (m.minFac : ℝ) :=
        (Real.log_pos (by exact_mod_cast hmp.one_lt)).le
      have hlog_den : 0 < Real.log (m : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < m by omega))
      have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hm_np
      have hlog_sq : 2 * Real.log (m.minFac : ℝ) ≤ Real.log (m : ℝ) := by
        have h1 : Real.log ((m.minFac : ℝ) ^ 2) ≤ Real.log (m : ℝ) := by
          refine Real.log_le_log (by positivity) ?_
          exact_mod_cast hsq
        rw [Real.log_pow] at h1
        norm_num at h1
        exact h1
      have hx_le : x m ≤ 1 / 2 := by
        dsimp only [x]
        rw [div_le_iff₀ hlog_den]
        linarith
      have hx_nonneg : 0 ≤ x m := div_nonneg hlog_num hlog_den.le
      calc (x m) ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ hx_nonneg hx_le k
        _ = 1 / 2 ^ k := by rw [div_pow, one_pow]
    calc ∑ m ∈ Q, (x m) ^ k ≤ ∑ _m ∈ Q, ((1 : ℝ) / 2 ^ k) := hle
      _ = (Q.card : ℝ) * (1 / 2 ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Q.card : ℝ) / 2 ^ k := by ring
  rw [hinv, hsplit, hB]
  constructor <;> linarith
