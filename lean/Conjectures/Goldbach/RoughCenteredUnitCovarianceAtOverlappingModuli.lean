import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace RoughCenteredUnitCovarianceHelpers

private lemma prod_one_sub_primeFactors (n : ℕ) (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) = (n.totient : ℝ) / (n : ℝ) := by
  have hq : (n.totient : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors n
  have hr : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg ((↑) : ℚ → ℝ) hq
    simpa [Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast] using this
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [eq_div_iff hn_pos.ne']
  linarith

private lemma primeFactors_lcm_eq (D E : ℕ) (hD : D ≠ 0) (hE : E ≠ 0) :
    (Nat.lcm D E).primeFactors = D.primeFactors ∪ E.primeFactors := by
  ext p
  simp only [Finset.mem_union, Nat.mem_primeFactors, ne_eq, Nat.lcm_ne_zero hD hE, hD, hE,
    not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hmul : p ∣ D * E := hdvd.trans (Nat.lcm_dvd_mul D E)
    rcases hp.dvd_mul.mp hmul with h | h
    · left; exact ⟨hp, h⟩
    · right; exact ⟨hp, h⟩
  · rintro (⟨hp, hdvd⟩ | ⟨hp, hdvd⟩)
    · exact ⟨hp, hdvd.trans (Nat.dvd_lcm_left D E)⟩
    · exact ⟨hp, hdvd.trans (Nat.dvd_lcm_right D E)⟩

private lemma totient_mul_totient_eq (D E : ℕ) (hD : 0 < D) (hE : 0 < E) :
    (D.totient : ℝ) * (E.totient : ℝ) =
      ((Nat.lcm D E).totient : ℝ) * ((Nat.gcd D E).totient : ℝ) := by
  have hd : 0 < Nat.gcd D E := Nat.gcd_pos_of_pos_left E hD
  have hM : 0 < Nat.lcm D E := Nat.lcm_pos hD hE
  have hprod :
      (∏ p ∈ D.primeFactors, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ E.primeFactors, (1 - (p : ℝ)⁻¹)) =
      (∏ p ∈ (Nat.lcm D E).primeFactors, (1 - (p : ℝ)⁻¹)) *
      (∏ p ∈ (Nat.gcd D E).primeFactors, (1 - (p : ℝ)⁻¹)) := by
    rw [primeFactors_lcm_eq D E hD.ne' hE.ne', Nat.primeFactors_gcd hD.ne' hE.ne']
    exact (Finset.prod_union_inter (s₁ := D.primeFactors) (s₂ := E.primeFactors)
      (f := fun p => (1 - (p : ℝ)⁻¹))).symm
  rw [prod_one_sub_primeFactors D hD, prod_one_sub_primeFactors E hE,
      prod_one_sub_primeFactors (Nat.lcm D E) hM,
      prod_one_sub_primeFactors (Nat.gcd D E) hd] at hprod
  have hDM : (D : ℝ) * (E : ℝ) = (Nat.gcd D E : ℝ) * (Nat.lcm D E : ℝ) := by
    exact_mod_cast (Nat.gcd_mul_lcm D E).symm
  have hDp : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hEp : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hdp : (0 : ℝ) < Nat.gcd D E := Nat.cast_pos.mpr hd
  have hMp : (0 : ℝ) < Nat.lcm D E := Nat.cast_pos.mpr hM
  field_simp [hDp.ne', hEp.ne', hdp.ne', hMp.ne'] at hprod
  have hDE_pos : (0 : ℝ) < (D : ℝ) * (E : ℝ) := mul_pos hDp hEp
  apply mul_right_cancel₀ hDE_pos.ne'
  calc ((D.totient : ℝ) * (E.totient : ℝ)) * ((D : ℝ) * (E : ℝ))
      = ((D.totient : ℝ) * (E.totient : ℝ)) * ((Nat.lcm D E : ℝ) * (Nat.gcd D E : ℝ)) := by
          rw [hDM]; ring
    _ = (D : ℝ) * (E : ℝ) * ((Nat.lcm D E).totient : ℝ) * ((Nat.gcd D E).totient : ℝ) := by
          linarith [hprod]
    _ = ((Nat.lcm D E).totient : ℝ) * ((Nat.gcd D E).totient : ℝ) * ((D : ℝ) * (E : ℝ)) := by
          ring

private lemma prod_sdiff_primeFactors (D E : ℕ) (hD : 0 < D) (hE : 0 < E) :
    ∏ p ∈ E.primeFactors \ D.primeFactors, (1 - (p : ℝ)⁻¹) =
      ((E.totient : ℝ) * (Nat.gcd D E : ℝ)) / ((E : ℝ) * ((Nat.gcd D E).totient : ℝ)) := by
  have hd : 0 < Nat.gcd D E := Nat.gcd_pos_of_pos_left E hD
  have hsplit :
      (∏ p ∈ E.primeFactors \ D.primeFactors, (1 - (p : ℝ)⁻¹)) *
      (∏ p ∈ (Nat.gcd D E).primeFactors, (1 - (p : ℝ)⁻¹)) =
      ∏ p ∈ E.primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [Nat.primeFactors_gcd hD.ne' hE.ne', Finset.inter_comm]
    have hsdiff : E.primeFactors \ (E.primeFactors ∩ D.primeFactors) =
        E.primeFactors \ D.primeFactors := by
      ext p; simp
    rw [← hsdiff]
    exact Finset.prod_sdiff Finset.inter_subset_left
  rw [prod_one_sub_primeFactors (Nat.gcd D E) hd, prod_one_sub_primeFactors E hE] at hsplit
  have hEp : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hdp : (0 : ℝ) < Nat.gcd D E := Nat.cast_pos.mpr hd
  have hφd : (0 : ℝ) < (Nat.gcd D E).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  field_simp [hEp.ne', hdp.ne', hφd.ne'] at hsplit ⊢
  linarith

private lemma prod_primes_dvd_iff (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (v : ℕ) :
    (∏ p ∈ T, p) ∣ v ↔ ∀ p ∈ T, p ∣ v := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.forall_mem_insert]
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      have haux : ∀ (u : Finset ℕ), (∀ q ∈ u, q.Prime ∧ p ≠ q) → p.Coprime (∏ q ∈ u, q) := by
        intro u
        induction u using Finset.induction_on with
        | empty => intro _; exact Nat.coprime_one_right p
        | @insert q u' hq ih =>
          intro hu
          rw [Finset.prod_insert hq]
          have h1 := hu q (Finset.mem_insert_self q u')
          exact ((Nat.coprime_primes hp_prime h1.1).mpr h1.2).mul_right
            (ih fun r hr => hu r (Finset.mem_insert_of_mem hr))
      exact haux s fun q hq => ⟨hs_prime q hq, fun heq => hp (heq ▸ hq)⟩
    constructor
    · intro h
      refine ⟨(dvd_mul_right p _).trans h, (ih hs_prime).mp ((dvd_mul_left _ p).trans h)⟩
    · rintro ⟨hpv, hsv⟩
      exact hcop.mul_dvd_of_dvd_of_dvd hpv ((ih hs_prime).mpr hsv)

private lemma powerset_primeFactors_card_le_divisors (n : ℕ) (hn : n ≠ 0) :
    n.primeFactors.powerset.card ≤ n.divisors.card := by
  refine Finset.card_le_card_of_injOn (fun T => ∏ p ∈ T, p) ?_ ?_
  · intro T hT
    have hsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
    dsimp only
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, hn⟩
    exact (Finset.prod_dvd_prod_of_subset T n.primeFactors id hsub).trans
      (Nat.prod_primeFactors_dvd n)
  · intro T₁ hT₁ T₂ hT₂ heq
    have h₁ : ∀ p ∈ T₁, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₁ hp)
    have h₂ : ∀ p ∈ T₂, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₂ hp)
    have hsub_of : ∀ A B : Finset ℕ, (∀ p ∈ A, p.Prime) → (∀ p ∈ B, p.Prime) →
        ∏ p ∈ A, p = ∏ p ∈ B, p → A ⊆ B := by
      intro A B hA hB hAB p hpA
      have hp_prime : p.Prime := hA p hpA
      have hdvd : p ∣ ∏ q ∈ B, q := by
        rw [← hAB]
        exact Finset.dvd_prod_of_mem id hpA
      have hex_lemma : ∀ (C : Finset ℕ), p ∣ ∏ q ∈ C, q → ∃ q ∈ C, p ∣ q := by
        intro C
        induction C using Finset.induction_on with
        | empty =>
          intro h; simp only [Finset.prod_empty] at h
          exact absurd h hp_prime.not_dvd_one
        | @insert q s hq ih =>
          intro h
          rw [Finset.prod_insert hq] at h
          rcases hp_prime.dvd_mul.mp h with h1 | h2
          · exact ⟨q, Finset.mem_insert_self q s, h1⟩
          · obtain ⟨r, hr, hpr⟩ := ih h2
            exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
      have hex : ∃ q ∈ B, p ∣ q := hex_lemma B hdvd
      obtain ⟨q, hqB, hpq⟩ := hex
      have hq_prime : q.Prime := hB q hqB
      have heq_pq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact heq_pq ▸ hqB
    exact Finset.Subset.antisymm (hsub_of T₁ T₂ h₁ h₂ heq) (hsub_of T₂ T₁ h₂ h₁ heq.symm)

private lemma solve_mul_modEq (q h N : ℕ) (hq : 0 < q) (hh : h.Coprime q) :
    ∃ v₀ : ℕ, h * v₀ ≡ N [MOD q] ∧ ∀ v : ℕ, h * v ≡ N [MOD q] ↔ v ≡ v₀ [MOD q] := by
  have : NeZero q := ⟨hq.ne'⟩
  have hunit : IsUnit (h : ZMod q) := (ZMod.isUnit_iff_coprime h q).mpr hh
  let u : (ZMod q)ˣ := hunit.unit
  let z : ZMod q := ↑(u⁻¹) * (N : ZMod q)
  refine ⟨z.val, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have h1 : (h : ZMod q) * (↑(u⁻¹) : ZMod q) = 1 := by
      change (u : ZMod q) * (↑(u⁻¹) : ZMod q) = 1
      exact u.mul_inv
    calc (h : ZMod q) * z = ((h : ZMod q) * ↑(u⁻¹)) * (N : ZMod q) := by ring
      _ = 1 * (N : ZMod q) := by rw [h1]
      _ = (N : ZMod q) := one_mul _
  · intro v
    rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have h1 : (↑(u⁻¹) : ZMod q) * (h : ZMod q) = 1 := by
      change (↑(u⁻¹) : ZMod q) * (u : ZMod q) = 1
      exact u.inv_mul
    have h2 : (h : ZMod q) * (↑(u⁻¹) : ZMod q) = 1 := by
      change (u : ZMod q) * (↑(u⁻¹) : ZMod q) = 1
      exact u.mul_inv
    constructor
    · intro hv
      calc (v : ZMod q) = 1 * (v : ZMod q) := (one_mul _).symm
        _ = (↑(u⁻¹) * (h : ZMod q)) * (v : ZMod q) := by rw [h1]
        _ = ↑(u⁻¹) * ((h : ZMod q) * (v : ZMod q)) := by ring
        _ = ↑(u⁻¹) * (N : ZMod q) := by rw [hv]
    · intro hv
      calc (h : ZMod q) * (v : ZMod q) = (h : ZMod q) * (↑(u⁻¹) * (N : ZMod q)) := by rw [hv]
        _ = ((h : ZMod q) * ↑(u⁻¹)) * (N : ZMod q) := by ring
        _ = 1 * (N : ZMod q) := by rw [h2]
        _ = (N : ZMod q) := one_mul _

private lemma coprime_of_mul_modEq (q h N v : ℕ) (hN : N.Coprime q)
    (hmod : h * v ≡ N [MOD q]) : v.Coprime q := by
  rw [Nat.Coprime]
  have hdvd_v : Nat.gcd v q ∣ v := Nat.gcd_dvd_left v q
  have hdvd_q : Nat.gcd v q ∣ q := Nat.gcd_dvd_right v q
  have hdvd_hv : Nat.gcd v q ∣ h * v := dvd_mul_of_dvd_right hdvd_v h
  have hdvd_N : Nat.gcd v q ∣ N := (hmod.dvd_iff hdvd_q).mp hdvd_hv
  exact Nat.eq_one_of_dvd_one (hN ▸ Nat.dvd_gcd hdvd_N hdvd_q)

private lemma coprime_left_of_mul_modEq (q h N v : ℕ) (hN : N.Coprime q)
    (hmod : h * v ≡ N [MOD q]) : h.Coprime q :=
  coprime_of_mul_modEq q v N h hN (by rwa [mul_comm])

private lemma cancel_modEq_of_coprime (q c a b : ℕ) (hc : c.Coprime q)
    (hmod : a * c ≡ b * c [MOD q]) : a ≡ b [MOD q] := by
  have h1 : (a : ZMod q) * (c : ZMod q) = (b : ZMod q) * (c : ZMod q) := by
    have := (ZMod.natCast_eq_natCast_iff (a * c) (b * c) q).mpr hmod
    simpa [Nat.cast_mul] using this
  have hunit : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hc
  have h2 : (a : ZMod q) = (b : ZMod q) := hunit.mul_right_cancel h1
  exact (ZMod.natCast_eq_natCast_iff a b q).mp h2

private lemma crt_general (D E a b : ℕ) (hD : 0 < D) (hE : 0 < E)
    (hab : a ≡ b [MOD Nat.gcd D E]) :
    ∃ v₀ : ℕ, ∀ v : ℕ, (v ≡ a [MOD D] ∧ v ≡ b [MOD E]) ↔ v ≡ v₀ [MOD Nat.lcm D E] := by
  set d := Nat.gcd D E
  set M := Nat.lcm D E
  have hM : 0 < M := Nat.lcm_pos hD hE
  have hdvd_ab : (d : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
    rw [← Int.modEq_iff_dvd]
    exact (Int.natCast_modEq_iff.mpr hab)
  obtain ⟨k, hk⟩ := hdvd_ab
  have hbez : (d : ℤ) = (D : ℤ) * D.gcdA E + (E : ℤ) * D.gcdB E := Int.gcd_eq_gcd_ab D E
  let z : ℤ := (a : ℤ) + (D : ℤ) * D.gcdA E * k
  have hzD : (D : ℤ) ∣ z - (a : ℤ) := ⟨D.gcdA E * k, by simp only [z]; ring⟩
  have hzE : (E : ℤ) ∣ z - (b : ℤ) := ⟨-(D.gcdB E * k), by
    have h1 : (b : ℤ) = (a : ℤ) + (d : ℤ) * k := by linarith
    simp only [z]
    rw [h1, hbez]
    ring⟩
  have hMpos : (0 : ℤ) < M := Nat.cast_pos.mpr hM
  have hrem_nn : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z hMpos.ne'
  let v₀ : ℕ := (z % (M : ℤ)).toNat
  have hv₀_cast : (v₀ : ℤ) = z % (M : ℤ) := Int.toNat_of_nonneg hrem_nn
  have hv₀z : (M : ℤ) ∣ (v₀ : ℤ) - z := by
    rw [hv₀_cast]
    refine ⟨-(z / (M : ℤ)), ?_⟩
    have := Int.mul_ediv_add_emod z (M : ℤ)
    linarith
  have hv₀D : v₀ ≡ a [MOD D] := by
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    have hDM : (D : ℤ) ∣ M := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left D E)
    have h1 : (D : ℤ) ∣ (v₀ : ℤ) - z := hDM.trans hv₀z
    have h2 : (D : ℤ) ∣ (a : ℤ) - z := by simpa using hzD.neg_right
    have : (a : ℤ) - (v₀ : ℤ) = ((a : ℤ) - z) - ((v₀ : ℤ) - z) := by ring
    rw [this]
    exact dvd_sub h2 h1
  have hv₀E : v₀ ≡ b [MOD E] := by
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    have hEM : (E : ℤ) ∣ M := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right D E)
    have h1 : (E : ℤ) ∣ (v₀ : ℤ) - z := hEM.trans hv₀z
    have h2 : (E : ℤ) ∣ (b : ℤ) - z := by simpa using hzE.neg_right
    have : (b : ℤ) - (v₀ : ℤ) = ((b : ℤ) - z) - ((v₀ : ℤ) - z) := by ring
    rw [this]
    exact dvd_sub h2 h1
  refine ⟨v₀, fun v => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hD' : (D : ℤ) ∣ (v₀ : ℤ) - (v : ℤ) := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (h1.trans hv₀D.symm))
    have hE' : (E : ℤ) ∣ (v₀ : ℤ) - (v : ℤ) := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (h2.trans hv₀E.symm))
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    have hDnat : D ∣ ((v₀ : ℤ) - (v : ℤ)).natAbs := by
      exact Int.natCast_dvd.mp hD'
    have hEnat : E ∣ ((v₀ : ℤ) - (v : ℤ)).natAbs := by
      exact Int.natCast_dvd.mp hE'
    exact Int.natCast_dvd.mpr (Nat.lcm_dvd hDnat hEnat)
  · intro hvM
    constructor
    · exact (hvM.of_dvd (Nat.dvd_lcm_left D E)).trans hv₀D
    · exact (hvM.of_dvd (Nat.dvd_lcm_right D E)).trans hv₀E

private lemma card_Ico_add_modEq (q r x : ℕ) (hq : 0 < q) :
    ((Finset.Ico x (x + q)).filter (fun v => v ≡ r [MOD q])).card = 1 := by
  let t : ℕ := (r + q - x % q) % q
  have ht_lt : t < q := Nat.mod_lt _ hq
  let w : ℕ := x + t
  have hmem_w : w ∈ (Finset.Ico x (x + q)).filter (fun v => v ≡ r [MOD q]) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Nat.le_add_right x t, Nat.add_lt_add_left ht_lt x⟩, ?_⟩
    change (x + t) % q = r % q
    have hxlt : x % q < q := Nat.mod_lt x hq
    have h1 : (x + t) % q = (x % q + t) % q := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt ht_lt]
    rw [h1]
    simp only [t, Nat.add_mod_mod]
    have h2 : x % q + (r + q - x % q) = r + q := by omega
    rw [h2, Nat.add_mod_right]
  have hsub : (Finset.Ico x (x + q)).filter (fun v => v ≡ r [MOD q]) = {w} := by
    ext v
    simp only [Finset.mem_singleton]
    constructor
    · intro hv
      rw [Finset.mem_filter, Finset.mem_Ico] at hv
      have hvw : v ≡ w [MOD q] := hv.2.trans (Finset.mem_filter.mp hmem_w).2.symm
      have hwl : x ≤ w ∧ w < x + q := Finset.mem_Ico.mp (Finset.mem_filter.mp hmem_w).1
      have hdiv : (q : ℤ) ∣ (w : ℤ) - (v : ℤ) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hvw)
      obtain ⟨k, hk⟩ := hdiv
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (q : ℤ) * k ≤ -(q : ℤ) := by nlinarith
          omega
        · have : (q : ℤ) ≤ (q : ℤ) * k := by nlinarith
          omega
      rw [hk0, mul_zero] at hk
      omega
    · rintro rfl; exact hmem_w
  rw [hsub, Finset.card_singleton]

private lemma card_Ico_modEq_mul (q r x k : ℕ) (hq : 0 < q) :
    ((Finset.Ico x (x + q * k)).filter (fun v => v ≡ r [MOD q])).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : x + q * (k + 1) = (x + q * k) + q := by ring
    rw [heq]
    have hdisj : Disjoint (Finset.Ico x (x + q * k))
        (Finset.Ico (x + q * k) (x + q * k + q)) :=
      Finset.Ico_disjoint_Ico_consecutive x (x + q * k) (x + q * k + q)
    rw [← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right x (q * k))
      (Nat.le_add_right (x + q * k) q), Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, card_Ico_add_modEq q r (x + q * k) hq]

private lemma card_Ico_modEq_dvd (q r x y : ℕ) (hq : 0 < q) (hxy : x ≤ y) (hdvd : q ∣ y - x) :
    (((Finset.Ico x y).filter (fun v => v ≡ r [MOD q])).card : ℝ) =
      ((y - x : ℕ) : ℝ) / (q : ℝ) := by
  obtain ⟨k, hk⟩ := hdvd
  have hy : y = x + q * k := by omega
  rw [hy, card_Ico_modEq_mul q r x k hq]
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hdiff : (x + q * k - x : ℕ) = q * k := by omega
  rw [hdiff]
  push_cast
  field_simp [hqpos.ne']

private lemma abs_card_Ico_modEq_sub (q r x y : ℕ) (hq : 0 < q) (hxy : x ≤ y) :
    |(((Finset.Ico x y).filter (fun v => v ≡ r [MOD q])).card : ℝ) -
      ((y - x : ℕ) : ℝ) / (q : ℝ)| ≤ 1 := by
  set k := (y - x) / q
  set s := (y - x) % q
  have hdiv : q * k + s = y - x := Nat.div_add_mod (y - x) q
  have hs_lt : s < q := Nat.mod_lt (y - x) hq
  have hy : y = x + q * k + s := by omega
  have hdisj : Disjoint (Finset.Ico x (x + q * k)) (Finset.Ico (x + q * k) y) :=
    Finset.Ico_disjoint_Ico_consecutive x (x + q * k) y
  have hcard_eq :
      ((Finset.Ico x y).filter (fun v => v ≡ r [MOD q])).card =
      k + ((Finset.Ico (x + q * k) y).filter (fun v => v ≡ r [MOD q])).card := by
    rw [← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right x (q * k)) (by linarith [hy] : x + q * k ≤ y),
      Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      card_Ico_modEq_mul q r x k hq]
  have htail_le : ((Finset.Ico (x + q * k) y).filter (fun v => v ≡ r [MOD q])).card ≤ 1 := by
    calc ((Finset.Ico (x + q * k) y).filter (fun v => v ≡ r [MOD q])).card
        ≤ ((Finset.Ico (x + q * k) (x + q * k + q)).filter (fun v => v ≡ r [MOD q])).card :=
          Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.Ico_subset_Ico_right (by omega)))
      _ = 1 := card_Ico_add_modEq q r (x + q * k) hq
  set t := ((Finset.Ico (x + q * k) y).filter (fun v => v ≡ r [MOD q])).card
  rw [hcard_eq]
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hdiff : ((y - x : ℕ) : ℝ) / (q : ℝ) = (k : ℝ) + (s : ℝ) / (q : ℝ) := by
    rw [← hdiv]
    push_cast
    field_simp [hqpos.ne']
  rw [hdiff]
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast htail_le
  have hs0 : (0 : ℝ) ≤ (s : ℝ) / q := by positivity
  have hs1 : (s : ℝ) / q ≤ 1 := by
    rw [div_le_one hqpos]
    exact_mod_cast hs_lt.le
  rw [Nat.cast_add, abs_le]
  constructor <;> linarith

private lemma coprime_indicator_expand (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (v : ℕ) :
    (if ∀ p ∈ S, ¬ p ∣ v then (1 : ℝ) else 0) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ v then (1 : ℝ) else 0) := by
  have hlhs : (if ∀ p ∈ S, ¬ p ∣ v then (1 : ℝ) else 0) =
      ∏ p ∈ S, (1 + (-(if p ∣ v then (1 : ℝ) else 0))) := by
    by_cases h : ∀ p ∈ S, ¬ p ∣ v
    · rw [ite_eq_left h]
      symm
      refine Finset.prod_eq_one fun p hp => ?_
      simp [h p hp]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨p, hp, hpdvd⟩ := h
      symm
      refine Finset.prod_eq_zero hp ?_
      simp [hpdvd]
  rw [hlhs, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => hS p (Finset.mem_powerset.mp hT hp)
  have hneg : ∏ p ∈ T, (-(if p ∣ v then (1 : ℝ) else 0)) =
      (-1 : ℝ) ^ T.card * ∏ p ∈ T, (if p ∣ v then (1 : ℝ) else 0) := by
    rw [Finset.prod_neg]
  rw [hneg]
  congr 1
  by_cases h : ∀ p ∈ T, p ∣ v
  · rw [ite_eq_left ((prod_primes_dvd_iff T hT_prime v).mpr h)]
    refine Finset.prod_eq_one fun p hp => by simp [h p hp]
  · rw [ite_eq_right (fun hdvd => h ((prod_primes_dvd_iff T hT_prime v).mp hdvd))]
    push Not at h
    obtain ⟨p, hp, hndvd⟩ := h
    refine Finset.prod_eq_zero hp ?_
    simp [hndvd]

private lemma sum_Ico_modEq_coprime_core (D E v₀ x y : ℕ)
    (hD : 0 < D) (hE : 0 < E) (hv₀ : v₀.Coprime D) (hxy : x ≤ y) :
    let S := E.primeFactors \ D.primeFactors
    let main := ((y - x : ℕ) : ℝ) / (D : ℝ) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹)
    |∑ v ∈ Finset.Ico x y, (if v ≡ v₀ [MOD D] ∧ v.Coprime E then (1 : ℝ) else 0) - main| ≤
      (E.divisors.card : ℝ) ∧
    (Nat.lcm D E ∣ y - x →
      ∑ v ∈ Finset.Ico x y, (if v ≡ v₀ [MOD D] ∧ v.Coprime E then (1 : ℝ) else 0) = main) := by
  classical
  intro S main
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  have hcop_iff : ∀ v : ℕ, v ≡ v₀ [MOD D] → (v.Coprime E ↔ ∀ p ∈ S, ¬ p ∣ v) := by
    intro v hv
    constructor
    · intro hvc p hp hpdvd
      have hpE : p ∣ E := Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      have hpp : p.Prime := hS_prime p hp
      exact hpp.not_dvd_one (hvc ▸ Nat.dvd_gcd hpdvd hpE)
    · intro hno
      by_contra hnc
      obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd hnc
      have hpv : p ∣ v := hpdvd.trans (Nat.gcd_dvd_left v E)
      have hpE : p ∣ E := hpdvd.trans (Nat.gcd_dvd_right v E)
      by_cases hpD : p ∈ D.primeFactors
      · have hpDdvd : p ∣ D := Nat.dvd_of_mem_primeFactors hpD
        have hpv₀ : p ∣ v₀ := (hv.dvd_iff hpDdvd).mp hpv
        exact hpp.not_dvd_one (hv₀ ▸ Nat.dvd_gcd hpv₀ hpDdvd)
      · exact hno p (Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpE, hE.ne'⟩, hpD⟩) hpv
  have hsum_expand :
      ∑ v ∈ Finset.Ico x y, (if v ≡ v₀ [MOD D] ∧ v.Coprime E then (1 : ℝ) else 0) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
        (((Finset.Ico x y).filter (fun v => v ≡ v₀ [MOD D] ∧ (∏ p ∈ T, p) ∣ v)).card : ℝ) := by
    have h1 : ∀ v : ℕ, (if v ≡ v₀ [MOD D] ∧ v.Coprime E then (1 : ℝ) else 0) =
        ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
          (if v ≡ v₀ [MOD D] ∧ (∏ p ∈ T, p) ∣ v then (1 : ℝ) else 0) := by
      intro v
      by_cases hv : v ≡ v₀ [MOD D]
      · simp only [hv, true_and, hcop_iff v hv]
        exact coprime_indicator_expand S hS_prime v
      · simp [hv]
    calc ∑ v ∈ Finset.Ico x y, (if v ≡ v₀ [MOD D] ∧ v.Coprime E then (1 : ℝ) else 0)
        = ∑ v ∈ Finset.Ico x y, ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
            (if v ≡ v₀ [MOD D] ∧ (∏ p ∈ T, p) ∣ v then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun v _ => h1 v
      _ = ∑ T ∈ S.powerset, ∑ v ∈ Finset.Ico x y, (-1 : ℝ) ^ T.card *
            (if v ≡ v₀ [MOD D] ∧ (∏ p ∈ T, p) ∣ v then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
            (((Finset.Ico x y).filter (fun v => v ≡ v₀ [MOD D] ∧ (∏ p ∈ T, p) ∣ v)).card : ℝ) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          simp
  have hmain_expand : main = ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
      (((y - x : ℕ) : ℝ) / ((D * ∏ p ∈ T, p : ℕ) : ℝ)) := by
    have h1 : ∏ p ∈ S, (1 - (p : ℝ)⁻¹) =
        ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (∏ p ∈ T, (p : ℝ))⁻¹ := by
      calc ∏ p ∈ S, (1 - (p : ℝ)⁻¹)
          = ∏ p ∈ S, (1 + (-(p : ℝ)⁻¹)) := by
              refine Finset.prod_congr rfl fun p _ => by ring
        _ = ∑ T ∈ S.powerset, ∏ p ∈ T, (-(p : ℝ)⁻¹) := Finset.prod_one_add _
        _ = ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (∏ p ∈ T, (p : ℝ))⁻¹ := by
              refine Finset.sum_congr rfl fun T _ => ?_
              rw [Finset.prod_neg, Finset.prod_inv_distrib]
    change ((y - x : ℕ) : ℝ) / (D : ℝ) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) = _
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hT_info : ∀ T ∈ S.powerset,
      let g := ∏ p ∈ T, p
      0 < g ∧ g.Coprime D ∧ g ∣ E ∧
      ∃ r : ℕ, ∀ v : ℕ, (v ≡ v₀ [MOD D] ∧ g ∣ v) ↔ v ≡ r [MOD D * g] := by
    intro T hT
    set g := ∏ p ∈ T, p
    have hsub : T ⊆ S := Finset.mem_powerset.mp hT
    have hg_pos : 0 < g := Finset.prod_pos fun p hp => (hS_prime p (hsub hp)).pos
    have hg_cop : g.Coprime D := by
      have haux : ∀ (u : Finset ℕ), (∀ p ∈ u, p.Coprime D) → (∏ p ∈ u, p).Coprime D := by
        intro u
        induction u using Finset.induction_on with
        | empty => intro _; exact Nat.coprime_one_left D
        | @insert p u' hp ih =>
          intro hu
          rw [Finset.prod_insert hp]
          exact (hu p (Finset.mem_insert_self p u')).mul_left
            (ih fun q hq => hu q (Finset.mem_insert_of_mem hq))
      refine haux T fun p hp => ?_
      have hpS := hsub hp
      have hpp : p.Prime := hS_prime p hpS
      have hpD : p ∉ D.primeFactors := (Finset.mem_sdiff.mp hpS).2
      refine hpp.coprime_iff_not_dvd.mpr fun hpdvd => ?_
      exact hpD (Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, hD.ne'⟩)
    have hg_dvd_E : g ∣ E :=
      (Finset.prod_dvd_prod_of_subset T E.primeFactors id
        (hsub.trans Finset.sdiff_subset)).trans (Nat.prod_primeFactors_dvd E)
    have hlcm_eq : Nat.lcm D g = D * g := by
      rw [Nat.lcm, hg_cop.symm.gcd_eq_one, Nat.div_one]
    have hmod_g : v₀ ≡ 0 [MOD Nat.gcd D g] := by
      rw [hg_cop.symm.gcd_eq_one]
      exact Nat.modEq_one
    obtain ⟨r, hr⟩ := crt_general D g v₀ 0 hD hg_pos hmod_g
    rw [hlcm_eq] at hr
    refine ⟨hg_pos, hg_cop, hg_dvd_E, r, fun v => ?_⟩
    rw [← hr v]
    simp [Nat.modEq_zero_iff_dvd]
  constructor
  · rw [hsum_expand, hmain_expand, ← Finset.sum_sub_distrib]
    calc |∑ T ∈ S.powerset, ((-1 : ℝ) ^ T.card *
              (((Finset.Ico x y).filter (fun v => v ≡ v₀ [MOD D] ∧ (∏ p ∈ T, p) ∣ v)).card : ℝ) -
            (-1 : ℝ) ^ T.card * (((y - x : ℕ) : ℝ) / ((D * ∏ p ∈ T, p : ℕ) : ℝ)))|
        ≤ ∑ T ∈ S.powerset, |(-1 : ℝ) ^ T.card *
              (((Finset.Ico x y).filter (fun v => v ≡ v₀ [MOD D] ∧ (∏ p ∈ T, p) ∣ v)).card : ℝ) -
            (-1 : ℝ) ^ T.card * (((y - x : ℕ) : ℝ) / ((D * ∏ p ∈ T, p : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ S.powerset, (1 : ℝ) := by
          refine Finset.sum_le_sum fun T hT => ?_
          obtain ⟨hg_pos, _, _, r, hr⟩ := hT_info T hT
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hfilter : (Finset.Ico x y).filter (fun v => v ≡ v₀ [MOD D] ∧ (∏ p ∈ T, p) ∣ v) =
              (Finset.Ico x y).filter (fun v => v ≡ r [MOD D * ∏ p ∈ T, p]) :=
            Finset.filter_congr fun v _ => hr v
          rw [hfilter]
          exact abs_card_Ico_modEq_sub (D * ∏ p ∈ T, p) r x y (Nat.mul_pos hD hg_pos) hxy
      _ = (S.powerset.card : ℝ) := by simp
      _ ≤ (E.primeFactors.powerset.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.powerset_mono.mpr Finset.sdiff_subset)
      _ ≤ (E.divisors.card : ℝ) := by
          exact_mod_cast powerset_primeFactors_card_le_divisors E hE.ne'
  · intro hMdvd
    rw [hsum_expand, hmain_expand]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨hg_pos, hg_cop, hg_dvd_E, r, hr⟩ := hT_info T hT
    congr 1
    have hfilter : (Finset.Ico x y).filter (fun v => v ≡ v₀ [MOD D] ∧ (∏ p ∈ T, p) ∣ v) =
        (Finset.Ico x y).filter (fun v => v ≡ r [MOD D * ∏ p ∈ T, p]) :=
      Finset.filter_congr fun v _ => hr v
    rw [hfilter]
    have hDg_dvd_M : D * ∏ p ∈ T, p ∣ Nat.lcm D E :=
      hg_cop.symm.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left D E)
        (hg_dvd_E.trans (Nat.dvd_lcm_right D E))
    exact card_Ico_modEq_dvd (D * ∏ p ∈ T, p) r x y (Nat.mul_pos hD hg_pos) hxy
      (hDg_dvd_M.trans hMdvd)

private lemma abel_sum_identity (W : ℕ → ℂ) (f : ℕ → ℝ) (n : ℕ) :
    ∀ a : ℕ,
      ∑ v ∈ Finset.Ico a (a + n), W v * (f v : ℂ) =
      W a * ((∑ v ∈ Finset.Ico a (a + n), f v : ℝ) : ℂ) +
      ∑ v ∈ Finset.Ico a (a + n),
        (W (v + 1) - W v) * ((∑ u ∈ Finset.Ico (v + 1) (a + n), f u : ℝ) : ℂ) := by
  induction n with
  | zero => intro a; simp
  | succ n ih =>
    intro a
    set b := a + (n + 1)
    have hba : a + 1 + n = b := by omega
    have hlt : a < b := by omega
    have hsplitL : ∑ v ∈ Finset.Ico a b, W v * (f v : ℂ) =
        W a * (f a : ℂ) + ∑ v ∈ Finset.Ico (a + 1) b, W v * (f v : ℂ) := by
      exact Finset.sum_eq_sum_Ico_succ_bot hlt _
    have hsplitP : (∑ v ∈ Finset.Ico a b, f v) = f a + ∑ v ∈ Finset.Ico (a + 1) b, f v := by
      exact (Finset.sum_eq_sum_Ico_succ_bot hlt f)
    have hsplitR : ∑ v ∈ Finset.Ico a b,
        (W (v + 1) - W v) * ((∑ u ∈ Finset.Ico (v + 1) b, f u : ℝ) : ℂ) =
        (W (a + 1) - W a) * ((∑ u ∈ Finset.Ico (a + 1) b, f u : ℝ) : ℂ) +
        ∑ v ∈ Finset.Ico (a + 1) b,
          (W (v + 1) - W v) * ((∑ u ∈ Finset.Ico (v + 1) b, f u : ℝ) : ℂ) :=
      Finset.sum_eq_sum_Ico_succ_bot hlt _
    have hih : ∑ v ∈ Finset.Ico (a + 1) b, W v * (f v : ℂ) =
        W (a + 1) * ((∑ v ∈ Finset.Ico (a + 1) b, f v : ℝ) : ℂ) +
        ∑ v ∈ Finset.Ico (a + 1) b,
          (W (v + 1) - W v) * ((∑ u ∈ Finset.Ico (v + 1) b, f u : ℝ) : ℂ) := by
      simpa [hba] using ih (a + 1)
    rw [hsplitL, hih, hsplitR, hsplitP]
    push_cast
    ring

private lemma abel_summation_bound (a b : ℕ) (W : ℕ → ℂ) (f : ℕ → ℝ) (K : ℝ)
    (hab : a ≤ b) (_hK : 0 ≤ K)
    (hbound : ∀ x y : ℕ, x ≤ y → |∑ v ∈ Finset.Ico x y, f v| ≤ K) :
    ‖∑ v ∈ Finset.Ico a b, W v * (f v : ℂ)‖ ≤
      (‖W a‖ + ∑ v ∈ Finset.Ico a b, ‖W (v + 1) - W v‖) * K := by
  have hbeq : b = a + (b - a) := by omega
  have hid := abel_sum_identity W f (b - a) a
  rw [← hbeq] at hid
  rw [hid]
  calc ‖W a * ((∑ v ∈ Finset.Ico a b, f v : ℝ) : ℂ) +
          ∑ v ∈ Finset.Ico a b,
            (W (v + 1) - W v) * ((∑ u ∈ Finset.Ico (v + 1) b, f u : ℝ) : ℂ)‖
      ≤ ‖W a * ((∑ v ∈ Finset.Ico a b, f v : ℝ) : ℂ)‖ +
        ‖∑ v ∈ Finset.Ico a b,
          (W (v + 1) - W v) * ((∑ u ∈ Finset.Ico (v + 1) b, f u : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ ‖W a‖ * ‖((∑ v ∈ Finset.Ico a b, f v : ℝ) : ℂ)‖ +
        ∑ v ∈ Finset.Ico a b,
          ‖(W (v + 1) - W v) * ((∑ u ∈ Finset.Ico (v + 1) b, f u : ℝ) : ℂ)‖ :=
        by linarith [(Complex.norm_mul (W a) ((∑ v ∈ Finset.Ico a b, f v : ℝ) : ℂ)).le,
          norm_sum_le (Finset.Ico a b) fun v =>
            (W (v + 1) - W v) * ((∑ u ∈ Finset.Ico (v + 1) b, f u : ℝ) : ℂ)]
    _ = ‖W a‖ * |∑ v ∈ Finset.Ico a b, f v| +
        ∑ v ∈ Finset.Ico a b, ‖W (v + 1) - W v‖ * |∑ u ∈ Finset.Ico (v + 1) b, f u| := by
        simp [Complex.norm_mul, Complex.norm_real]
    _ ≤ ‖W a‖ * K + ∑ v ∈ Finset.Ico a b, ‖W (v + 1) - W v‖ * K := by
        have h1 : ‖W a‖ * |∑ v ∈ Finset.Ico a b, f v| ≤ ‖W a‖ * K :=
          mul_le_mul_of_nonneg_left (hbound a b hab) (norm_nonneg _)
        have h2 : ∑ v ∈ Finset.Ico a b, ‖W (v + 1) - W v‖ * |∑ u ∈ Finset.Ico (v + 1) b, f u| ≤
            ∑ v ∈ Finset.Ico a b, ‖W (v + 1) - W v‖ * K :=
          Finset.sum_le_sum fun v hv =>
            mul_le_mul_of_nonneg_left (hbound (v + 1) b (Finset.mem_Ico.mp hv).2) (norm_nonneg _)
        linarith
    _ = (‖W a‖ + ∑ v ∈ Finset.Ico a b, ‖W (v + 1) - W v‖) * K := by
        rw [← Finset.sum_mul, add_mul]

end RoughCenteredUnitCovarianceHelpers

theorem Conjectures.Goldbach.RoughCenteredUnitCovarianceAtOverlappingModuli : (by
  classical
  exact
    ∀ D E N u w : ℕ, 0 < D → 0 < E →
    N.Coprime D → N.Coprime E → u.Coprime D → w.Coprime E →
    let d := Nat.gcd D E
    let M := Nat.lcm D E
    let I := fun q h v : ℕ => if h * v ≡ N [MOD q] then (1 : ℝ) else 0
    let J := fun q v : ℕ => if v.Coprime q then 1 / (q.totient : ℝ) else 0
    let C := fun v : ℕ => (I D u v - J D v) * (I E w v - J E v)
    let c := 1 / ((M : ℝ) * (d.totient : ℝ))
    (∑ v ∈ Finset.range M, C v) =
        (if u ≡ w [MOD d] then (1 : ℝ) else 0) - 1 / (d.totient : ℝ) ∧
    ∀ (a b : ℕ) (W : ℕ → ℂ), a ≤ b →
    let S := Finset.Ico a b
    let V := ‖W a‖ + ∑ v ∈ S, ‖W (v+1) - W v‖
    ‖∑ v ∈ S, W v * ((C v - I D u v * I E w v + c : ℝ) : ℂ)‖ ≤
      V * ((D.divisors.card : ℝ) / D.totient + (E.divisors.card : ℝ) / E.totient +
        (M.divisors.card : ℝ) / ((D.totient : ℝ) * E.totient))) := by
  classical
  intro D E N u w hD hE hND hNE huD hwE
  intro d M I J C c
  have hd : 0 < d := Nat.gcd_pos_of_pos_left E hD
  have hM : 0 < M := Nat.lcm_pos hD hE
  have hφD_pos : (0 : ℝ) < D.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hD)
  have hφE_pos : (0 : ℝ) < E.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hE)
  have hφd_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  have hφM_pos : (0 : ℝ) < M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hE_pos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hDM : (D : ℝ) * (E : ℝ) = (d : ℝ) * (M : ℝ) := by
    exact_mod_cast (Nat.gcd_mul_lcm D E).symm
  have hφ_eq : (D.totient : ℝ) * (E.totient : ℝ) = (M.totient : ℝ) * (d.totient : ℝ) :=
    RoughCenteredUnitCovarianceHelpers.totient_mul_totient_eq D E hD hE
  obtain ⟨v₁, hv₁_sol, hv₁_iff⟩ :=
    RoughCenteredUnitCovarianceHelpers.solve_mul_modEq D u N hD huD
  obtain ⟨v₂, hv₂_sol, hv₂_iff⟩ :=
    RoughCenteredUnitCovarianceHelpers.solve_mul_modEq E w N hE hwE
  have hv₁_cop : v₁.Coprime D :=
    RoughCenteredUnitCovarianceHelpers.coprime_of_mul_modEq D u N v₁ hND hv₁_sol
  have hv₂_cop : v₂.Coprime E :=
    RoughCenteredUnitCovarianceHelpers.coprime_of_mul_modEq E w N v₂ hNE hv₂_sol
  -- Identities for the three pieces
  have hmean₁' : ∀ x y : ℕ,
      (((y - x : ℕ) : ℝ) / (D : ℝ) *
        ∏ p ∈ E.primeFactors \ D.primeFactors, (1 - (p : ℝ)⁻¹)) / (E.totient : ℝ) =
      ((y - x : ℕ) : ℝ) * c := by
    intro x y
    rw [RoughCenteredUnitCovarianceHelpers.prod_sdiff_primeFactors D E hD hE]
    simp only [c]
    field_simp [hD_pos.ne', hE_pos.ne', hd_pos.ne', hM_pos.ne', hφE_pos.ne', hφd_pos.ne']
    rw [show ((y - x : ℕ) : ℝ) * (D : ℝ) * (E : ℝ) =
        ((y - x : ℕ) : ℝ) * ((D : ℝ) * (E : ℝ)) by ring, hDM]
    ring
  have hmean₂' : ∀ x y : ℕ,
      (((y - x : ℕ) : ℝ) / (E : ℝ) *
        ∏ p ∈ D.primeFactors \ E.primeFactors, (1 - (p : ℝ)⁻¹)) / (D.totient : ℝ) =
      ((y - x : ℕ) : ℝ) * c := by
    intro x y
    rw [RoughCenteredUnitCovarianceHelpers.prod_sdiff_primeFactors E D hE hD, Nat.gcd_comm E D]
    simp only [c]
    field_simp [hD_pos.ne', hE_pos.ne', hd_pos.ne', hM_pos.ne', hφD_pos.ne', hφd_pos.ne']
    rw [show ((y - x : ℕ) : ℝ) * (E : ℝ) * (D : ℝ) =
        ((y - x : ℕ) : ℝ) * ((D : ℝ) * (E : ℝ)) by ring, hDM]
    ring
  have hmean₃' : ∀ x y : ℕ,
      (((y - x : ℕ) : ℝ) / (1 : ℝ) *
        ∏ p ∈ M.primeFactors \ (1 : ℕ).primeFactors, (1 - (p : ℝ)⁻¹)) /
        ((D.totient : ℝ) * (E.totient : ℝ)) =
      ((y - x : ℕ) : ℝ) * c := by
    intro x y
    rw [Nat.primeFactors_one, Finset.sdiff_empty,
      RoughCenteredUnitCovarianceHelpers.prod_one_sub_primeFactors M hM, hφ_eq]
    simp only [c]
    field_simp [hM_pos.ne', hφM_pos.ne', hφd_pos.ne']
  -- Pointwise expressions for the three terms
  have hp₁ : ∀ v : ℕ, I D u v * J E v =
      (if v ≡ v₁ [MOD D] ∧ v.Coprime E then (1 : ℝ) else 0) / (E.totient : ℝ) := by
    intro v
    simp only [I, J, hv₁_iff v]
    split_ifs <;> simp_all
  have hp₂ : ∀ v : ℕ, I E w v * J D v =
      (if v ≡ v₂ [MOD E] ∧ v.Coprime D then (1 : ℝ) else 0) / (D.totient : ℝ) := by
    intro v
    simp only [I, J, hv₂_iff v]
    split_ifs <;> simp_all
  have hcopM : ∀ v : ℕ, (v.Coprime D ∧ v.Coprime E) ↔ v.Coprime M := by
    intro v
    constructor
    · rintro ⟨h1, h2⟩
      exact (h1.mul_right h2).coprime_dvd_right (Nat.lcm_dvd_mul D E)
    · intro h
      exact ⟨h.coprime_dvd_right (Nat.dvd_lcm_left D E),
             h.coprime_dvd_right (Nat.dvd_lcm_right D E)⟩
  have hp₃ : ∀ v : ℕ, J D v * J E v =
      (if v ≡ 0 [MOD 1] ∧ v.Coprime M then (1 : ℝ) else 0) /
        ((D.totient : ℝ) * (E.totient : ℝ)) := by
    intro v
    simp only [J, Nat.modEq_one, true_and, ← hcopM v]
    by_cases h1 : v.Coprime D <;> by_cases h2 : v.Coprime E
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]; field_simp [hφD_pos.ne', hφE_pos.ne']
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]; ring
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 h.1)]; ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h1 h.1)]; ring
  constructor
  -- PART 1: Period sum over Finset.range M
  · have hrange : Finset.range M = Finset.Ico 0 M := (Nat.Ico_zero_eq_range M).symm
    rw [hrange]
    have hC_expand : ∑ v ∈ Finset.Ico 0 M, C v =
        (∑ v ∈ Finset.Ico 0 M, I D u v * I E w v) -
        (∑ v ∈ Finset.Ico 0 M, I D u v * J E v) -
        (∑ v ∈ Finset.Ico 0 M, I E w v * J D v) +
        (∑ v ∈ Finset.Ico 0 M, J D v * J E v) := by
      have h : ∀ v, C v = I D u v * I E w v - I D u v * J E v -
          I E w v * J D v + J D v * J E v := fun v => by simp only [C]; ring
      simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hS1 : ∑ v ∈ Finset.Ico 0 M, I D u v * J E v = 1 / (d.totient : ℝ) := by
      simp_rw [hp₁]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      have hcore := (RoughCenteredUnitCovarianceHelpers.sum_Ico_modEq_coprime_core
        D E v₁ 0 M hD hE hv₁_cop (Nat.zero_le M)).2 (by rw [Nat.sub_zero])
      rw [hcore, hmean₁' 0 M]
      simp only [Nat.sub_zero, c]
      field_simp [hM_pos.ne', hφd_pos.ne']
    have hS2 : ∑ v ∈ Finset.Ico 0 M, I E w v * J D v = 1 / (d.totient : ℝ) := by
      simp_rw [hp₂]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      have hcore := (RoughCenteredUnitCovarianceHelpers.sum_Ico_modEq_coprime_core
        E D v₂ 0 M hE hD hv₂_cop (Nat.zero_le M)).2 (by rw [Nat.sub_zero, Nat.lcm_comm])
      rw [hcore, hmean₂' 0 M]
      simp only [Nat.sub_zero, c]
      field_simp [hM_pos.ne', hφd_pos.ne']
    have hS3 : ∑ v ∈ Finset.Ico 0 M, J D v * J E v = 1 / (d.totient : ℝ) := by
      simp_rw [hp₃]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      have hcore := (RoughCenteredUnitCovarianceHelpers.sum_Ico_modEq_coprime_core
        1 M 0 0 M (by omega) hM (by simp) (Nat.zero_le M)).2 (by simp [Nat.lcm_one_left])
      rw [hcore, Nat.cast_one, hmean₃' 0 M]
      simp only [Nat.sub_zero, c]
      field_simp [hM_pos.ne', hφd_pos.ne']
    have hS0 : ∑ v ∈ Finset.Ico 0 M, I D u v * I E w v =
        if u ≡ w [MOD d] then (1 : ℝ) else 0 := by
      have hterm : ∀ v : ℕ, I D u v * I E w v =
          if v ≡ v₁ [MOD D] ∧ v ≡ v₂ [MOD E] then (1 : ℝ) else 0 := by
        intro v
        simp only [I, hv₁_iff v, hv₂_iff v]
        by_cases h1 : v ≡ v₁ [MOD D] <;> by_cases h2 : v ≡ v₂ [MOD E] <;> simp [h1, h2]
      simp_rw [hterm]
      have hcompat : v₁ ≡ v₂ [MOD d] ↔ u ≡ w [MOD d] := by
        have h1 : u * v₁ ≡ N [MOD d] := hv₁_sol.of_dvd (Nat.gcd_dvd_left D E)
        have h2 : w * v₂ ≡ N [MOD d] := hv₂_sol.of_dvd (Nat.gcd_dvd_right D E)
        have hNd : N.Coprime d := hND.coprime_dvd_right (Nat.gcd_dvd_left D E)
        have hv₁d : v₁.Coprime d :=
          RoughCenteredUnitCovarianceHelpers.coprime_of_mul_modEq d u N v₁ hNd h1
        have hud : u.Coprime d :=
          RoughCenteredUnitCovarianceHelpers.coprime_left_of_mul_modEq d u N v₁ hNd h1
        constructor
        · intro hv
          have hmod : u * v₁ ≡ w * v₁ [MOD d] :=
            h1.trans (h2.symm.trans (Nat.ModEq.mul_left w hv.symm))
          exact RoughCenteredUnitCovarianceHelpers.cancel_modEq_of_coprime d v₁ u w hv₁d hmod
        · intro huw
          have hmod : v₁ * u ≡ v₂ * u [MOD d] := by
            have h1' : u * v₁ ≡ u * v₂ [MOD d] :=
              h1.trans (h2.symm.trans (Nat.ModEq.mul_right v₂ huw.symm))
            simpa [mul_comm] using h1'
          exact RoughCenteredUnitCovarianceHelpers.cancel_modEq_of_coprime d u v₁ v₂ hud hmod
      by_cases huw : u ≡ w [MOD d]
      · rw [ite_eq_left huw]
        have hv12 : v₁ ≡ v₂ [MOD d] := hcompat.mpr huw
        obtain ⟨r, hr⟩ := RoughCenteredUnitCovarianceHelpers.crt_general D E v₁ v₂ hD hE hv12
        simp_rw [hr]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        have hcard := RoughCenteredUnitCovarianceHelpers.card_Ico_add_modEq M r 0 hM
        simp only [zero_add] at hcard
        exact_mod_cast hcard
      · rw [ite_eq_right huw]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [ite_eq_right]
        rintro ⟨hv1, hv2⟩
        apply huw
        exact hcompat.mp ((hv1.of_dvd (Nat.gcd_dvd_left D E)).symm.trans
          (hv2.of_dvd (Nat.gcd_dvd_right D E)))
    rw [hC_expand, hS0, hS1, hS2, hS3]
    ring
  -- PART 2: Weighted interval bound via Abel summation
  · intro a b W hab S V
    let f₁ : ℕ → ℝ := fun v => I D u v * J E v - c
    let f₂ : ℕ → ℝ := fun v => I E w v * J D v - c
    let f₃ : ℕ → ℝ := fun v => J D v * J E v - c
    let f : ℕ → ℝ := fun v => -f₁ v - f₂ v + f₃ v
    have hf_eq : ∀ v : ℕ, C v - I D u v * I E w v + c = f v := by
      intro v; simp only [C, f, f₁, f₂, f₃]; ring
    simp_rw [hf_eq]
    have hb₁ : ∀ x y : ℕ, x ≤ y →
        |∑ v ∈ Finset.Ico x y, f₁ v| ≤ (E.divisors.card : ℝ) / (E.totient : ℝ) := by
      intro x y hxy
      have hsum : ∑ v ∈ Finset.Ico x y, f₁ v =
          ((∑ v ∈ Finset.Ico x y, (if v ≡ v₁ [MOD D] ∧ v.Coprime E then (1 : ℝ) else 0)) -
           ((y - x : ℕ) : ℝ) / (D : ℝ) *
             ∏ p ∈ E.primeFactors \ D.primeFactors, (1 - (p : ℝ)⁻¹)) / (E.totient : ℝ) := by
        simp only [f₁, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hp₁]
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
        rw [sub_div, hmean₁' x y]
      rw [hsum, abs_div, abs_of_pos hφE_pos]
      exact div_le_div_of_nonneg_right
        (RoughCenteredUnitCovarianceHelpers.sum_Ico_modEq_coprime_core D E v₁ x y hD hE hv₁_cop hxy).1
        hφE_pos.le
    have hb₂ : ∀ x y : ℕ, x ≤ y →
        |∑ v ∈ Finset.Ico x y, f₂ v| ≤ (D.divisors.card : ℝ) / (D.totient : ℝ) := by
      intro x y hxy
      have hsum : ∑ v ∈ Finset.Ico x y, f₂ v =
          ((∑ v ∈ Finset.Ico x y, (if v ≡ v₂ [MOD E] ∧ v.Coprime D then (1 : ℝ) else 0)) -
           ((y - x : ℕ) : ℝ) / (E : ℝ) *
             ∏ p ∈ D.primeFactors \ E.primeFactors, (1 - (p : ℝ)⁻¹)) / (D.totient : ℝ) := by
        simp only [f₂, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hp₂]
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
        rw [sub_div, hmean₂' x y]
      rw [hsum, abs_div, abs_of_pos hφD_pos]
      exact div_le_div_of_nonneg_right
        (RoughCenteredUnitCovarianceHelpers.sum_Ico_modEq_coprime_core E D v₂ x y hE hD hv₂_cop hxy).1
        hφD_pos.le
    have hb₃ : ∀ x y : ℕ, x ≤ y →
        |∑ v ∈ Finset.Ico x y, f₃ v| ≤
          (M.divisors.card : ℝ) / ((D.totient : ℝ) * (E.totient : ℝ)) := by
      intro x y hxy
      have hsum : ∑ v ∈ Finset.Ico x y, f₃ v =
          ((∑ v ∈ Finset.Ico x y, (if v ≡ 0 [MOD 1] ∧ v.Coprime M then (1 : ℝ) else 0)) -
           ((y - x : ℕ) : ℝ) / (1 : ℝ) *
             ∏ p ∈ M.primeFactors \ (1 : ℕ).primeFactors, (1 - (p : ℝ)⁻¹)) /
            ((D.totient : ℝ) * (E.totient : ℝ)) := by
        simp only [f₃, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hp₃]
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
        rw [sub_div, hmean₃' x y]
      rw [hsum, abs_div, abs_of_pos (mul_pos hφD_pos hφE_pos)]
      refine div_le_div_of_nonneg_right ?_ (mul_pos hφD_pos hφE_pos).le
      simpa only [Nat.cast_one] using
        (RoughCenteredUnitCovarianceHelpers.sum_Ico_modEq_coprime_core 1 M 0 x y (by omega) hM
          (by simp) hxy).1
    set K : ℝ := (D.divisors.card : ℝ) / D.totient + (E.divisors.card : ℝ) / E.totient +
      (M.divisors.card : ℝ) / ((D.totient : ℝ) * E.totient)
    have hK_nn : 0 ≤ K :=
      by
        linarith [div_nonneg (Nat.cast_nonneg D.divisors.card) hφD_pos.le,
          div_nonneg (Nat.cast_nonneg E.divisors.card) hφE_pos.le,
          div_nonneg (Nat.cast_nonneg M.divisors.card) (mul_pos hφD_pos hφE_pos).le]
    have hbound : ∀ x y : ℕ, x ≤ y → |∑ v ∈ Finset.Ico x y, f v| ≤ K := by
      intro x y hxy
      have hsplit : ∑ v ∈ Finset.Ico x y, f v =
          -(∑ v ∈ Finset.Ico x y, f₁ v) - (∑ v ∈ Finset.Ico x y, f₂ v) +
          (∑ v ∈ Finset.Ico x y, f₃ v) := by
        simp only [f, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rw [hsplit]
      have h1 := hb₁ x y hxy
      have h2 := hb₂ x y hxy
      have h3 := hb₃ x y hxy
      have htri1 := abs_add_le (-(∑ v ∈ Finset.Ico x y, f₁ v) - ∑ v ∈ Finset.Ico x y, f₂ v)
        (∑ v ∈ Finset.Ico x y, f₃ v)
      have htri2 := abs_sub (-(∑ v ∈ Finset.Ico x y, f₁ v)) (∑ v ∈ Finset.Ico x y, f₂ v)
      rw [abs_neg] at htri2
      linarith
    exact RoughCenteredUnitCovarianceHelpers.abel_summation_bound a b W f K hab hK_nn hbound
