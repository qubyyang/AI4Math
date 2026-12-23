import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExplorepGReciprocalHeight : (by
  classical
  exact ∀ N : ℕ, 16 ≤ N → Even N →
    let V := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N ∧ ¬ p ∣ N)
    let f := fun p : ℕ => Nat.minFac (N - p)
    ∀ p ∈ V, ∀ q ∈ V, f p = q → f q = p → ∃ k : ℕ, 0 < k ∧ N = p + q + 2 * k * p * q) := by
  classical
  intro N hN hEven V f p hp q hq hfp hfq
  simp only [V, Finset.mem_filter, Finset.mem_range] at hp hq
  obtain ⟨_, hp_prime, hp_sq, hp_ndvd⟩ := hp
  obtain ⟨_, hq_prime, hq_sq, hq_ndvd⟩ := hq
  have h2dvdN : 2 ∣ N := even_iff_two_dvd.mp hEven
  have hp_ne2 : p ≠ 2 := fun h => hp_ndvd (h ▸ h2dvdN)
  have hq_ne2 : q ≠ 2 := fun h => hq_ndvd (h ▸ h2dvdN)
  have hp_odd : p % 2 = 1 := by have := hp_prime.eq_two_or_odd; omega
  have hq_odd : q % 2 = 1 := by have := hq_prime.eq_two_or_odd; omega
  have hp_ltN : p < N := by nlinarith [hp_prime.two_le]
  have hq_ltN : q < N := by nlinarith [hq_prime.two_le]
  have hq_dvd_Np : q ∣ N - p := by have := Nat.minFac_dvd (N - p); change f p ∣ N - p at this; rwa [hfp] at this
  have hp_dvd_Nq : p ∣ N - q := by have := Nat.minFac_dvd (N - q); change f q ∣ N - q at this; rwa [hfq] at this
  have hne : p ≠ q := by
    intro heq; subst heq
    have hdN : p ∣ N := by
      have := Nat.dvd_add hq_dvd_Np (dvd_refl p)
      rwa [Nat.sub_add_cancel hp_ltN.le] at this
    exact hp_ndvd hdN
  have hpq_ltN : p + q < N := by
    nlinarith [hp_prime.two_le, hq_prime.two_le]
  have hp_dvd : p ∣ N - (p + q) := by
    have := Nat.dvd_sub hp_dvd_Nq (dvd_refl p)
    have heq : N - q - p = N - (p + q) := by omega
    rwa [heq] at this
  have hq_dvd : q ∣ N - (p + q) := by
    have := Nat.dvd_sub hq_dvd_Np (dvd_refl q)
    have heq : N - p - q = N - (p + q) := by omega
    rwa [heq] at this
  have h2_dvd : 2 ∣ N - (p + q) := by omega
  have hcop_pq : Nat.Coprime p q := (hp_prime.coprime_iff_not_dvd).mpr fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hd)
  have hcop_2p : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
  have hcop_2q : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
  have hcop_2_pq : Nat.Coprime 2 (p * q) := hcop_2p.mul_right hcop_2q
  have hpq_dvd : p * q ∣ N - (p + q) := hcop_pq.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have h2pq_dvd : 2 * (p * q) ∣ N - (p + q) := hcop_2_pq.mul_dvd_of_dvd_of_dvd h2_dvd hpq_dvd
  obtain ⟨k, hk⟩ := h2pq_dvd
  have hk_pos : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    simp at hk
    omega
  exact ⟨k, hk_pos, by rw [Nat.sub_eq_iff_eq_add hpq_ltN.le] at hk; linarith [hk]⟩
