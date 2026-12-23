import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExplorepGFactorExit : (by
  classical
  exact ∀ N : ℕ, 16 ≤ N → Even N →
    let V := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N ∧ ¬ p ∣ N)
    let f := fun p : ℕ => Nat.minFac (N - p)
    ∀ p ∈ V, (f p ∉ V ↔ Nat.Prime (N - p))) := by
  classical
  intro N hN _hEven V f p hp
  simp only [V, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨hpN, hp_prime, hp_sq, hp_ndvd⟩ := hp
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hp_ltN : p < N := by nlinarith
  have hNp_ge2 : 2 ≤ N - p := by
    have : 2 * p ≤ p ^ 2 := by nlinarith
    omega
  constructor
  · intro hnot
    by_contra hnp
    apply hnot
    have hq_prime : (N - p).minFac.Prime := Nat.minFac_prime (by omega)
    have hq_sq : (N - p).minFac ^ 2 ≤ N - p := Nat.minFac_sq_le_self (by omega) hnp
    have hq_dvd_Np : (N - p).minFac ∣ N - p := Nat.minFac_dvd (N - p)
    have hq_leN : (N - p).minFac < N + 1 := by
      have hq_ge2 : 2 ≤ (N - p).minFac := hq_prime.two_le
      have hle : (N - p).minFac ≤ (N - p).minFac ^ 2 := by nlinarith
      omega
    have hq_ndvd : ¬ (N - p).minFac ∣ N := by
      intro hdN
      have hdp : (N - p).minFac ∣ p := by
        have := Nat.dvd_sub hdN hq_dvd_Np
        rwa [Nat.sub_sub_self hp_ltN.le] at this
      have heq : (N - p).minFac = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hdp
      exact hp_ndvd (heq ▸ hdN)
    simp only [V, f, Finset.mem_filter, Finset.mem_range]
    exact ⟨hq_leN, hq_prime, by omega, hq_ndvd⟩
  · intro hprime hmem
    simp only [V, f, Finset.mem_filter, Finset.mem_range] at hmem
    have heq : (N - p).minFac = N - p := hprime.minFac_eq
    have hsq : (N - p) ^ 2 ≤ N := by simpa [heq] using hmem.2.2.1
    by_cases hhalf : N ≤ 2 * p
    · have : N ^ 2 ≤ 4 * p ^ 2 := by nlinarith
      nlinarith
    · have : N ≤ 2 * (N - p) := by omega
      have : N ^ 2 ≤ 4 * (N - p) ^ 2 := by nlinarith
      nlinarith
