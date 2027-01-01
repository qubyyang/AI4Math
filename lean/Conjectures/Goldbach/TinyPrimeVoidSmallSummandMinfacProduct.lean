import Mathlib

theorem Conjectures.Goldbach.TinyPrimeVoidSmallSummandMinfacProduct : (∀ N p Y : ℕ,
  Even N → 16 ≤ N → p ≤ Y → Nat.Prime p → Nat.Prime (N - p) →
  3 ≤ p → p < N - p →
  Odd p ∧ Odd (N - p) ∧ 3 ≤ N - p ∧ p < N ∧ N - p < N ∧
  2 * p < N ∧ p + (N - p) = N ∧ p ≠ N - p ∧
  Nat.Coprime p (N - p) ∧ ¬ p ∣ N - p ∧ ¬ (N - p) ∣ p ∧
  Odd (p * (N - p)) ∧ (p * (N - p)).minFac = p ∧
  p % 2 = 1 ∧ (N - p) % 2 = 1 ∧ (p * (N - p)) % 2 = 1 ∧
  p ≤ Y ∧ p < Y + 1) := by
  intro N p Y _ _ hpY hp hq hp3 hpq
  generalize hqeq : N - p = q at *
  have hq3 : 3 ≤ q := by omega
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hpmod : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.even_sub_one hp2
    omega
  have hqmod : q % 2 = 1 := by
    obtain ⟨k, hk⟩ := hq.even_sub_one hq2
    omega
  have hop : Odd p := by
    refine ⟨p / 2, ?_⟩
    omega
  have hoq : Odd q := by
    refine ⟨q / 2, ?_⟩
    omega
  have hpdq : ¬ p ∣ q := by
    intro hd
    rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega
  have hqdp : ¬ q ∣ p := by
    intro hd
    have := Nat.le_of_dvd (show 0 < p by omega) hd
    omega
  have hc : Nat.Coprime p q :=
    (Nat.coprime_or_dvd_of_prime hp q).resolve_right hpdq
  have hprodmod : (p * q) % 2 = 1 := by
    rw [Nat.mul_mod, hpmod, hqmod]
  have hoprod : Odd (p * q) := by
    refine ⟨p * q / 2, ?_⟩
    omega
  have hprod : p * q ≠ 1 := by
    have h := Nat.mul_le_mul_right q hp3
    omega
  have hmprime : Nat.Prime (p * q).minFac := Nat.minFac_prime hprod
  have hmle : (p * q).minFac ≤ p := by
    apply Nat.minFac_le_of_dvd
    all_goals first | exact ⟨q, rfl⟩ | omega
  have hmin : (p * q).minFac = p := by
    by_contra hne
    have hmp : ¬ (p * q).minFac ∣ p := by
      intro hd
      exact ((Nat.dvd_prime hp).mp hd).elim hmprime.ne_one hne
    have hmq : ¬ (p * q).minFac ∣ q := by
      intro hd
      rcases (Nat.dvd_prime hq).mp hd with h | h
      · exact hmprime.ne_one h
      · omega
    exact hmprime.not_dvd_mul hmp hmq (Nat.minFac_dvd (p * q))
  exact ⟨hop, hoq, hq3, by omega, by omega, by omega, by omega, by omega,
    hc, hpdq, hqdp, hoprod, hmin, hpmod, hqmod, hprodmod, hpY, by omega⟩
