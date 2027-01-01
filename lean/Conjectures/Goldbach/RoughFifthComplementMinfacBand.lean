import Mathlib

theorem Conjectures.Goldbach.RoughFifthComplementMinfacBand : (∀ N p : ℕ,
  Even N → 243 ≤ N → Nat.Prime p → N < 3 * p → 3 * p < 2 * N →
  1 < N - p → N < (N - p).minFac ^ 5 →
  Odd p ∧ Odd (N - p) ∧ 3 ≤ p ∧ p < N ∧ N - p < N ∧
  N < 3 * (N - p) ∧ 3 * (N - p) < 2 * N ∧ p + (N - p) = N ∧
  Nat.Prime (N - p).minFac ∧ 5 ≤ (N - p).minFac ∧
  (N - p).minFac ∣ N - p ∧ (N - p).minFac ≤ N - p ∧
  ¬ 2 ∣ N - p ∧ ¬ 3 ∣ N - p ∧ ¬ 3 ∣ p ∧
  Nat.Coprime p 3 ∧ Nat.Coprime (N - p) 3 ∧ Nat.Coprime (N - p) 2 ∧
  (Nat.Coprime p (N - p) ∨ N = 2 * p) ∧
  (¬ p ∣ N - p ∨ N = 2 * p) ∧
  ((N - p).minFac ≠ p ∨ N = 2 * p) ∧
  p % 2 = 1 ∧ (N - p) % 2 = 1 ∧ p % 3 ≠ 0 ∧ (N - p) % 3 ≠ 0) := by
  intro N p hEven hN hp hLower hUpper hOne hPow
  let m := N - p
  change 1 < m at hOne
  change N < m.minFac ^ 5 at hPow
  have hpN : p < N := by omega
  have hsum : p + m = N := by
    dsimp [m]
    omega
  have hpLarge : 3 < p := by omega
  have hmN : m < N := by omega
  have hmLower : N < 3 * m := by omega
  have hmUpper : 3 * m < 2 * N := by omega
  have hf : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
  have hfd : m.minFac ∣ m := Nat.minFac_dvd m
  have hfle : m.minFac ≤ m := Nat.le_of_dvd (by omega) hfd
  have hfLarge : 5 ≤ m.minFac := by
    by_contra h
    have hs : m.minFac ≤ 3 ∨ m.minFac = 4 := by omega
    rcases hs with hs | hs
    · have hb : m.minFac ^ 5 ≤ (3 : ℕ) ^ 5 := by gcongr
      norm_num at hb
      omega
    · rw [hs] at hf
      norm_num at hf
  have hm2 : ¬ 2 ∣ m := by
    intro hd
    have hb : m.minFac ≤ 2 := by
      apply Nat.minFac_le_of_dvd <;> first | assumption | omega
    omega
  have hm3 : ¬ 3 ∣ m := by
    intro hd
    have hb : m.minFac ≤ 3 := by
      apply Nat.minFac_le_of_dvd <;> first | assumption | omega
    omega
  have hp2 : ¬ 2 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hp3 : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hpMod2 : p % 2 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hp2
    omega
  have hmMod2 : m % 2 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hm2
    omega
  have hpOdd : Odd p := ⟨p / 2, by omega⟩
  have hmOdd : Odd m := ⟨m / 2, by omega⟩
  have hpMod3 : p % 3 ≠ 0 := by
    simpa only [Nat.dvd_iff_mod_eq_zero] using hp3
  have hmMod3 : m % 3 ≠ 0 := by
    simpa only [Nat.dvd_iff_mod_eq_zero] using hm3
  have prime3 : Nat.Prime 3 := by norm_num
  have prime2 : Nat.Prime 2 := by norm_num
  have hcp3 : Nat.Coprime p 3 :=
    ((Nat.coprime_or_dvd_of_prime prime3 p).resolve_right hp3).symm
  have hcm3 : Nat.Coprime m 3 :=
    ((Nat.coprime_or_dvd_of_prime prime3 m).resolve_right hm3).symm
  have hcm2 : Nat.Coprime m 2 :=
    ((Nat.coprime_or_dvd_of_prime prime2 m).resolve_right hm2).symm
  have hcenter : p ∣ m → N = 2 * p := by
    rintro ⟨k, hk⟩
    have hmSmall : m < 2 * p := by omega
    have hkPos : k ≠ 0 := by
      intro hz
      simp [hz] at hk
      omega
    have hkLt : k < 2 := by
      by_contra hn
      have hb : p * 2 ≤ p * k := Nat.mul_le_mul_left p (by omega)
      omega
    have hkOne : k = 1 := by omega
    rw [hkOne, Nat.mul_one] at hk
    omega
  have hc : Nat.Coprime p m ∨ N = 2 * p :=
    (Nat.coprime_or_dvd_of_prime hp m).imp id hcenter
  have hd : ¬ p ∣ m ∨ N = 2 * p := by
    by_cases h : p ∣ m
    · exact Or.inr (hcenter h)
    · exact Or.inl h
  have hne : m.minFac ≠ p ∨ N = 2 * p := by
    by_cases h : m.minFac = p
    · exact Or.inr (hcenter (h ▸ hfd))
    · exact Or.inl h
  exact ⟨hpOdd, hmOdd, by omega, hpN, hmN, hmLower, hmUpper, hsum,
    hf, hfLarge, hfd, hfle, hm2, hm3, hp3, hcp3, hcm3, hcm2, hc, hd,
    hne, hpMod2, hmMod2, hpMod3, hmMod3⟩
