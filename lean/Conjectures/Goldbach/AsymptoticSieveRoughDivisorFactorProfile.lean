import Mathlib

theorem Conjectures.Goldbach.AsymptoticSieveRoughDivisorFactorProfile : (∀ N : ℕ,
  177147 ≤ N → Even N →
  (∀ l : ℕ, Nat.Prime l → Odd l → l ∣ N → N / 3 < l ^ 10) →
  59049 ≤ N / 3 ∧ N / 3 < N ∧ 3 * (N / 3) ≤ N ∧ N < 3 * (N / 3) + 3 ∧
  ¬ 3 ∣ N ∧ Nat.Coprime N 3 ∧ (N % 6 = 2 ∨ N % 6 = 4) ∧ N % 2 = 0 ∧
  Nat.Prime N.minFac ∧ N.minFac = 2 ∧ N.minFac ∣ N ∧
  1 ≤ N.primeFactorsList.length ∧
  2 ^ N.primeFactorsList.length ≤ N ∧
  N.primeFactorsList.prod = N ∧
  (∀ l : ℕ, l ∈ N.primeFactorsList →
    Nat.Prime l ∧ l ∣ N ∧ l ≤ N ∧
    (l = 2 ∨ (5 ≤ l ∧ Odd l ∧ l ≠ 3 ∧ N / 3 < l ^ 10))) ∧
  (∀ q : ℕ, Nat.Prime q → q ∣ N →
    q = 2 ∨ (5 ≤ q ∧ Odd q ∧ q ≠ 3 ∧ N / 3 < q ^ 10 ∧ q ≤ N ∧
      Nat.Coprime q 2)) ∧
  (∀ l : ℕ, Nat.Prime l → Odd l → l ∣ N → l ≠ 3)) := by
  intro N hN heven hrough
  have hpos : 0 < N := by omega
  have hne : N ≠ 0 := by omega
  have hneone : N ≠ 1 := by omega
  have hlow : 59049 ≤ N / 3 := by omega
  have hp₂ : Nat.Prime 2 := by decide
  have hp₃ : Nat.Prime 3 := by decide
  have ho₃ : Odd (3 : ℕ) := ⟨1, by decide⟩
  have hno₃ : ¬ 3 ∣ N := by
    intro hd
    have h := hrough 3 hp₃ ho₃ hd
    norm_num at h
    omega
  have hc₃ : Nat.Coprime N 3 := by
    rcases Nat.coprime_or_dvd_of_prime hp₃ N with h | h
    · exact h.symm
    · exact (hno₃ h).elim
  have hmod₂ : N % 2 = 0 := by
    obtain ⟨k, hk⟩ := heven
    omega
  have hd₂ : 2 ∣ N := Nat.dvd_iff_mod_eq_zero.mpr hmod₂
  have hmod₃ : N % 3 ≠ 0 := by
    intro h
    exact hno₃ (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hmod₆ : N % 6 = 2 ∨ N % 6 = 4 := by omega
  have hminprime : Nat.Prime N.minFac := by
    first | exact Nat.minFac_prime hneone | exact?
  have hmindvd : N.minFac ∣ N := by
    first | exact Nat.minFac_dvd N | exact?
  have hmineq : N.minFac = 2 := by
    have hle : N.minFac ≤ 2 := by
      first
      | exact Nat.minFac_le_of_dvd (by decide : 2 ≤ (2 : ℕ)) hd₂
      | exact Nat.minFac_le_of_dvd (by decide : 0 < (2 : ℕ)) hd₂
      | exact?
    have hlo := hminprime.two_le
    omega
  have hprod : N.primeFactorsList.prod = N := by
    first | exact Nat.prod_primeFactorsList hne | exact?
  have hmem (l : ℕ) (hl : l ∈ N.primeFactorsList) : Nat.Prime l ∧ l ∣ N := by
    first
    | exact (Nat.mem_primeFactorsList hne).mp hl
    | exact ⟨Nat.prime_of_mem_primeFactorsList hl, Nat.dvd_of_mem_primeFactorsList hl⟩
    | constructor <;> exact?
  have hlength : 1 ≤ N.primeFactorsList.length := by
    cases hlist : N.primeFactorsList with
    | nil => simp [hlist] at hprod; omega
    | cons a L => simp
  have hprodLower (L : List ℕ) (hL : ∀ a ∈ L, 2 ≤ a) :
      2 ^ L.length ≤ L.prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha : 2 ≤ a := hL a (by simp)
      have ht : 2 ^ L.length ≤ L.prod :=
        ih (fun b hb => hL b (List.mem_cons_of_mem a hb))
      simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul ha ht
  have hpow : 2 ^ N.primeFactorsList.length ≤ N :=
    (hprodLower _ (fun l hl => (hmem l hl).1.two_le)).trans_eq hprod
  have hprofile (q : ℕ) (hq : Nat.Prime q) (hd : q ∣ N) :
      q = 2 ∨ (5 ≤ q ∧ Odd q ∧ q ≠ 3 ∧ N / 3 < q ^ 10 ∧ q ≤ N ∧
        Nat.Coprime q 2) := by
    by_cases htwo : q = 2
    · exact Or.inl htwo
    right
    have hnd : ¬ 2 ∣ q := by
      intro h
      rcases (Nat.dvd_prime hq).mp h with h | h
      · omega
      · exact htwo h.symm
    have hm : q % 2 ≠ 0 := by
      intro h
      exact hnd (Nat.dvd_iff_mod_eq_zero.mpr h)
    have ho : Odd q := ⟨q / 2, by omega⟩
    have hn₃ : q ≠ 3 := by
      intro h
      subst q
      exact hno₃ hd
    have hn₂ := hq.two_le
    have hc : Nat.Coprime q 2 := by
      rcases Nat.coprime_or_dvd_of_prime hp₂ q with h | h
      · exact h.symm
      · exact (hnd h).elim
    exact ⟨by omega, ho, hn₃, hrough q hq ho hd, Nat.le_of_dvd hpos hd, hc⟩
  refine ⟨hlow, by omega, by omega, by omega, hno₃, hc₃, hmod₆, hmod₂,
    hminprime, hmineq, hmindvd, hlength, hpow, hprod, ?_, hprofile, ?_⟩
  · intro l hl
    obtain ⟨hp, hd⟩ := hmem l hl
    refine ⟨hp, hd, Nat.le_of_dvd hpos hd, ?_⟩
    rcases hprofile l hp hd with h | ⟨ha, ho, hn, hr, _, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨ha, ho, hn, hr⟩
  · intro l _ _ hd h
    subst l
    exact hno₃ hd
