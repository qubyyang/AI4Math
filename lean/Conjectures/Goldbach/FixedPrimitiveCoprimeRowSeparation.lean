import Mathlib

theorem Conjectures.Goldbach.FixedPrimitiveCoprimeRowSeparation : (∀ Y N m r : ℕ,
  3 ≤ Y → Y ≤ m → m ≤ 2 * Y → Y ≤ r → r ≤ 2 * Y →
  Even N → 2 * Y ^ 2 ≤ N → N ≤ 8 * Y ^ 2 →
  Nat.Coprime m r → Nat.Coprime (m * r) N →
  Nat.Coprime m N ∧ Nat.Coprime r N ∧ Nat.Coprime r m ∧
  Nat.Coprime N m ∧ Nat.Coprime N r ∧ m ≠ r ∧
  2 * Y ≤ m + r ∧ m + r ≤ 4 * Y ∧
  Y ^ 2 ≤ m * r ∧ m * r ≤ 4 * Y ^ 2 ∧ m * r ≤ 2 * N ∧
  3 ≤ m ∧ 3 ≤ r ∧ 0 < m * r ∧
  (∀ l : ℕ, Nat.Prime l → l ∣ r → ¬ l ∣ m ∧ ¬ l ∣ N ∧ l ≤ r) ∧
  (∀ l : ℕ, Nat.Prime l → l ∣ m → ¬ l ∣ r ∧ ¬ l ∣ N ∧ l ≤ m)) := by
  intro Y N m r hY hmlo hmhi hrlo hrhi _ hNlo _ hmr hprod
  have hm3 : 3 ≤ m := hY.trans hmlo
  have hr3 : 3 ≤ r := hY.trans hrlo
  have hmpos : 0 < m := by omega
  have hrpos : 0 < r := by omega
  have hmd : m ∣ m * r := ⟨r, rfl⟩
  have hrd : r ∣ m * r := ⟨m, Nat.mul_comm m r⟩
  have coprime_of_factor (a : ℕ) (ha : a ∣ m * r) : Nat.Coprime a N := by
    change Nat.gcd a N = 1
    apply Nat.dvd_one.mp
    have hd : Nat.gcd a N ∣ Nat.gcd (m * r) N :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left a N).trans ha) (Nat.gcd_dvd_right a N)
    change Nat.gcd (m * r) N = 1 at hprod
    rwa [hprod] at hd
  have hmN : Nat.Coprime m N := coprime_of_factor m hmd
  have hrN : Nat.Coprime r N := coprime_of_factor r hrd
  have hne : m ≠ r := by
    intro he
    have hg : Nat.gcd m r = 1 := hmr
    rw [← he, Nat.gcd_self] at hg
    omega
  have hlo : Y ^ 2 ≤ m * r := by
    rw [pow_two]
    exact Nat.mul_le_mul hmlo hrlo
  have hhi : m * r ≤ 4 * Y ^ 2 := by
    calc
      m * r ≤ (2 * Y) * (2 * Y) := Nat.mul_le_mul hmhi hrhi
      _ = 4 * Y ^ 2 := by ring
  have hbound : m * r ≤ 2 * N := by omega
  have no_common_prime (a b l : ℕ) (hab : Nat.Coprime a b)
      (hl : Nat.Prime l) (hla : l ∣ a) : ¬ l ∣ b := by
    intro hlb
    have hd : l ∣ Nat.gcd a b := Nat.dvd_gcd hla hlb
    change Nat.gcd a b = 1 at hab
    rw [hab] at hd
    have he : l = 1 := Nat.dvd_one.mp hd
    exact hl.ne_one he
  refine ⟨hmN, hrN, hmr.symm, hmN.symm, hrN.symm, hne, ?_, ?_,
    hlo, hhi, hbound, hm3, hr3, Nat.mul_pos hmpos hrpos, ?_, ?_⟩
  · omega
  · omega
  · intro l hl hd
    exact ⟨no_common_prime r m l hmr.symm hl hd, no_common_prime r N l hrN hl hd,
      Nat.le_of_dvd hrpos hd⟩
  · intro l hl hd
    exact ⟨no_common_prime m r l hmr hl hd, no_common_prime m N l hmN hl hd,
      Nat.le_of_dvd hmpos hd⟩
