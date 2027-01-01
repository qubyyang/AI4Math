import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.RationalDistanceSquare.SparseSplit : (by
  classical
  exact ∀ p q a b g u v : ℕ, Nat.Prime p → Nat.Prime q → p < q → 0 < a → 0 < b →
    Odd g → ¬ 3 ∣ g → ¬ 5 ∣ g → 0 < u → u < v → 2 * v < 5 * u → Nat.Coprime u v →
    (let f := if 2 ∣ p ^ a * q ^ b then 2 else 1
     p ^ a * q ^ b = f * g * u * v) →
    ∃ i j : ℕ, i ≤ a ∧ j ≤ b ∧
      (p < 7 → i = a - (if p = 2 then 1 else 0)) ∧ (q < 7 → j = b) ∧
      ((u = p ^ i ∧ v = q ^ j) ∨ (u = q ^ j ∧ v = p ^ i)) ∧
      (7 ≤ p → g = p ^ (a - i) * q ^ (b - j))) := by
  classical
  intro p q a b g u v hp hq hpq ha _ hg hg3 hg5 hu huv hratio hcop h
  change p ^ a * q ^ b = (if 2 ∣ p ^ a * q ^ b then 2 else 1) * g * u * v at h
  have hp2 := hp.two_le
  let A := a - (if p = 2 then 1 else 0)
  have hprod : p ^ A * q ^ b = g * u * v := by
    by_cases hpEq : p = 2
    · have hd : 2 ∣ p ^ a * q ^ b := by
        rw [hpEq]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (ne_of_gt ha)) _
      rw [if_pos hd] at h
      have hAplus : A + 1 = a := by
        dsimp only [A]
        rw [if_pos hpEq]
        omega
      have hfactor : p ^ a = 2 * p ^ A := by
        rw [← hAplus, pow_succ, hpEq, mul_comm]
      apply mul_left_cancel₀ (show (2 : ℕ) ≠ 0 by decide)
      calc
        2 * (p ^ A * q ^ b) = p ^ a * q ^ b := by simp only [hfactor, mul_assoc]
        _ = 2 * g * u * v := h
        _ = 2 * (g * u * v) := by ac_rfl
    · have hqEq : q ≠ 2 := by omega
      have hd : ¬ 2 ∣ p ^ a * q ^ b := by
        intro hd
        rcases Nat.prime_two.dvd_mul.mp hd with hd | hd
        · exact hpEq (Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp hd).symm
        · exact hqEq (Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hq hd).symm
      simpa only [A, if_neg hpEq, if_neg hd, Nat.sub_zero, one_mul] using h
  have huD : u ∣ p ^ A * q ^ b := by
    rw [hprod]
    exact dvd_mul_of_dvd_left (dvd_mul_left u g) v
  have hvD : v ∣ p ^ A * q ^ b := by
    rw [hprod]
    exact dvd_mul_left v (g * u)
  have pureP {x : ℕ} (hx : x ∣ p ^ A * q ^ b) (hn : ¬ q ∣ x) :
      ∃ i ≤ A, x = p ^ i :=
    (Nat.dvd_prime_pow hp).mp ((hq.coprime_pow_of_not_dvd hn).dvd_of_dvd_mul_right hx)
  have pureQ {x : ℕ} (hx : x ∣ p ^ A * q ^ b) (hn : ¬ p ∣ x) :
      ∃ j ≤ b, x = q ^ j :=
    (Nat.dvd_prime_pow hq).mp ((hp.coprime_pow_of_not_dvd hn).dvd_of_dvd_mul_left hx)
  have choosePrime {x : ℕ} (hx : x ∣ p ^ A * q ^ b) (hx1 : x ≠ 1) :
      p ∣ x ∨ q ∣ x := by
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hx1
    rcases hr.dvd_mul.mp (hrd.trans hx) with hd | hd
    · exact Or.inl ((Nat.prime_eq_prime_of_dvd_pow hr hp hd) ▸ hrd)
    · exact Or.inr ((Nat.prime_eq_prime_of_dvd_pow hr hq hd) ▸ hrd)
  have disjoint {r : ℕ} (hr : Nat.Prime r) (hru : r ∣ u) (hrv : r ∣ v) : False :=
    Nat.not_coprime_of_dvd_of_dvd hr.one_lt hru hrv hcop
  obtain ⟨i, j, hi, hj, hshape⟩ : ∃ i j : ℕ, i ≤ A ∧ j ≤ b ∧
      ((u = p ^ i ∧ v = q ^ j) ∨ (u = q ^ j ∧ v = p ^ i)) := by
    by_cases hu1 : u = 1
    · have hv2 : v = 2 := by omega
      have hqv : ¬ q ∣ v := by
        intro hd
        have hle := Nat.le_of_dvd (show 0 < v by omega) hd
        omega
      obtain ⟨i, hi, hvi⟩ := pureP hvD hqv
      exact ⟨i, 0, hi, Nat.zero_le _, Or.inr ⟨by simpa only [pow_zero] using hu1, hvi⟩⟩
    · have hv1 : v ≠ 1 := by omega
      rcases choosePrime huD hu1 with hpu | hqu <;> rcases choosePrime hvD hv1 with hpv | hqv
      · exact (disjoint hp hpu hpv).elim
      · obtain ⟨i, hi, hui⟩ := pureP huD (fun hd => disjoint hq hd hqv)
        obtain ⟨j, hj, hvj⟩ := pureQ hvD (fun hd => disjoint hp hpu hd)
        exact ⟨i, j, hi, hj, Or.inl ⟨hui, hvj⟩⟩
      · obtain ⟨i, hi, hvi⟩ := pureP hvD (fun hd => disjoint hq hqu hd)
        obtain ⟨j, hj, huj⟩ := pureQ huD (fun hd => disjoint hp hd hpv)
        exact ⟨i, j, hi, hj, Or.inr ⟨huj, hvi⟩⟩
      · exact (disjoint hq hqu hqv).elim
  have huvPow : u * v = p ^ i * q ^ j := by
    rcases hshape with ⟨hui, hvj⟩ | ⟨huj, hvi⟩
    · rw [hui, hvj]
    · rw [huj, hvi, mul_comm]
  have hpSplit : p ^ A = p ^ i * p ^ (A - i) := by
    rw [← pow_add, show i + (A - i) = A by omega]
  have hqSplit : q ^ b = q ^ j * q ^ (b - j) := by
    rw [← pow_add, show j + (b - j) = b by omega]
  have hrest : p ^ (A - i) * q ^ (b - j) = g := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i hp.ne_zero) (pow_ne_zero j hq.ne_zero))
    calc
      (p ^ i * q ^ j) * (p ^ (A - i) * q ^ (b - j)) =
          (p ^ i * p ^ (A - i)) * (q ^ j * q ^ (b - j)) := by ac_rfl
      _ = p ^ A * q ^ b := by rw [← hpSplit, ← hqSplit]
      _ = g * u * v := hprod
      _ = (p ^ i * q ^ j) * g := by rw [← huvPow]; ac_rfl
  have small {r : ℕ} (hr : Nat.Prime r) (hr7 : r < 7) : ¬ r ∣ g := by
    have hr2 := hr.two_le
    have hcases : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact hg.not_two_dvd_nat
    · exact hg3
    · exact ((by decide : ¬ Nat.Prime 4) hr).elim
    · exact hg5
    · exact ((by decide : ¬ Nat.Prime 6) hr).elim
  have full {r m n : ℕ} (hn : n ≤ m) (hrg : ¬ r ∣ g) (hd : r ^ (m - n) ∣ g) :
      n = m := by
    by_contra hne
    exact hrg ((dvd_pow_self r (show m - n ≠ 0 by omega)).trans hd)
  refine ⟨i, j, le_trans hi (Nat.sub_le _ _), hj, ?_, ?_, hshape, ?_⟩
  · intro hp7
    apply full hi (small hp hp7)
    rw [← hrest]
    exact dvd_mul_right _ _
  · intro hq7
    apply full hj (small hq hq7)
    rw [← hrest]
    exact dvd_mul_left _ _
  · intro hp7
    have hpEq : p ≠ 2 := by omega
    have hAa : A = a := by simp [A, hpEq]
    simpa only [hAa] using hrest.symm
