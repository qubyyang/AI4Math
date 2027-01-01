import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.PrimeFin

theorem Conjectures.RationalDistanceSquare.FourSupport : (by
  classical
  exact ∀ A B C D h : ℕ, 0 < A → 0 < B → 0 < C → 0 < D →
    Nat.Coprime A B → Nat.Coprime A C → Nat.Coprime A D →
    Nat.Coprime B C → Nat.Coprime B D → Nat.Coprime C D →
    B < C → A * C < B * D → 2 * (C * D) < 5 * (A * B) →
    0 < h → (A * B) * (C * D) ∣ h → h.primeFactors.card ≤ 3 →
    A = 1 ∧ D = 2 ∧ Odd B ∧ Odd C ∧ 4 * C < 5 * B) := by
  intro A B C D h hA hB hC hD hAB hAC hAD hBC hBD hCD hlt hcross hbound hh hdiv hcard
  have hADlt : A < D := by
    have hmul : A * B < B * D := lt_trans (Nat.mul_lt_mul_of_pos_left hlt hA) hcross
    rw [Nat.mul_comm A B] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hBne : B ≠ 1 := by
    intro hB_one
    subst B
    simp only [Nat.one_mul, Nat.mul_one] at hcross hbound
    have hCtwo : 2 ≤ C := by omega
    have hmulA : A * 2 ≤ A * C := Nat.mul_le_mul_left A hCtwo
    have hmulD : 2 * D ≤ C * D := Nat.mul_le_mul_right D hCtwo
    omega
  have hA_one : A = 1 := by
    by_contra hAne
    have hCne : C ≠ 1 := by omega
    have hDne : D ≠ 1 := by omega
    obtain ⟨pA, hpA, hdA⟩ := Nat.exists_prime_and_dvd hAne
    obtain ⟨pB, hpB, hdB⟩ := Nat.exists_prime_and_dvd hBne
    obtain ⟨pC, hpC, hdC⟩ := Nat.exists_prime_and_dvd hCne
    obtain ⟨pD, hpD, hdD⟩ := Nat.exists_prime_and_dvd hDne
    have distinct {x y p q : ℕ} (hc : Nat.Coprime x y) (hp : p.Prime)
        (hx : p ∣ x) (hy : q ∣ y) : p ≠ q := by
      intro heq
      subst q
      exact hp.not_dvd_one (by simpa only [hc.gcd_eq_one] using Nat.dvd_gcd hx hy)
    have hpAB := distinct hAB hpA hdA hdB
    have hpAC := distinct hAC hpA hdA hdC
    have hpAD := distinct hAD hpA hdA hdD
    have hpBC := distinct hBC hpB hdB hdC
    have hpBD := distinct hBD hpB hdB hdD
    have hpCD := distinct hCD hpC hdC hdD
    have hdAB : A * B ∣ h := dvd_trans (Nat.dvd_mul_right (A * B) (C * D)) hdiv
    have hdCD : C * D ∣ h := dvd_trans (Nat.dvd_mul_left (C * D) (A * B)) hdiv
    have memFactors {p : ℕ} (hp : p.Prime) (hd : p ∣ h) : p ∈ h.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.ne_of_gt hh⟩
    have hsubset : ({pA, pB, pC, pD} : Finset ℕ) ⊆ h.primeFactors := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact memFactors hpA (dvd_trans (Nat.dvd_mul_right_of_dvd hdA B) hdAB)
      · exact memFactors hpB (dvd_trans (Nat.dvd_mul_left_of_dvd hdB A) hdAB)
      · exact memFactors hpC (dvd_trans (Nat.dvd_mul_right_of_dvd hdC D) hdCD)
      · exact memFactors hpD (dvd_trans (Nat.dvd_mul_left_of_dvd hdD C) hdCD)
    have hnotA : pA ∉ ({pB, pC, pD} : Finset ℕ) := by simp [hpAB, hpAC, hpAD]
    have hnotB : pB ∉ ({pC, pD} : Finset ℕ) := by simp [hpBC, hpBD]
    have hnotC : pC ∉ ({pD} : Finset ℕ) := by simp [hpCD]
    have hfour : ({pA, pB, pC, pD} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem hnotA, Finset.card_insert_of_notMem hnotB,
        Finset.card_insert_of_notMem hnotC, Finset.card_singleton]
    have hcard_ge := Finset.card_le_card hsubset
    rw [hfour] at hcard_ge
    omega
  subst A
  simp only [Nat.one_mul] at hbound
  have hD_two : D = 2 := by
    by_contra hne
    have hDthree : 3 ≤ D := by omega
    have hmul : 3 * B ≤ D * B := Nat.mul_le_mul_right B hDthree
    rw [Nat.mul_comm D B] at hmul
    have hprod : B * D ≤ C * D := Nat.mul_le_mul_right D (Nat.le_of_lt hlt)
    omega
  rw [hD_two] at hBD hCD hbound
  exact ⟨rfl, hD_two, Nat.coprime_two_right.mp hBD, Nat.coprime_two_right.mp hCD, by omega⟩
