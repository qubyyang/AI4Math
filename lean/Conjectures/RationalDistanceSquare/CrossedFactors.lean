import Mathlib.Data.Nat.GCD.Basic

theorem Conjectures.RationalDistanceSquare.CrossedFactors : (by
  classical
  exact ∀ u v r s : ℕ, 0 < u → 0 < v → 0 < r → 0 < s →
    Nat.Coprime u v → Nat.Coprime r s → u * v = r * s →
    ∃ A B C D : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
    Nat.Coprime A B ∧ Nat.Coprime A C ∧ Nat.Coprime A D ∧
    Nat.Coprime B C ∧ Nat.Coprime B D ∧ Nat.Coprime C D ∧
    u = A * B ∧ v = C * D ∧ r = A * C ∧ s = B * D) := by
  intro u v r s hu _hv hr hs huv hrs hprod
  let A := Nat.gcd u r
  have hA : 0 < A := Nat.gcd_pos_of_pos_left r hu
  obtain ⟨B, huAB⟩ := (show A ∣ u from Nat.gcd_dvd_left u r)
  obtain ⟨C, hrAC⟩ := (show A ∣ r from Nat.gcd_dvd_right u r)
  have hBu : B ∣ u := ⟨A, huAB.trans (Nat.mul_comm A B)⟩
  have hCr : C ∣ r := ⟨A, hrAC.trans (Nat.mul_comm A C)⟩
  have hB : 0 < B := Nat.pos_of_dvd_of_pos hBu hu
  have hC : 0 < C := Nat.pos_of_dvd_of_pos hCr hr
  have hBC : Nat.Coprime B C := by
    change Nat.gcd B C = 1
    apply Nat.eq_of_mul_eq_mul_left hA
    calc
      A * Nat.gcd B C = Nat.gcd (A * B) (A * C) := (Nat.gcd_mul_left A B C).symm
      _ = A := by rw [← huAB, ← hrAC]
      _ = A * 1 := (Nat.mul_one A).symm
  have hcross : B * v = C * s := by
    apply Nat.eq_of_mul_eq_mul_left hA
    calc
      A * (B * v) = u * v := by rw [← Nat.mul_assoc, ← huAB]
      _ = r * s := hprod
      _ = A * (C * s) := by rw [← Nat.mul_assoc, ← hrAC]
  have hBs : B ∣ s := hBC.dvd_of_dvd_mul_left ⟨v, hcross.symm⟩
  obtain ⟨D, hsBD⟩ := hBs
  have hvCD : v = C * D := by
    apply Nat.eq_of_mul_eq_mul_left hB
    calc
      B * v = C * s := hcross
      _ = C * (B * D) := congrArg (fun n : ℕ => C * n) hsBD
      _ = B * (C * D) := Nat.mul_left_comm C B D
  have hAu : A ∣ u := ⟨B, huAB⟩
  have hAr : A ∣ r := ⟨C, hrAC⟩
  have hCv : C ∣ v := ⟨D, hvCD⟩
  have hDv : D ∣ v := ⟨C, hvCD.trans (Nat.mul_comm C D)⟩
  have hDs : D ∣ s := ⟨B, hsBD.trans (Nat.mul_comm B D)⟩
  have hD : 0 < D := Nat.pos_of_dvd_of_pos hDs hs
  exact ⟨A, B, C, D, hA, hB, hC, hD,
    Nat.Coprime.of_dvd hAr ⟨D, hsBD⟩ hrs,
    Nat.Coprime.of_dvd hAu hCv huv,
    Nat.Coprime.of_dvd hAu hDv huv,
    hBC,
    Nat.Coprime.of_dvd hBu hDv huv,
    Nat.Coprime.of_dvd hCr hDs hrs,
    huAB, hvCD, hrAC, hsBD⟩
