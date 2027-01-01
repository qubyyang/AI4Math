import Mathlib

theorem Conjectures.Goldbach.B13InsideProductGcdWindow : (∀ n u v b S E : ℕ,
  Even n → 4 ≤ n → 1 ≤ u → 1 ≤ v → 1 ≤ b →
  S ^ 2 < u * v → Nat.gcd u v ≤ S →
  u ≤ E → v ≤ E → b ∣ v → ¬ b ∣ n →
  S < E ∧ S ^ 2 < u * v ∧ u * v ≤ E ^ 2 ∧
  (S < u ∨ S < v) ∧ Nat.gcd u v ≤ S ∧ Nat.gcd u v ∣ u ∧ Nat.gcd u v ∣ v ∧
  1 ≤ Nat.gcd u v ∧ Nat.gcd u v ≤ u ∧ Nat.gcd u v ≤ v ∧
  Nat.Coprime (u / Nat.gcd u v) (v / Nat.gcd u v) ∧
  u = Nat.gcd u v * (u / Nat.gcd u v) ∧
  v = Nat.gcd u v * (v / Nat.gcd u v) ∧
  b ≤ v ∧ b ∣ v ∧ ¬ b ∣ n ∧ Nat.gcd b n < b ∧
  Nat.gcd b n ∣ b ∧ Nat.gcd b n ∣ n ∧ Nat.gcd b n ≤ n ∧
  (∀ p : ℕ, Nat.Prime p → p ∣ Nat.gcd u v → p ∣ u ∧ p ∣ v ∧ p ≤ S)) := by
  intro n u v b S E _ hn hu hv hb hprod hg huE hvE hbv hbn
  have huPos : 0 < u := by omega
  have hvPos : 0 < v := by omega
  have hnPos : 0 < n := by omega
  have hbPos : 0 < b := by omega
  have hgu : Nat.gcd u v ∣ u := Nat.gcd_dvd_left u v
  have hgv : Nat.gcd u v ∣ v := Nat.gcd_dvd_right u v
  have hgPos : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left v huPos
  have hcop : Nat.Coprime (u / Nat.gcd u v) (v / Nat.gcd u v) := by
    first
    | exact Nat.coprime_div_gcd_div_gcd hgPos
    | exact Nat.coprime_div_gcd_div_gcd huPos
    | exact?
  have huFactor : u = Nat.gcd u v * (u / Nat.gcd u v) := by
    simpa [Nat.mul_comm] using (Nat.div_mul_cancel hgu).symm
  have hvFactor : v = Nat.gcd u v * (v / Nat.gcd u v) := by
    simpa [Nat.mul_comm] using (Nat.div_mul_cancel hgv).symm
  have hupper : u * v ≤ E ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul huE hvE
  have hwindow : S < E := by
    by_contra h
    have hES : E ≤ S := by omega
    have hsq : E ^ 2 ≤ S ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul hES hES
    exact (Nat.not_lt_of_ge (hupper.trans hsq)) hprod
  have hfactor : S < u ∨ S < v := by
    by_cases h : S < u
    · exact Or.inl h
    · right
      by_contra h'
      have huS : u ≤ S := by omega
      have hvS : v ≤ S := by omega
      apply (Nat.not_lt_of_ge _ ) hprod
      simpa [pow_two] using Nat.mul_le_mul huS hvS
  have hgb : Nat.gcd b n ∣ b := Nat.gcd_dvd_left b n
  have hgn : Nat.gcd b n ∣ n := Nat.gcd_dvd_right b n
  have hstrict : Nat.gcd b n < b := by
    apply lt_of_le_of_ne (Nat.le_of_dvd hbPos hgb)
    intro heq
    exact hbn (heq ▸ hgn)
  refine ⟨hwindow, hprod, hupper, hfactor, hg, hgu, hgv, hgPos,
    Nat.le_of_dvd huPos hgu, Nat.le_of_dvd hvPos hgv, hcop, huFactor, hvFactor,
    Nat.le_of_dvd hvPos hbv, hbv, hbn, hstrict, hgb, hgn, Nat.le_of_dvd hnPos hgn, ?_⟩
  intro p _ hpg
  exact ⟨dvd_trans hpg hgu, dvd_trans hpg hgv, (Nat.le_of_dvd hgPos hpg).trans hg⟩
