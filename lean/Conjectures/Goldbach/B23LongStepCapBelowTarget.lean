import Mathlib

theorem Conjectures.Goldbach.B23LongStepCapBelowTarget : (∀ n m a d U B2 B3 cap : ℕ,
  Even n → 4 ≤ n → m ≤ n →
  U ≤ B2 → B2 < a → a ≤ B3 → U < m / a →
  a ∣ m → d ∣ a → 1 ≤ d → d ≤ U →
  cap < d * (m / a) →
  0 < a ∧ 0 < m ∧ 1 ≤ d ∧ d ≤ U ∧ d ≤ B2 ∧ d < a ∧
  B2 < a ∧ a ≤ B3 ∧ a ≤ m ∧ m ≤ n ∧ d ∣ m ∧ d ≤ m ∧
  m = a * (m / a) ∧ 0 < m / a ∧ U < m / a ∧ d < m / a ∧
  cap < d * (m / a) ∧ cap < U * (m / a) ∧ cap < m ∧ cap < n ∧
  a * (U + 1) ≤ m ∧ cap + 1 ≤ d * (m / a) ∧
  (∀ p : ℕ, Nat.Prime p → p ∣ d →
    p ∣ a ∧ p ∣ m ∧ p ≤ d ∧ p ≤ U ∧ p < a)) := by
  intro n m a d U B2 B3 cap _ _ hmn hUB hBa haB hUq ham hda hd hdU hcap
  have ha : 0 < a := by omega
  have hq : 0 < m / a := by omega
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro hz
    simp [hz] at hq)
  have hdm : d ∣ m := dvd_trans hda ham
  have hdb : d ≤ B2 := hdU.trans hUB
  have hdal : d < a := lt_of_le_of_lt hdb hBa
  have heq : m = a * (m / a) := by
    simpa [Nat.mul_comm] using (Nat.div_mul_cancel ham).symm
  have hcapU : cap < U * (m / a) :=
    lt_of_lt_of_le hcap (Nat.mul_le_mul_right (m / a) hdU)
  have hcapm : cap < m := by
    rw [heq]
    exact lt_of_lt_of_le hcap (Nat.mul_le_mul_right (m / a) hdal.le)
  have hstep : a * (U + 1) ≤ m := by
    calc
      a * (U + 1) ≤ a * (m / a) := Nat.mul_le_mul_left a (by omega)
      _ = m := heq.symm
  refine ⟨ha, hm, hd, hdU, hdb, hdal, hBa, haB, Nat.le_of_dvd hm ham,
    hmn, hdm, Nat.le_of_dvd hm hdm, heq, hq, hUq, lt_of_le_of_lt hdU hUq,
    hcap, hcapU, hcapm, lt_of_lt_of_le hcapm hmn, hstep, by omega, ?_⟩
  intro p _ hpd
  have hple : p ≤ d := Nat.le_of_dvd (by omega) hpd
  exact ⟨dvd_trans hpd hda, dvd_trans hpd hdm, hple, hple.trans hdU,
    lt_of_le_of_lt hple hdal⟩
