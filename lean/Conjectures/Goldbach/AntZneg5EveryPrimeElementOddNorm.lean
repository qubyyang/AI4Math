import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith

private lemma zneg5_norm_eq (z : Zsqrtd (-5)) : z.norm = z.re ^ 2 + 5 * z.im ^ 2 := by
  simp only [Zsqrtd.norm_def]
  ring

private lemma zneg5_norm_nonneg (z : Zsqrtd (-5)) : 0 ≤ z.norm := by
  rw [zneg5_norm_eq]
  nlinarith

private lemma zneg5_norm_eq_zero_iff (z : Zsqrtd (-5)) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [zneg5_norm_eq] at h
    have hre : z.re = 0 := by nlinarith
    have him : z.im = 0 := by nlinarith
    exact Zsqrtd.ext hre him
  · intro h
    subst h
    simp [Zsqrtd.norm_def]

private lemma zneg5_norm_eq_one_imp_unit (z : Zsqrtd (-5)) (h : z.norm = 1) : IsUnit z := by
  rw [zneg5_norm_eq] at h
  have him : z.im = 0 := by nlinarith
  have hre : z.re = 1 ∨ z.re = -1 := by
    have hsq : z.re ^ 2 = 1 := by nlinarith
    have : (z.re - 1) * (z.re + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h2
    · left; linarith
    · right; linarith
  rcases hre with h1 | h2
  · have hz : z = 1 := Zsqrtd.ext h1 him
    rw [hz]
    exact isUnit_one
  · have hz : z = -1 := Zsqrtd.ext h2 him
    rw [hz]
    exact isUnit_one.neg

theorem Conjectures.Goldbach.AntZneg5EveryPrimeElementOddNorm : (by
  classical
  exact ∀ π : Zsqrtd (-5),
    Prime π → π.norm % 2 ≠ 0 ∧ (π.re + π.im) % 2 ≠ 0) := by
  intro π hπ
  have hmod : π.norm % 2 = 0 ↔ (π.re + π.im) % 2 = 0 := by
    rw [zneg5_norm_eq]
    have hre : (π.re ^ 2) % 2 = π.re % 2 := by
      have : π.re % 2 = 0 ∨ π.re % 2 = 1 := Int.emod_two_eq_zero_or_one π.re
      rcases this with h | h <;> simp [sq, Int.mul_emod, h]
    have him : (π.im ^ 2) % 2 = π.im % 2 := by
      have : π.im % 2 = 0 ∨ π.im % 2 = 1 := Int.emod_two_eq_zero_or_one π.im
      rcases this with h | h <;> simp [sq, Int.mul_emod, h]
    omega
  have hodd : (π.re + π.im) % 2 ≠ 0 := by
    intro heven
    let w : Zsqrtd (-5) := ⟨(π.re - 5 * π.im) / 2, (π.re + π.im) / 2⟩
    have hmul : (⟨1, 1⟩ : Zsqrtd (-5)) * π = (⟨2, 0⟩ : Zsqrtd (-5)) * w := by
      apply Zsqrtd.ext
      · change 1 * π.re + (-5) * 1 * π.im = 2 * ((π.re - 5 * π.im) / 2) + (-5) * 0 * ((π.re + π.im) / 2)
        omega
      · change 1 * π.im + 1 * π.re = 2 * ((π.re + π.im) / 2) + 0 * ((π.re - 5 * π.im) / 2)
        omega
    have hdvd_prod : π ∣ (⟨2, 0⟩ : Zsqrtd (-5)) * w :=
      ⟨⟨1, 1⟩, by rw [← hmul, mul_comm]⟩
    rcases hπ.dvd_or_dvd hdvd_prod with hdvd2 | hdvdw
    · rcases hdvd2 with ⟨v, hv⟩
      have hnorm4 : (4 : ℤ) = π.norm * v.norm := by
        have h := congrArg Zsqrtd.norm hv
        rw [Zsqrtd.norm_mul] at h
        simpa [Zsqrtd.norm_def] using h
      have hπ0 : 0 ≤ π.norm := zneg5_norm_nonneg π
      have hv0 : 0 ≤ v.norm := zneg5_norm_nonneg v
      have hπ_ne0 : π.norm ≠ 0 := fun h0 => hπ.ne_zero ((zneg5_norm_eq_zero_iff π).1 h0)
      have hπ_ne1 : π.norm ≠ 1 := fun h1 => hπ.not_isUnit (zneg5_norm_eq_one_imp_unit π h1)
      have hπ_ne2 : π.norm ≠ 2 := by
        intro h2
        rw [zneg5_norm_eq] at h2
        have him0 : π.im = 0 := by nlinarith
        have hsq2 : π.re ^ 2 = 2 := by nlinarith
        have : π.re ≤ 1 ∧ -1 ≤ π.re → π.re ^ 2 ≤ 1 := by intro _; nlinarith
        have : 2 ≤ π.re → 4 ≤ π.re ^ 2 := by intro _; nlinarith
        have : π.re ≤ -2 → 4 ≤ π.re ^ 2 := by intro _; nlinarith
        omega
      have hπ_eq4 : π.norm = 4 := by
        have hv1 : 1 ≤ v.norm := by
          by_contra hvle
          have hv0' : v.norm = 0 := by omega
          rw [hv0', mul_zero] at hnorm4
          omega
        have hle4 : π.norm ≤ 4 := by nlinarith
        have : π.norm = 1 ∨ π.norm = 2 ∨ π.norm = 3 ∨ π.norm = 4 := by omega
        rcases this with h | h | h | h
        · exact absurd h hπ_ne1
        · exact absurd h hπ_ne2
        · rw [h] at hnorm4; omega
        · exact h
      have h2_eq_prod : (⟨2, 0⟩ : Zsqrtd (-5)) * ⟨3, 0⟩ = ⟨1, 1⟩ * ⟨1, -1⟩ := by
        apply Zsqrtd.ext <;> norm_num
      have hdvd6 : π ∣ (⟨1, 1⟩ : Zsqrtd (-5)) * ⟨1, -1⟩ := by
        rw [← h2_eq_prod]
        exact dvd_mul_of_dvd_left ⟨v, hv⟩ ⟨3, 0⟩
      rcases hπ.dvd_or_dvd hdvd6 with ⟨u, hu⟩ | ⟨u, hu⟩
      · have hn6 : (6 : ℤ) = π.norm * u.norm := by
          have h := congrArg Zsqrtd.norm hu
          rw [Zsqrtd.norm_mul] at h
          simpa [Zsqrtd.norm_def] using h
        rw [hπ_eq4] at hn6
        omega
      · have hn6 : (6 : ℤ) = π.norm * u.norm := by
          have h := congrArg Zsqrtd.norm hu
          rw [Zsqrtd.norm_mul] at h
          simpa [Zsqrtd.norm_def] using h
        rw [hπ_eq4] at hn6
        omega
    · rcases hdvdw with ⟨u, hu⟩
      have hdiff : ((⟨1, 1⟩ : Zsqrtd (-5)) - ⟨2, 0⟩ * u) * π = 0 := by
        rw [sub_mul, hmul, hu]
        ring
      have hnorm0 : ((⟨1, 1⟩ : Zsqrtd (-5)) - ⟨2, 0⟩ * u).norm * π.norm = 0 := by
        rw [← Zsqrtd.norm_mul, hdiff]
        simp [Zsqrtd.norm_def]
      have hπ_ne0 : π.norm ≠ 0 := fun h0 => hπ.ne_zero ((zneg5_norm_eq_zero_iff π).1 h0)
      have hsub0 : ((⟨1, 1⟩ : Zsqrtd (-5)) - ⟨2, 0⟩ * u).norm = 0 :=
        (mul_eq_zero.1 hnorm0).resolve_right hπ_ne0
      have heq : (⟨1, 1⟩ : Zsqrtd (-5)) = ⟨2, 0⟩ * u :=
        sub_eq_zero.1 ((zneg5_norm_eq_zero_iff _).1 hsub0)
      have hre := congrArg Zsqrtd.re heq
      change (1 : ℤ) = 2 * u.re + (-5) * 0 * u.im at hre
      omega
  exact ⟨fun h0 => hodd (hmod.1 h0), hodd⟩
