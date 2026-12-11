import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith

private lemma norm_eq (a : Zsqrtd (-5)) : a.norm = a.re ^ 2 + 5 * a.im ^ 2 := by
  simp only [Zsqrtd.norm_def]
  ring

private lemma norm_nonneg (a : Zsqrtd (-5)) : 0 ≤ a.norm := by
  rw [norm_eq]
  nlinarith

private lemma norm_ne_two (a : Zsqrtd (-5)) : a.norm ≠ 2 := by
  rw [norm_eq]
  intro h
  have hy : a.im = 0 := by nlinarith
  rw [hy] at h
  rcases (by omega : a.re ≤ 1 ∨ 2 ≤ a.re) with h1 | h1
  · rcases (by omega : -1 ≤ a.re ∨ a.re ≤ -2) with h2 | h2 <;> nlinarith
  · nlinarith

private lemma isUnit_of_norm_eq_one {a : Zsqrtd (-5)} (h : a.norm = 1) : IsUnit a := by
  refine ⟨⟨a, star a, ?_, ?_⟩, rfl⟩
  · ext
    · have h' := norm_eq a
      simp
      linarith
    · simp
      ring
  · ext
    · have h' := norm_eq a
      simp
      linarith
    · simp
      ring

private lemma norm_pos_of_ne_zero {a : Zsqrtd (-5)} (ha : a ≠ 0) : 0 < a.norm := by
  have hnn := norm_nonneg a
  by_contra hle
  have h0 : a.norm = 0 := by omega
  rw [norm_eq] at h0
  have hre : a.re = 0 := by nlinarith
  have him : a.im = 0 := by nlinarith
  apply ha
  ext <;> simp [hre, him]

private lemma mul_right_cancel_zneg5 {a b c : Zsqrtd (-5)} (hc : c ≠ 0) (h : a * c = b * c) :
    a = b := by
  have hdiff : (a - b) * c = 0 := by rw [sub_mul, h, sub_self]
  have hnorm : (a - b).norm * c.norm = 0 := by
    rw [← Zsqrtd.norm_mul, hdiff]
    simp [norm_eq]
  have hcpos : 0 < c.norm := norm_pos_of_ne_zero hc
  have hab0 : (a - b).norm = 0 := by nlinarith
  rw [norm_eq] at hab0
  have hre : (a - b).re = 0 := by nlinarith
  have him : (a - b).im = 0 := by nlinarith
  have hsub : a - b = 0 := by ext <;> simp [hre, him]
  exact sub_eq_zero.mp hsub

private lemma prime_re_add_im_odd (π : Zsqrtd (-5)) (hπ : Prime π) :
    (π.re + π.im) % 2 ≠ 0 := by
  intro heven
  let w : Zsqrtd (-5) := ⟨(π.re - 5 * π.im) / 2, (π.re + π.im) / 2⟩
  have hmul : (⟨1, 1⟩ : Zsqrtd (-5)) * π = ⟨2, 0⟩ * w := by
    ext
    · simp [w]
      omega
    · simp [w]
      omega
  have hdvd_prod : π ∣ (⟨2, 0⟩ : Zsqrtd (-5)) * w := ⟨⟨1, 1⟩, by rw [← hmul, mul_comm]⟩
  rcases hπ.dvd_or_dvd hdvd_prod with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hnorm : (⟨2, 0⟩ : Zsqrtd (-5)).norm = π.norm * u.norm := by
      rw [hu, Zsqrtd.norm_mul]
    have h4 : (⟨2, 0⟩ : Zsqrtd (-5)).norm = 4 := by simp [norm_eq]
    rw [h4] at hnorm
    have hπpos : 0 < π.norm := norm_pos_of_ne_zero hπ.ne_zero
    have hπne1 : π.norm ≠ 1 := fun h1 => hπ.not_isUnit (isUnit_of_norm_eq_one h1)
    have hπne2 : π.norm ≠ 2 := norm_ne_two π
    have hπ3 : 3 ≤ π.norm := by omega
    have hunn : 0 ≤ u.norm := norm_nonneg u
    have hu1 : u.norm = 1 := by
      rcases (by omega : u.norm = 0 ∨ u.norm = 1 ∨ 2 ≤ u.norm) with h0 | h1 | h2
      · nlinarith
      · exact h1
      · nlinarith
    obtain ⟨v, hv⟩ := isUnit_of_norm_eq_one hu1
    have h2dvdπ : (⟨2, 0⟩ : Zsqrtd (-5)) ∣ π := by
      refine ⟨(v⁻¹ : (Zsqrtd (-5))ˣ), ?_⟩
      rw [hu, ← hv, mul_assoc, Units.mul_inv, mul_one]
    have h6 : (⟨1, 1⟩ : Zsqrtd (-5)) * ⟨1, -1⟩ = ⟨2, 0⟩ * ⟨3, 0⟩ := by
      ext <;> simp
    have hπdvd6 : π ∣ (⟨1, 1⟩ : Zsqrtd (-5)) * ⟨1, -1⟩ := by
      rw [h6]
      exact dvd_mul_of_dvd_left ⟨u, hu⟩ _
    rcases hπ.dvd_or_dvd hπdvd6 with h11 | h1m1
    · rcases dvd_trans h2dvdπ h11 with ⟨t, ht⟩
      have hre := congrArg Zsqrtd.re ht
      simp at hre
      omega
    · rcases dvd_trans h2dvdπ h1m1 with ⟨t, ht⟩
      have hre := congrArg Zsqrtd.re ht
      simp at hre
      omega
  · have heq : (⟨1, 1⟩ : Zsqrtd (-5)) * π = (⟨2, 0⟩ * u) * π := by
      rw [hmul, hu]
      ring
    have h11 : (⟨1, 1⟩ : Zsqrtd (-5)) = ⟨2, 0⟩ * u := mul_right_cancel_zneg5 hπ.ne_zero heq
    have hre := congrArg Zsqrtd.re h11
    simp at hre
    omega

theorem Conjectures.Goldbach.AntZneg5OddClassZeroBinaryPrimeSums : (by
  classical
  exact ∀ z : Zsqrtd (-5),
    (z.re + z.im) % 2 ≠ 0 →
    ¬ ∃ p q : Zsqrtd (-5), Prime p ∧ Prime q ∧ p + q = z) := by
  intro z hz ⟨p, q, hp, hq, hpq⟩
  have hp_odd := prime_re_add_im_odd p hp
  have hq_odd := prime_re_add_im_odd q hq
  have hre : z.re = p.re + q.re := by rw [← hpq]; rfl
  have him : z.im = p.im + q.im := by rw [← hpq]; rfl
  omega
