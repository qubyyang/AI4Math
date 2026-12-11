import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith

private theorem zneg5_norm_formula (x : Zsqrtd (-5)) :
    x.norm = x.re * x.re + 5 * (x.im * x.im) := by
  change x.re * x.re - (-5) * x.im * x.im = x.re * x.re + 5 * (x.im * x.im)
  ring

private theorem zneg5_norm_nonneg (x : Zsqrtd (-5)) : 0 ≤ x.norm := by
  rw [zneg5_norm_formula]
  nlinarith

private theorem zneg5_isUnit_of_norm_eq_one {x : Zsqrtd (-5)} (hx : x.norm = 1) : IsUnit x := by
  rw [zneg5_norm_formula] at hx
  have him : x.im = 0 := by
    by_contra h
    have hsq : 1 ≤ x.im * x.im := by
      rcases lt_or_gt_of_ne h with h1 | h1 <;> nlinarith
    nlinarith
  have hre : x.re = 1 ∨ x.re = -1 := by
    rw [him] at hx
    have : (x.re - 1) * (x.re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hre with h1 | h2
  · have : x = 1 := by ext <;> simp [h1, him]
    rw [this]; exact isUnit_one
  · have : x = -1 := by ext <;> simp [h2, him]
    rw [this]; exact isUnit_one.neg

private theorem zneg5_norm_eq_one_of_isUnit {x : Zsqrtd (-5)} (hx : IsUnit x) : x.norm = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have hmul : (u : Zsqrtd (-5)).norm * (↑u⁻¹ : Zsqrtd (-5)).norm = 1 := by
    rw [← Zsqrtd.norm_mul, Units.mul_inv, Zsqrtd.norm_one]
  have h1 : 0 ≤ (u : Zsqrtd (-5)).norm := zneg5_norm_nonneg _
  have h2 : 0 ≤ (↑u⁻¹ : Zsqrtd (-5)).norm := zneg5_norm_nonneg _
  have h2pos : 1 ≤ (↑u⁻¹ : Zsqrtd (-5)).norm := by
    by_contra hc
    have h0 : (↑u⁻¹ : Zsqrtd (-5)).norm = 0 := by omega
    rw [h0, mul_zero] at hmul
    omega
  nlinarith

private theorem zneg5_norm_ne_two (x : Zsqrtd (-5)) : x.norm ≠ 2 := by
  rw [zneg5_norm_formula]
  intro h
  have him : x.im = 0 := by
    by_contra hne
    have : 1 ≤ x.im * x.im := by
      rcases lt_or_gt_of_ne hne with h1 | h1 <;> nlinarith
    nlinarith
  rw [him] at h
  have hre2 : x.re * x.re = 2 := by linarith
  have hbound : -1 ≤ x.re ∧ x.re ≤ 1 := by
    constructor <;> by_contra hc <;> nlinarith
  have hcases : x.re = -1 ∨ x.re = 0 ∨ x.re = 1 := by omega
  rcases hcases with h1 | h1 | h1 <;> rw [h1] at hre2 <;> norm_num at hre2

private theorem zneg5_norm_ne_three (x : Zsqrtd (-5)) : x.norm ≠ 3 := by
  rw [zneg5_norm_formula]
  intro h
  have him : x.im = 0 := by
    by_contra hne
    have : 1 ≤ x.im * x.im := by
      rcases lt_or_gt_of_ne hne with h1 | h1 <;> nlinarith
    nlinarith
  rw [him] at h
  have hre2 : x.re * x.re = 3 := by linarith
  have hbound : -1 ≤ x.re ∧ x.re ≤ 1 := by
    constructor <;> by_contra hc <;> nlinarith
  have hcases : x.re = -1 ∨ x.re = 0 ∨ x.re = 1 := by omega
  rcases hcases with h1 | h1 | h1 <;> rw [h1] at hre2 <;> norm_num at hre2

theorem Conjectures.Goldbach.AntZneg5TwoThreeIrreducibleNotPrime : (by
  classical
  exact Irreducible (⟨2, 0⟩ : Zsqrtd (-5)) ∧ ¬ Prime (⟨2, 0⟩ : Zsqrtd (-5)) ∧
    Irreducible (⟨3, 0⟩ : Zsqrtd (-5)) ∧ ¬ Prime (⟨3, 0⟩ : Zsqrtd (-5))) := by
  have h2_norm : (⟨2, 0⟩ : Zsqrtd (-5)).norm = 4 := by
    rw [zneg5_norm_formula]; norm_num
  have h3_norm : (⟨3, 0⟩ : Zsqrtd (-5)).norm = 9 := by
    rw [zneg5_norm_formula]; norm_num
  have h11_norm : (⟨1, 1⟩ : Zsqrtd (-5)).norm = 6 := by
    rw [zneg5_norm_formula]; norm_num
  have h1m1_norm : (⟨1, -1⟩ : Zsqrtd (-5)).norm = 6 := by
    rw [zneg5_norm_formula]; norm_num
  have hprod : (⟨1, 1⟩ : Zsqrtd (-5)) * ⟨1, -1⟩ = ⟨2, 0⟩ * ⟨3, 0⟩ := by
    ext <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hu
      have := zneg5_norm_eq_one_of_isUnit hu
      omega
    · intro a b hab
      have hmul : a.norm * b.norm = 4 := by
        rw [← Zsqrtd.norm_mul, ← hab, h2_norm]
      have ha0 : 0 ≤ a.norm := zneg5_norm_nonneg a
      have hb0 : 0 ≤ b.norm := zneg5_norm_nonneg b
      have ha2 : a.norm ≠ 2 := zneg5_norm_ne_two a
      have hb2 : b.norm ≠ 2 := zneg5_norm_ne_two b
      have h1 : a.norm = 1 ∨ b.norm = 1 := by
        by_contra h
        have ha_ne1 : a.norm ≠ 1 := fun h1 => h (Or.inl h1)
        have hb_ne1 : b.norm ≠ 1 := fun h1 => h (Or.inr h1)
        have ha_ne0 : a.norm ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; omega
        have hb_ne0 : b.norm ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
        have ha3 : 3 ≤ a.norm := by omega
        have hb3 : 3 ≤ b.norm := by omega
        nlinarith
      exact h1.elim (fun h => Or.inl (zneg5_isUnit_of_norm_eq_one h))
        (fun h => Or.inr (zneg5_isUnit_of_norm_eq_one h))
  · intro hp
    have hdvd : (⟨2, 0⟩ : Zsqrtd (-5)) ∣ ⟨1, 1⟩ * ⟨1, -1⟩ := ⟨⟨3, 0⟩, hprod⟩
    rcases hp.2.2 ⟨1, 1⟩ ⟨1, -1⟩ hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hq0 := zneg5_norm_nonneg q
      have hmul : 6 = 4 * q.norm := by
        have := congrArg Zsqrtd.norm hq
        rw [Zsqrtd.norm_mul, h2_norm, h11_norm] at this
        exact this
      omega
    · have hq0 := zneg5_norm_nonneg q
      have hmul : 6 = 4 * q.norm := by
        have := congrArg Zsqrtd.norm hq
        rw [Zsqrtd.norm_mul, h2_norm, h1m1_norm] at this
        exact this
      omega
  · constructor
    · intro hu
      have := zneg5_norm_eq_one_of_isUnit hu
      omega
    · intro a b hab
      have hmul : a.norm * b.norm = 9 := by
        rw [← Zsqrtd.norm_mul, ← hab, h3_norm]
      have ha0 : 0 ≤ a.norm := zneg5_norm_nonneg a
      have hb0 : 0 ≤ b.norm := zneg5_norm_nonneg b
      have ha2 : a.norm ≠ 2 := zneg5_norm_ne_two a
      have hb2 : b.norm ≠ 2 := zneg5_norm_ne_two b
      have ha3 : a.norm ≠ 3 := zneg5_norm_ne_three a
      have hb3 : b.norm ≠ 3 := zneg5_norm_ne_three b
      have h1 : a.norm = 1 ∨ b.norm = 1 := by
        by_contra h
        have ha_ne1 : a.norm ≠ 1 := fun h1 => h (Or.inl h1)
        have hb_ne1 : b.norm ≠ 1 := fun h1 => h (Or.inr h1)
        have ha_ne0 : a.norm ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; omega
        have hb_ne0 : b.norm ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
        have ha4 : 4 ≤ a.norm := by omega
        have hb4 : 4 ≤ b.norm := by omega
        nlinarith
      exact h1.elim (fun h => Or.inl (zneg5_isUnit_of_norm_eq_one h))
        (fun h => Or.inr (zneg5_isUnit_of_norm_eq_one h))
  · intro hp
    have hdvd : (⟨3, 0⟩ : Zsqrtd (-5)) ∣ ⟨1, 1⟩ * ⟨1, -1⟩ :=
      ⟨⟨2, 0⟩, hprod.trans (mul_comm _ _)⟩
    rcases hp.2.2 ⟨1, 1⟩ ⟨1, -1⟩ hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hq0 := zneg5_norm_nonneg q
      have hmul : 6 = 9 * q.norm := by
        have := congrArg Zsqrtd.norm hq
        rw [Zsqrtd.norm_mul, h3_norm, h11_norm] at this
        exact this
      omega
    · have hq0 := zneg5_norm_nonneg q
      have hmul : 6 = 9 * q.norm := by
        have := congrArg Zsqrtd.norm hq
        rw [Zsqrtd.norm_mul, h3_norm, h1m1_norm] at this
        exact this
      omega
