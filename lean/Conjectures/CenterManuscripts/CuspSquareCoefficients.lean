import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

theorem Conjectures.CenterManuscripts.CuspSquareCoefficients : (by
  classical
  exact ∀ (m : ℕ) (k : ℤ) (n : Fin m → ℤ), let s := fun i : Fin m => 3^i.val; let L : Polynomial ℤ := Polynomial.C k + ∑ i : Fin m, Polynomial.monomial (s i) (4*n i); (L^2).coeff 0 = k^2 ∧ (∀ i, (L^2).coeff (s i) = 8*k*n i ∧ (L^2).coeff (2*s i) = 16*(n i)^2) ∧ ∀ i j, i < j → (L^2).coeff (s i+s j) = 32*n i*n j) := by
  classical
  intro m k n s L
  have pos (i : Fin m) : 0 < s i := Nat.pow_pos (by decide : 0 < 3)
  have gap {a b : Fin m} (h : a < b) : s a * 3 ≤ s b := by
    change 3 ^ a.val * 3 ≤ 3 ^ b.val
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  have mono : StrictMono s := by
    intro a b h
    have ga := gap h
    have pa := pos a
    omega
  have single_ne (a b c : Fin m) : s a + s b ≠ s c := by
    have pa := pos a
    have pb := pos b
    by_cases ha : a < c
    · by_cases hb : b < c
      · have ga := gap ha
        have gb := gap hb
        omega
      · have := mono.monotone (le_of_not_gt hb)
        omega
    · have := mono.monotone (le_of_not_gt ha)
      omega
  have hits (i j : Fin m) (hij : i ≤ j) (a b : Fin m) :
      s a + s b = s i + s j ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    constructor
    · intro h
      have le := mono.monotone hij
      have pj := pos j
      rcases lt_trichotomy a j with ha | ha | ha
      · have ga := gap ha
        rcases lt_trichotomy b j with hb | hb | hb
        · have gb := gap hb
          omega
        · subst b
          exact Or.inl ⟨mono.injective (Nat.add_right_cancel h), rfl⟩
        · have gb := gap hb
          omega
      · subst a
        exact Or.inr ⟨rfl, mono.injective (by omega)⟩
      · have ga := gap ha
        omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact Nat.add_comm _ _
  let P : Polynomial ℤ := ∑ i : Fin m, Polynomial.monomial (s i) (4 * n i)
  have expand (d : ℕ) :
      (L ^ 2).coeff d = (k * (if d = 0 then k else 0) + k * P.coeff d) +
        (P.coeff d * k + (P * P).coeff d) := by
    change ((Polynomial.C k + P) ^ 2).coeff d = _
    rw [pow_two, add_mul, mul_add, mul_add, Polynomial.coeff_add,
      Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_C]
  have linear (d : ℕ) :
      P.coeff d = ∑ a : Fin m, if s a = d then 4 * n a else 0 := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  have square (d : ℕ) :
      (P * P).coeff d = ∑ a : Fin m, ∑ b : Fin m,
        if s a + s b = d then 4 * n a * (4 * n b) else 0 := by
    unfold P
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, Polynomial.finsetSum_coeff,
      Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial_apply]
  have pair (i j : Fin m) (hij : i ≤ j) :
      (L ^ 2).coeff (s i + s j) =
        4 * n i * (4 * n j) + (if i = j then 0 else 4 * n j * (4 * n i)) := by
    have nz : s i + s j ≠ 0 := by have := pos i; omega
    have zero : P.coeff (s i + s j) = 0 := by
      rw [linear]
      exact Finset.sum_eq_zero fun a _ => ite_eq_right (single_ne i j a).symm
    rw [expand, ite_eq_right nz, zero, mul_zero, zero_mul, add_zero, zero_add, zero_add, square]
    trans ∑ a : Fin m, ((if a = i then 4 * n a * (4 * n j) else 0) +
      (if a = j then (if i = j then 0 else 4 * n a * (4 * n i)) else 0))
    · refine Finset.sum_congr rfl ?_
      intro a _
      simp only [hits i j hij]
      by_cases hai : a = i
      · subst a
        by_cases he : i = j
        · subst j
          simp [Finset.sum_ite_eq']
        · simp [he, Finset.sum_ite_eq']
      · by_cases haj : a = j
        · subst a
          simp [hai, Ne.symm hai, Finset.sum_ite_eq']
        · simp [hai, haj]
    · rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']
  refine ⟨?_, ?_, ?_⟩
  · have nz (a : Fin m) : s a ≠ 0 := (pos a).ne'
    have nz₂ (a b : Fin m) : s a + s b ≠ 0 := by have := pos a; omega
    rw [expand, linear, square]
    simp [nz, nz₂, pow_two]
  · intro i
    constructor
    · have lin : P.coeff (s i) = 4 * n i := by
        rw [linear]
        simp only [mono.injective.eq_iff, Fintype.sum_ite_eq']
      have sq : (P * P).coeff (s i) = 0 := by
        rw [square]
        exact Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun b _ => ite_eq_right (single_ne a b i)
      rw [expand, ite_eq_right (pos i).ne', lin, sq]
      ring
    · rw [two_mul, pair i i le_rfl, ite_eq_left rfl]
      ring
  · intro i j hij
    rw [pair i j hij.le, ite_eq_right hij.ne]
    ring
