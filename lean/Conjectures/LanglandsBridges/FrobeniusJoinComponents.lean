import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

theorem Conjectures.LanglandsBridges.FrobeniusJoinComponents : (by
  classical
  exact
    ∀ (G : Type) [Group G] (a : G) (r s : ℕ),
      let E : (Fin 3 × G) → (Fin 3 × G) → Prop := fun x y =>
        (x.1 = 0 ∧ y.1 = 1 ∧ y.2 = x.2) ∨
        (x.1 = 1 ∧ y.1 = 2 ∧
          (y.2 = x.2 ∨ y.2 = a ^ r * x.2 ∨ y.2 = a ^ s * x.2))
      (∀ x y : Fin 3 × G, Relation.EqvGen E x y ↔
        ∃ t : ℤ, y.2 = a ^ ((Nat.gcd r s : ℤ) * t) * x.2) ∧
      (Nat.Coprime r s → (∀ g : G, ∃ j : ℤ, g = a ^ j) →
        ∀ x y : Fin 3 × G, Relation.EqvGen E x y)) := by
  intro G _ a r s E
  let R := Relation.EqvGen E
  have edge01 (g : G) : R (0, g) (1, g) :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl, rfl⟩)
  have edge12 (g h : G) (hh : h = g ∨ h = a ^ r * g ∨ h = a ^ s * g) :
      R (1, g) (2, h) :=
    Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl, hh⟩)
  have toZero (x : Fin 3 × G) : R x (0, x.2) := by
    obtain ⟨i, g⟩ := x
    fin_cases i
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.symm _ _ (edge01 g)
    · exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.trans _ _ _ (edge01 g) (edge12 g g (Or.inl rfl)))
  let shifts : Subgroup G := {
    carrier := {b | ∀ g : G, R (0, g) (0, b * g)}
    one_mem' := by
      intro g
      simpa only [one_mul] using (Relation.EqvGen.refl (r := E) (0, g))
    mul_mem' := by
      intro b c hb hc g
      change (∀ h : G, R (0, h) (0, b * h)) at hb
      change (∀ h : G, R (0, h) (0, c * h)) at hc
      simpa only [mul_assoc] using (Relation.EqvGen.trans _ _ _ (hc g) (hb (c * g)))
    inv_mem' := by
      intro b hb g
      change (∀ h : G, R (0, h) (0, b * h)) at hb
      simpa using (Relation.EqvGen.symm _ _ (hb (b⁻¹ * g))) }
  have powShift (n : ℕ) (hn : n = r ∨ n = s) : a ^ n ∈ shifts := by
    change ∀ g : G, R (0, g) (0, a ^ n * g)
    intro g
    have h : R (1, g) (2, a ^ n * g) := by
      rcases hn with h | h
      · exact edge12 g _ (Or.inr (Or.inl (by rw [h])))
      · exact edge12 g _ (Or.inr (Or.inr (by rw [h])))
    exact Relation.EqvGen.trans _ _ _ (edge01 g)
      (Relation.EqvGen.trans _ _ _ h (toZero (2, a ^ n * g)))
  have hr : a ^ (r : ℤ) ∈ shifts := by
    simpa only [zpow_natCast] using powShift r (Or.inl rfl)
  have hs : a ^ (s : ℤ) ∈ shifts := by
    simpa only [zpow_natCast] using powShift s (Or.inr rfl)
  have hgcd : a ^ (Nat.gcd r s : ℤ) ∈ shifts := by
    rw [Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul]
    exact shifts.mul_mem (shifts.zpow_mem hr _) (shifts.zpow_mem hs _)
  have characterize (x y : Fin 3 × G) : R x y ↔
      ∃ t : ℤ, y.2 = a ^ ((Nat.gcd r s : ℤ) * t) * x.2 := by
    constructor
    · intro h
      change Relation.EqvGen E x y at h
      induction h with
      | rel x y h =>
          change (_ ∧ _ ∧ y.2 = x.2) ∨
            (_ ∧ _ ∧ (y.2 = x.2 ∨ y.2 = a ^ r * x.2 ∨ y.2 = a ^ s * x.2)) at h
          rcases h with ⟨_, _, h⟩ | ⟨_, _, h | h | h⟩
          · exact ⟨0, by simpa using h⟩
          · exact ⟨0, by simpa using h⟩
          · obtain ⟨k, hk⟩ := Nat.gcd_dvd_left r s
            exact ⟨(k : ℤ), by simpa only [← Int.natCast_mul, ← hk, zpow_natCast] using h⟩
          · obtain ⟨k, hk⟩ := Nat.gcd_dvd_right r s
            exact ⟨(k : ℤ), by simpa only [← Int.natCast_mul, ← hk, zpow_natCast] using h⟩
      | refl x => exact ⟨0, by simp⟩
      | symm x y _ ih =>
          obtain ⟨t, ht⟩ := ih
          refine ⟨-t, ?_⟩
          rw [Int.mul_neg, zpow_neg, ht]
          simp [← mul_assoc]
      | trans x y z _ _ ih₁ ih₂ =>
          obtain ⟨u, hu⟩ := ih₁
          obtain ⟨v, hv⟩ := ih₂
          exact ⟨v + u, by rw [Int.mul_add, zpow_add, mul_assoc, ← hu, ← hv]⟩
    · rintro ⟨t, ht⟩
      have h := shifts.zpow_mem hgcd t
      rw [← zpow_mul] at h
      change (∀ g : G, R (0, g) (0, a ^ ((Nat.gcd r s : ℤ) * t) * g)) at h
      have hxy : R (0, x.2) (0, y.2) := by rw [ht]; exact h x.2
      exact Relation.EqvGen.trans _ _ _ (toZero x)
        (Relation.EqvGen.trans _ _ _ hxy (Relation.EqvGen.symm _ _ (toZero y)))
  refine ⟨characterize, ?_⟩
  intro hcop hgen x y
  change Nat.gcd r s = 1 at hcop
  obtain ⟨j, hj⟩ := hgen (y.2 * x.2⁻¹)
  apply (characterize x y).2
  refine ⟨j, ?_⟩
  calc
    y.2 = (y.2 * x.2⁻¹) * x.2 := by simp [mul_assoc]
    _ = a ^ ((Nat.gcd r s : ℤ) * j) * x.2 := by rw [hj]; simp [hcop]
