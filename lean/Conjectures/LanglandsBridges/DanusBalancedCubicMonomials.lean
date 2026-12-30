import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Fintype.Fin

theorem Conjectures.LanglandsBridges.DanusBalancedCubicMonomials : (by
  classical
  exact
    ∀ (a b : Fin 3 → ℕ),
      ((∀ t : Fin 3 → ℚˣ, (∏ i, t i) = 1 →
        (∏ i, t i ^ a i) = ∏ i, t i ^ b i) ↔
      (∃! p : ℕ × ℕ × (Fin 3 → ℕ), p.1 * p.2.1 = 0 ∧
        ∀ i, a i = p.1 + p.2.2 i ∧ b i = p.2.1 + p.2.2 i))) := by
  classical
  intro a b
  constructor
  · intro h
    let u : ℚˣ := Units.mk0 2 (by decide)
    have hbalance (j : Fin 3) : a j + b 0 = b j + a 0 := by
      let t (i : Fin 3) : ℚˣ :=
        (if i = j then u else 1) * (if i = 0 then u⁻¹ else 1)
      have hprod (e : Fin 3 → ℕ) :
          (∏ i, t i ^ e i) = u ^ e j * (u⁻¹) ^ e 0 := by
        simp only [t, mul_pow, ite_pow, one_pow, Finset.prod_mul_distrib,
          Fintype.prod_ite_eq']
      have ht : (∏ i, t i) = 1 := by
        simpa only [pow_one, mul_inv_cancel] using hprod (fun _ => 1)
      have htest := h t ht
      simp only [hprod a, hprod b, inv_pow] at htest
      have hpower : u ^ (a j + b 0) = u ^ (b j + a 0) := by
        simpa only [pow_add] using mul_inv_eq_mul_inv_iff_mul_eq_mul.mp htest
      have hrat : (2 : ℚ) ^ (a j + b 0) = (2 : ℚ) ^ (b j + a 0) := by
        simpa only [Units.val_pow_eq_pow_val, u, Units.val_mk0] using
          congrArg (fun v : ℚˣ => (v : ℚ)) hpower
      exact (pow_right_inj₀ (by decide : (0 : ℚ) < 2) (by decide : (2 : ℚ) ≠ 1)).mp hrat
    let r := a 0 - b 0
    let s := b 0 - a 0
    let c (i : Fin 3) := a i - r
    have hsplit (i : Fin 3) : a i = r + c i ∧ b i = s + c i := by
      have hi := hbalance i
      dsimp [r, s, c]
      constructor <;> omega
    refine ⟨(r, s, c), ⟨?_, hsplit⟩, ?_⟩
    · change r * s = 0
      by_cases hab : a 0 ≤ b 0
      · have hr : r = 0 := Nat.sub_eq_zero_of_le hab
        simp only [hr, zero_mul]
      · have hba : b 0 ≤ a 0 := by omega
        have hs : s = 0 := Nat.sub_eq_zero_of_le hba
        simp only [hs, mul_zero]
    · rintro ⟨x, y, d⟩ ⟨hzero, hd⟩
      change x * y = 0 at hzero
      change ∀ i, a i = x + d i ∧ b i = y + d i at hd
      have ha := (hd 0).1
      have hb := (hd 0).2
      have hxy : x = r ∧ y = s := by
        dsimp [r, s]
        rcases mul_eq_zero.mp hzero with hx | hy
        · constructor <;> omega
        · constructor <;> omega
      obtain ⟨hr, hs⟩ := hxy
      have hc : d = c := by
        funext i
        change d i = a i - r
        rw [← hr, (hd i).1] <;> omega
      rw [hr, hs, hc]
  · rintro ⟨⟨r, s, c⟩, ⟨_, hsplit⟩, _⟩ t ht
    have hfactor (e : Fin 3 → ℕ) (n : ℕ) (he : ∀ i, e i = n + c i) :
        (∏ i, t i ^ e i) = ∏ i, t i ^ c i := by
      calc
        (∏ i, t i ^ e i) = ∏ i, t i ^ n * t i ^ c i := by
          apply Finset.prod_congr rfl
          intro i _
          rw [he i, pow_add]
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow, ht, one_pow, one_mul]
    exact (hfactor a r (fun i => (hsplit i).1)).trans
      (hfactor b s (fun i => (hsplit i).2)).symm
