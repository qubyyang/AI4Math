import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusContactOpenCoordinate : (by
  classical
  exact
    ∀ (k : Type) [Field k] (F B C L G d : k),
      d ≠ 0 →
      let P := fun x y w : k => F+B*x+C*y+L*w+G*y^2+d*(x*w+y^3)
      let U := {p : k × k × k // L+d*p.1 ≠ 0 ∧ P p.1 p.2.1 p.2.2 ≠ 0}
      (∃ e : U ≃ kˣ × k × kˣ, ∀ p, (e p).1.val = L+d*p.val.1 ∧
        (e p).2.1 = p.val.2.1 ∧ (e p).2.2.val = P p.val.1 p.val.2.1 p.val.2.2) ∧
      ∃ s : Finset k, s.card ≤ 3 ∧ ∀ y w, (P (-L/d) y w = 0 ↔ y ∈ s)) := by
  classical
  intro k _ F B C L G d hd P U
  let A (x y : k) : k := F + B * x + C * y + G * y ^ 2 + d * y ^ 3
  have hP (x y w : k) : P x y w = A x y + (L + d * x) * w := by
    dsimp [P, A]
    ring
  let xOf (u : k) : k := (u - L) / d
  have hx (u : k) : L + d * xOf u = u := by
    change L + d * ((u - L) / d) = u
    rw [mul_comm d, div_mul_cancel₀ _ hd]
    ring
  have hx' (x : k) : xOf (L + d * x) = x := by
    change (L + d * x - L) / d = x
    rw [show L + d * x - L = d * x by ring, mul_div_cancel_left₀ x hd]
  constructor
  · let wOf (u y v : k) : k := (v - A (xOf u) y) / u
    have hEval (u y v : k) (hu : u ≠ 0) : P (xOf u) y (wOf u y v) = v := by
      rw [hP, hx]
      change A (xOf u) y + u * ((v - A (xOf u) y) / u) = v
      rw [mul_comm u, div_mul_cancel₀ _ hu]
      ring
    have hw (x y w : k) (h : L + d * x ≠ 0) :
        wOf (L + d * x) y (P x y w) = w := by
      change (P x y w - A (xOf (L + d * x)) y) / (L + d * x) = w
      rw [hx', hP, show A x y + (L + d * x) * w - A x y = (L + d * x) * w by ring,
        mul_div_cancel_left₀ w h]
    let toFun (p : U) : kˣ × k × kˣ :=
      (Units.mk0 (L + d * p.val.1) p.property.1, p.val.2.1,
        Units.mk0 (P p.val.1 p.val.2.1 p.val.2.2) p.property.2)
    let invFun (t : kˣ × k × kˣ) : U :=
      ⟨(xOf t.1.val, t.2.1, wOf t.1.val t.2.1 t.2.2.val),
        ⟨(hx t.1.val).trans_ne t.1.ne_zero,
          (hEval t.1.val t.2.1 t.2.2.val t.1.ne_zero).trans_ne t.2.2.ne_zero⟩⟩
    let e : U ≃ kˣ × k × kˣ :=
      { toFun := toFun
        invFun := invFun
        left_inv := by
          intro p
          apply Subtype.ext
          apply Prod.ext
          · exact hx' p.val.1
          · apply Prod.ext
            · rfl
            · exact hw p.val.1 p.val.2.1 p.val.2.2 p.property.1
        right_inv := by
          intro t
          apply Prod.ext
          · apply Units.ext
            exact hx t.1.val
          · apply Prod.ext
            · rfl
            · apply Units.ext
              exact hEval t.1.val t.2.1 t.2.2.val t.1.ne_zero }
    exact ⟨e, fun p => ⟨rfl, rfl, rfl⟩⟩
  · have hzero : L + d * (-L / d) = 0 := by
      simpa only [xOf, zero_sub] using hx 0
    let q : Polynomial k :=
      Polynomial.C (F + B * (-L / d)) + Polynomial.C C * Polynomial.X ^ 1 +
        Polynomial.C G * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X ^ 3
    have hq3 : q.coeff 3 = d := by
      simp [q, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have hq : q ≠ 0 := by
      intro h
      apply hd
      rw [← hq3, h, Polynomial.coeff_zero]
    have hdegree : q.natDegree ≤ 3 := by
      dsimp only [q]
      refine Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_add_le_of_degree_le
          (Polynomial.natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_
      · simpa only [Polynomial.natDegree_C] using (show (0 : ℕ) ≤ 3 by decide)
      · exact (Polynomial.natDegree_C_mul_X_pow_le C 1).trans (by decide)
      · exact (Polynomial.natDegree_C_mul_X_pow_le G 2).trans (by decide)
      · exact Polynomial.natDegree_C_mul_X_pow_le d 3
    refine ⟨q.roots.toFinset,
      (Multiset.toFinset_card_le q.roots).trans ((Polynomial.card_roots' q).trans hdegree), ?_⟩
    intro y w
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def,
      hP, hzero, zero_mul, add_zero]
    simp only [q, A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, pow_one]
