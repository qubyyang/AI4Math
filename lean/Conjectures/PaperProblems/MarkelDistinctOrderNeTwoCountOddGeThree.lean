import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Ring.Parity
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.SetTheory.Cardinal.NatCard

theorem Conjectures.PaperProblems.MarkelDistinctOrderNeTwoCountOddGeThree : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {x : G // orderOf x ≠ 2}) ∧ 3 ≤ Nat.card {x : G // orderOf x ≠ 2}) := by
  intro G _ _ _ hdist
  classical
  let A := {x : G // orderOf x ≠ 2}
  change Odd (Nat.card A) ∧ 3 ≤ Nat.card A
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : A := ⟨1, by simp⟩
  let f : A → A := fun x => ⟨x.val⁻¹, by simpa only [orderOf_inv] using x.property⟩
  have hiter : (f^[2 ^ 1]) = id := by
    funext x
    change f (f x) = x
    apply Subtype.ext
    exact inv_inv x.val
  have hfixed : Fintype.card (Function.fixedPoints f) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨e, Function.mem_fixedPoints_iff.mpr ?_⟩, ?_⟩
    · apply Subtype.ext
      exact inv_one
    · intro y
      have hy := Function.mem_fixedPoints_iff.mp y.property
      have hi : (y.val.val)⁻¹ = y.val.val := congrArg (fun x : A => x.val) hy
      have hsq : y.val.val ^ 2 = 1 := by
        calc
          y.val.val ^ 2 = y.val.val * y.val.val := pow_two _
          _ = y.val.val * (y.val.val)⁻¹ := congrArg (fun t => y.val.val * t) hi.symm
          _ = 1 := mul_inv_cancel _
      have h1 : y.val.val = 1 := by
        by_contra hn
        exact y.val.property (orderOf_eq_prime hsq hn)
      exact Subtype.ext (Subtype.ext h1)
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hiter
  rw [hfixed] at hmod
  have hodd : Odd (Nat.card A) := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.odd_iff.mpr hmod
  have hex : ∃ z : G, z ≠ z⁻¹ := by
    by_contra hn
    have hall (a : G) : a = a⁻¹ := by
      by_contra ha
      exact hn ⟨a, ha⟩
    have hcomm (a b : G) : a * b = b * a := by
      calc
        a * b = (a * b)⁻¹ := hall _
        _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
        _ = b * a := by rw [← hall a, ← hall b]
    have hc (a : G) : Nat.card (ConjClasses.mk a).carrier = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      refine ⟨⟨a, ConjClasses.mem_carrier_mk⟩, ?_⟩
      intro x
      apply Subtype.ext
      have hx := ConjClasses.mem_carrier_iff_mk_eq.mp x.property
      obtain ⟨c, h⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx)
      change x.val = a
      calc
        x.val = c * x.val * c⁻¹ := by rw [hcomm c x.val, mul_assoc, mul_inv_cancel, mul_one]
        _ = a := h
    obtain ⟨z, hz⟩ := exists_ne (1 : G)
    have hmk := hdist (ConjClasses.mk z) (ConjClasses.mk (1 : G)) ((hc z).trans (hc 1).symm)
    exact hz (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))
  obtain ⟨z, hz⟩ := hex
  have hzorder : orderOf z ≠ 2 := by
    intro h
    have hzpow := pow_orderOf_eq_one z
    rw [h, pow_two] at hzpow
    exact hz (eq_inv_of_mul_eq_one_left hzpow)
  let a : A := ⟨z, hzorder⟩
  haveI : Nontrivial A := ⟨⟨a, e, fun h => hz (by
    have hz1 : z = 1 := congrArg (fun x : A => x.val) h
    simp [hz1])⟩⟩
  have hlt : 1 < Nat.card A := Finite.one_lt_card
  refine ⟨hodd, ?_⟩
  obtain ⟨k, hk⟩ := hodd
  omega
