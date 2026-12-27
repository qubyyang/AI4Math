import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

theorem Conjectures.PaperProblems.MarkelDistinctNonInvolutionCountOddGeThree : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {x : G // ¬ (x ≠ 1 ∧ x ^ 2 = 1)}) ∧ 3 ≤ Nat.card {x : G // ¬ (x ≠ 1 ∧ x ^ 2 = 1)}) := by
  intro G _ _ _ hdist
  classical
  have selfInv (x : G) : x⁻¹ = x ↔ x ^ 2 = 1 := by
    rw [inv_eq_iff_mul_eq_one, pow_two]
  have hex : ∃ x : G, x ^ 2 ≠ 1 := by
    by_contra h
    have allInv (x : G) : x⁻¹ = x := by
      apply (selfInv x).2
      by_contra hx
      exact h ⟨x, hx⟩
    have hcomm (x y : G) : x * y = y * x := by
      calc
        x * y = (x * y)⁻¹ := (allInv _).symm
        _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
        _ = y * x := by rw [allInv y, allInv x]
    have hconj {x y : G} (hxy : ConjClasses.mk x = ConjClasses.mk y) : x = y := by
      obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
      calc
        x = g * x * g⁻¹ := by rw [hcomm g x, mul_assoc, mul_inv_cancel, mul_one]
        _ = y := hg
    have hsingleton (y : G) : (ConjClasses.mk y).carrier = {y} := by
      ext x
      rw [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_singleton_iff]
      exact ⟨hconj, congrArg ConjClasses.mk⟩
    obtain ⟨z, hz⟩ := exists_ne (1 : G)
    apply hz
    apply hconj
    apply hdist
    simp only [Nat.card_coe_set_eq, hsingleton, Set.ncard_singleton]
  let A := {x : G // ¬ (x ≠ 1 ∧ x ^ 2 = 1)}
  let C := {x : A // x.val = (1 : G)}
  let B := {x : A // x.val ≠ (1 : G)}
  let oneA : A := ⟨1, by simp⟩
  have hcard : Nat.card A = Nat.card C + Nat.card B := by
    calc
      Nat.card A = Nat.card (C ⊕ B) :=
        (Nat.card_congr (Equiv.sumCompl (fun x : A => x.val = (1 : G)))).symm
      _ = Nat.card C + Nat.card B := Nat.card_sum
  letI : Nonempty C := ⟨⟨oneA, rfl⟩⟩
  letI : Subsingleton C :=
    ⟨fun x y => Subtype.ext (Subtype.ext (x.property.trans y.property.symm))⟩
  have hC : Nat.card C = 1 := Nat.card_unique
  have hnonsq (x : B) : x.val.val ^ 2 ≠ 1 :=
    fun h => x.val.property ⟨x.property, h⟩
  let f (x : B) : B :=
    ⟨⟨x.val.val⁻¹, fun h => hnonsq x (by
      have hi := (selfInv x.val.val⁻¹).2 h.2
      rw [inv_inv] at hi
      exact (selfInv _).1 hi.symm)⟩, fun h => x.property (inv_eq_one.mp h)⟩
  have hf (x : B) : f x ≠ x := by
    intro h
    have he : x.val.val⁻¹ = x.val.val := congrArg (fun y : B => y.val.val) h
    exact hnonsq x ((selfInv _).1 he)
  have hff (x : B) : f (f x) = x := by
    apply Subtype.ext
    apply Subtype.ext
    exact inv_inv _
  letI : Fintype B := Fintype.ofFinite B
  have hsum : ∑ _x ∈ (Finset.univ : Finset B), (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ => f x) ?_ ?_ ?_ ?_
    · intros
      decide
    · exact fun x _ _ => hf x
    · exact fun x _ => Finset.mem_univ (f x)
    · exact fun x _ => hff x
  have heven : Even (Nat.card B) := by
    apply ZMod.natCast_eq_zero_iff_even.mp
    simpa only [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] using hsum
  obtain ⟨z, hz⟩ := hex
  have hz1 : z ≠ 1 := by
    intro h
    apply hz
    simp [h]
  letI : Nonempty B := ⟨⟨⟨z, fun h => hz h.2⟩, hz1⟩⟩
  have hpos : 0 < Nat.card B := Nat.card_pos
  obtain ⟨k, hk⟩ := heven
  change Odd (Nat.card A) ∧ 3 ≤ Nat.card A
  rw [hcard, hC]
  exact ⟨⟨k, by omega⟩, by omega⟩
