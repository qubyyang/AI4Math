import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Prod

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusOrbitGluingSupport : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] (J : I → Type) [∀ i, Nonempty (J i)]
      (t : ∀ i, J i → kˣ) (U : I → Submodule k (k × k)),
      (∀ i x, (x ∈ U i ↔ (∀ j, x.1 = (t i j).val * x.2))) →
      (∀ i, Module.finrank k (U i) ≤ 1) ∧
      ((∀ i, U i ≠ ⊥) ↔ (∃ a : I → kˣ, ∀ i j, t i j = a i)) ∧
      (∀ i, ∀ j l, t i j ≠ t i l → U i = ⊥) ∧
      (∀ i, U i ≠ ⊥ → ∃ e : ↥(U i) ≃ₗ[k] k, ∀ x, e x = x.val.2) ∧
      ∀ (F : Finset I → k),
        (∀ i, U i = ⊥ → ∀ S : Finset I, F (insert i S) = F S) →
        (∑ S : Finset I, (-1 : k) ^ S.card * F S) ≠ 0 →
        ∃ a : I → kˣ, ∀ i j, t i j = a i) := by
  classical
  intro k I _ _ J _ t U hU
  let j₀ (i : I) : J i := Classical.choice (inferInstance : Nonempty (J i))
  let p (i : I) : ↥(U i) →ₗ[k] k := (LinearMap.snd k k k).comp (U i).subtype
  have hp (i : I) : Function.Injective (p i) := by
    intro x y hxy
    change x.val.2 = y.val.2 at hxy
    apply Subtype.ext
    apply Prod.ext
    · rw [(hU i x.val).mp x.property (j₀ i), (hU i y.val).mp y.property (j₀ i), hxy]
    · exact hxy
  have hconstant (i : I) (hi : U i ≠ ⊥) (j : J i) : t i j = t i (j₀ i) := by
    obtain ⟨x, hx, hxne⟩ := (U i).ne_bot_iff.mp hi
    have heq (l : J i) : x.1 = (t i l).val * x.2 := (hU i x).mp hx l
    have hsecond : x.2 ≠ 0 := by
      intro hzero
      apply hxne
      apply Prod.ext
      · change x.1 = 0
        rw [heq (j₀ i), hzero, mul_zero]
      · exact hzero
    exact Units.ext (mul_right_cancel₀ hsecond ((heq j).symm.trans (heq (j₀ i))))
  have hgraph (i : I) (a : kˣ) (ha : ∀ j : J i, t i j = a) (y : k) :
      (a.val * y, y) ∈ U i := by
    apply (hU i _).mpr
    intro j
    change a.val * y = (t i j).val * y
    rw [ha j]
  have hsupport : (∀ i, U i ≠ ⊥) ↔ (∃ a : I → kˣ, ∀ i j, t i j = a i) := by
    constructor
    · intro hi
      exact ⟨fun i => t i (j₀ i), fun i => hconstant i (hi i)⟩
    · rintro ⟨a, ha⟩ i hi
      have hz : ((a i).val * 1, 1) = (0 : k × k) :=
        (U i).eq_bot_iff.mp hi _ (hgraph i (a i) (ha i) 1)
      exact (one_ne_zero : (1 : k) ≠ 0) (congrArg Prod.snd hz)
  refine ⟨?_, hsupport, ?_, ?_, ?_⟩
  · intro i
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective (hp i)
  · intro i j l hjl
    by_contra hi
    exact hjl ((hconstant i hi j).trans (hconstant i hi l).symm)
  · intro i hi
    have hs : Function.Surjective (p i) := by
      intro y
      exact ⟨⟨((t i (j₀ i)).val * y, y), hgraph i (t i (j₀ i)) (hconstant i hi) y⟩, rfl⟩
    exact ⟨LinearEquiv.ofBijective (p i) ⟨hp i, hs⟩, fun x => rfl⟩
  · intro F hF hsum
    apply hsupport.mp
    intro i hbot
    apply hsum
    let s : Finset I := Finset.univ.erase i
    have hi : i ∉ s := Finset.notMem_erase _ _
    have hinsert : insert i s = (Finset.univ : Finset I) :=
      Finset.insert_erase (Finset.mem_univ i)
    have hsplit :
        (∑ S : Finset I, (-1 : k) ^ S.card * F S) =
          (∑ S ∈ s.powerset, (-1 : k) ^ S.card * F S) +
            ∑ S ∈ s.powerset, (-1 : k) ^ (insert i S).card * F (insert i S) := by
      simpa only [hinsert, Finset.powerset_univ] using
        (Finset.sum_powerset_insert hi (fun S => (-1 : k) ^ S.card * F S))
    rw [hsplit, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro S hS
    have hiS : i ∉ S := fun hm => hi ((Finset.mem_powerset.mp hS) hm)
    simp only [Finset.card_insert_of_notMem hiS, hF i hbot S, pow_succ, mul_neg_one,
      neg_mul, add_neg_cancel]
