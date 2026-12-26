import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Sum

theorem Conjectures.MolsTen.WhistPartnerRoundCount : (∀ (v r : ℕ), 0 < v → 0 < r → ∀ p : Fin r → Fin v → Fin v, (∀ t : Fin r, ∀ a : Fin v, p t a ≠ a) → (∀ t : Fin r, ∀ a : Fin v, p t (p t a) = a) → (∀ a b : Fin v, a ≠ b → ∃! t : Fin r, p t a = b) → r + 1 = v ∧ Even v) := by
  intro v r hv hr p hfree hinv hpartners
  constructor
  · let a : Fin v := ⟨0, hv⟩
    let partner : Option (Fin r) → Fin v
      | none => a
      | some t => p t a
    have hinj : Function.Injective partner := by
      intro x y h
      cases x with
      | none =>
          cases y with
          | none => rfl
          | some s =>
              change a = p s a at h
              exact (hfree s a h.symm).elim
      | some t =>
          cases y with
          | none =>
              change p t a = a at h
              exact (hfree t a h).elim
          | some s =>
              change p t a = p s a at h
              obtain ⟨u, _, hu⟩ := hpartners a (p t a) (fun heq => hfree t a heq.symm)
              exact congrArg some ((hu t rfl).trans (hu s h.symm).symm)
    have hsurj : Function.Surjective partner := by
      intro b
      by_cases hb : b = a
      · exact ⟨none, hb.symm⟩
      · obtain ⟨t, ht, _⟩ := hpartners a b (fun heq => hb heq.symm)
        exact ⟨some t, ht⟩
    simpa only [Fintype.card_option, Fintype.card_fin] using
      Fintype.card_congr (Equiv.ofBijective partner ⟨hinj, hsurj⟩)
  · let t : Fin r := ⟨0, hr⟩
    let e : {x : Fin v // x < p t x} ≃ {x : Fin v // ¬ x < p t x} :=
      { toFun := fun x => ⟨p t x.val, by
          change ¬ p t x.val < p t (p t x.val)
          rw [hinv t x.val]
          exact not_lt_of_ge (le_of_lt x.property)⟩
        invFun := fun x => ⟨p t x.val, by
          change p t x.val < p t (p t x.val)
          rw [hinv t x.val]
          exact lt_of_le_of_ne (le_of_not_gt x.property) (hfree t x.val)⟩
        left_inv := fun x => Subtype.ext (hinv t x.val)
        right_inv := fun x => Subtype.ext (hinv t x.val) }
    have hcard := Fintype.card_congr (Equiv.sumCompl (fun x : Fin v => x < p t x))
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    rw [← Fintype.card_congr e] at hcard
    exact ⟨Fintype.card {x : Fin v // x < p t x}, hcard.symm⟩
