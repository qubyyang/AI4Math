import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundProductCard : (∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H], Nat.card (ConjClasses (G × H)) = Nat.card (ConjClasses G) * Nat.card (ConjClasses H)) := by
  intro G H _ _ _ _
  rw [← Nat.card_prod]
  refine Nat.card_congr ?_
  refine
    { toFun := fun c => (ConjClasses.map (MonoidHom.fst G H) c, ConjClasses.map (MonoidHom.snd G H) c)
      invFun := fun p => Quotient.liftOn₂ p.1 p.2 (fun g h => ConjClasses.mk (g, h)) ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro g₁ h₁ g₂ h₂ hg hh
    rw [ConjClasses.mk_eq_mk_iff_isConj] at *
    obtain ⟨u, hu⟩ := isConj_iff.mp hg
    obtain ⟨v, hv⟩ := isConj_iff.mp hh
    exact isConj_iff.mpr ⟨(u, v), Prod.ext hu hv⟩
  · intro c
    refine Quot.inductionOn c fun ⟨g, h⟩ => ?_
    rfl
  · intro ⟨c₁, c₂⟩
    refine Quot.inductionOn c₁ fun g => Quot.inductionOn c₂ fun h => ?_
    rfl
