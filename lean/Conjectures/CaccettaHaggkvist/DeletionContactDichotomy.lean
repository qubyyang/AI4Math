import Mathlib

theorem Conjectures.CaccettaHaggkvist.DeletionContactDichotomy : ((∀ (Point : Type) (arc : Point → Point → Prop) (C : Point → Prop), (∃ a : Point, ¬ C a) → (∀ a z x y : Point, C z → arc z a → C x → C y → x ≠ y → arc a x → arc a y → (∀ w : Point, C w → arc w a → w = z) ∧ (∀ w : Point, C w → arc a w → w = x ∨ w = y)) → (∀ R : Point → Prop, (∀ t : Point, C t → R t) → (∃ a : Point, ¬ R a) → ∃ a : Point, ¬ R a ∧ ∃ x y : Point, x ≠ y ∧ R x ∧ R y ∧ arc a x ∧ arc a y) → (∃ a : Point, ¬ C a ∧ ∃ z x y : Point, C z ∧ C x ∧ C y ∧ arc z a ∧ arc a x ∧ arc a y ∧ x ≠ y ∧ (∀ w : Point, C w → arc w a → w = z) ∧ (∀ w : Point, C w → arc a w → w = x ∨ w = y)) ∨ ((∃ a : Point, ¬ C a ∧ (∀ z : Point, C z → ¬ arc z a) ∧ ∃ x y : Point, C x ∧ C y ∧ x ≠ y ∧ arc a x ∧ arc a y) ∧ ∀ a : Point, ¬ C a → ∃ steps : ℕ, ∃ path : ℕ → Point, path 0 = a ∧ (∀ i : ℕ, i ≤ steps → ¬ C (path i)) ∧ (∀ i : ℕ, i < steps → arc (path i) (path (i + 1))) ∧ (∀ z : Point, C z → ¬ arc z (path steps))))) := by
  classical
  intro Point arc C hproper hcontact hdelete
  by_cases hleft : ∃ a : Point, ¬ C a ∧ ∃ z x y : Point,
      C z ∧ C x ∧ C y ∧ arc z a ∧ arc a x ∧ arc a y ∧ x ≠ y
  · obtain ⟨a, ha, z, x, y, hz, hx, hy, hza, hax, hay, hxy⟩ := hleft
    exact Or.inl ⟨a, ha, z, x, y, hz, hx, hy, hza, hax, hay, hxy,
      hcontact a z x y hz hza hx hy hxy hax hay⟩
  · have noIncoming (a x y : Point) (ha : ¬ C a) (hx : C x) (hy : C y)
        (hxy : x ≠ y) (hax : arc a x) (hay : arc a y) :
        ∀ z : Point, C z → ¬ arc z a := by
      intro z hz hza
      exact hleft ⟨a, ha, z, x, y, hz, hx, hy, hza, hax, hay, hxy⟩
    right
    constructor
    · obtain ⟨a, ha, x, y, hxy, hx, hy, hax, hay⟩ :=
        hdelete C (fun _ ht => ht) hproper
      exact ⟨a, ha, noIncoming a x y ha hx hy hxy hax hay, x, y, hx, hy, hxy, hax, hay⟩
    · let Good (a : Point) : Prop :=
        ∃ steps : ℕ, ∃ path : ℕ → Point, path 0 = a ∧
          (∀ i : ℕ, i ≤ steps → ¬ C (path i)) ∧
          (∀ i : ℕ, i < steps → arc (path i) (path (i + 1))) ∧
          (∀ z : Point, C z → ¬ arc z (path steps))
      have prepend (a b : Point) (ha : ¬ C a) (hab : arc a b)
          (hb : Good b) : Good a := by
        obtain ⟨n, p, hp, hout, harc, hend⟩ := hb
        let q : ℕ → Point
          | 0 => a
          | i + 1 => p i
        refine ⟨n + 1, q, rfl, ?_, ?_, hend⟩
        · intro i hi
          cases i with
          | zero => exact ha
          | succ i => exact hout i (by omega)
        · intro i hi
          cases i with
          | zero =>
            change arc a (p 0)
            rw [hp]
            exact hab
          | succ i => exact harc i (by omega)
      intro a ha
      change Good a
      by_contra hbad
      let R (t : Point) : Prop := C t ∨ Good t
      have haR : ¬ R a := fun h => h.elim ha hbad
      obtain ⟨b, hb, x, y, hxy, hx, hy, hbx, hby⟩ :=
        hdelete R (fun _ ht => Or.inl ht) ⟨a, haR⟩
      have hbC : ¬ C b := fun h => hb (Or.inl h)
      have contactC (t : Point) (ht : R t) (hbt : arc b t) : C t := by
        rcases ht with ht | ht
        · exact ht
        · exact False.elim (hb (Or.inr (prepend b t hbC hbt ht)))
      have hend := noIncoming b x y hbC (contactC x hx hbx) (contactC y hy hby) hxy hbx hby
      have hbGood : Good b := by
        refine ⟨0, fun _ => b, rfl, (fun _ _ => hbC), ?_, hend⟩
        intro i hi
        omega
      exact hb (Or.inr hbGood)
