import Mathlib

theorem Conjectures.CaccettaHaggkvist.ForcedReturnDichotomy : ((∀ (Point : Type) (arc : Point → Point → Prop) (q : ℕ) (u v c : Point), 3 ≤ q → (∀ a, ¬ arc a a) → arc u v → arc v c → ∀ p : ℕ → Point, p 0 = c → p (q - 1) = u → (∀ i < q - 1, arc (p i) (p (i + 1))) → (∀ s < q - 1, ¬ ∃ w : ℕ → Point, w 0 = c ∧ w s = u ∧ ∀ i < s, arc (w i) (w (i + 1))) → ((∃ size, 2 ≤ size ∧ size ≤ q ∧ ∃ visit : Fin size → Point, Function.Injective visit ∧ ∀ j, arc (visit j) (visit ⟨(j.val + 1) % size, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩)) ∨ (∃ visit : Fin (q + 1) → Point, Function.Injective visit ∧ ∀ j, arc (visit j) (visit ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩))))) := by
  classical
  intro Point arc q u v c hq hloop huv hvc p hp0 hpEnd hpStep _
  let w : ℕ → Point := fun i => if i < q then p i else if i = q then v else c
  have hw0 : w 0 = c := by
    have h : 0 < q := by omega
    simp [w, h, hp0]
  have hwEnd : w (q + 1) = c := by
    have h₁ : ¬ q + 1 < q := by omega
    have h₂ : q + 1 ≠ q := by omega
    simp [w, h₁, h₂]
  have hwStep : ∀ i < q + 1, arc (w i) (w (i + 1)) := by
    intro i hi
    by_cases h : i < q - 1
    · have h₁ : i < q := by omega
      have h₂ : i + 1 < q := by omega
      simpa [w, h₁, h₂] using hpStep i h
    · by_cases he : i = q - 1
      · subst i
        have h₁ : q - 1 < q := by omega
        have h₂ : q - 1 + 1 = q := by omega
        simpa [w, h₁, h₂, hpEnd] using huv
      · have heq : i = q := by omega
        subst i
        simpa [w, hwEnd] using hvc
  let P : ℕ → Prop := fun n =>
    0 < n ∧ ∃ f : ℕ → Point, f 0 = f n ∧ ∀ i < n, arc (f i) (f (i + 1))
  have hOriginal : P (q + 1) := ⟨by omega, w, hw0.trans hwEnd.symm, hwStep⟩
  have hex : ∃ n, P n := ⟨q + 1, hOriginal⟩
  let n := Nat.find hex
  have hnBound : n ≤ q + 1 := Nat.find_min' hex hOriginal
  have hnSpec : P n := Nat.find_spec hex
  obtain ⟨hnPos, f, hfEnd, hfStep⟩ := hnSpec
  have hnTwo : 2 ≤ n := by
    by_contra h
    have hnOne : n = 1 := by omega
    have ha := hfStep 0 hnPos
    rw [hnOne] at hfEnd
    change arc (f 0) (f 1) at ha
    rw [← hfEnd] at ha
    exact hloop _ ha
  let visit : Fin n → Point := fun j => f j.val
  have hDistinct : ∀ a b : ℕ, a < b → b < n → f a ≠ f b := by
    intro a b hab hbn heq
    have hlen : P (b - a) := by
      refine ⟨by omega, (fun t => f (a + t)), ?_, ?_⟩
      · have hsum : a + (b - a) = b := by omega
        simpa [hsum] using heq
      · intro i hi
        have hai : a + i < n := by omega
        simpa only [Nat.add_assoc] using hfStep (a + i) hai
    have hmin : n ≤ b - a := Nat.find_min' hex hlen
    omega
  have hInjective : Function.Injective visit := by
    intro a b hab
    change f a.val = f b.val at hab
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact False.elim (hDistinct _ _ h b.isLt hab)
    · exact h
    · exact False.elim (hDistinct _ _ h a.isLt hab.symm)
  have hCycle : ∀ j : Fin n, arc (visit j)
      (visit ⟨(j.val + 1) % n, Nat.mod_lt _ hnPos⟩) := by
    intro j
    change arc (f j.val) (f ((j.val + 1) % n))
    by_cases h : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt h]
      exact hfStep _ j.isLt
    · have hj := j.isLt
      have he : j.val + 1 = n := by omega
      have ha := hfStep _ hj
      rw [he, Nat.mod_self, hfEnd]
      rw [he] at ha
      exact ha
  have hResult : ∃ g : Fin n → Point, Function.Injective g ∧
      ∀ j, arc (g j) (g ⟨(j.val + 1) % n,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩) :=
    ⟨visit, hInjective, hCycle⟩
  by_cases h : n ≤ q
  · exact Or.inl ⟨n, hnTwo, h, hResult⟩
  · have he : n = q + 1 := by omega
    exact Or.inr (he ▸ hResult)
