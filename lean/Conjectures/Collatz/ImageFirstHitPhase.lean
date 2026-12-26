import Mathlib

theorem Conjectures.Collatz.ImageFirstHitPhase : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun h x => (V h x, J h x); let F : ℕ → ℕ → Prop := fun x a => V a x = 1 ∧ ∀ j : ℕ, j < a → V j x ≠ 1; ∀ x y a b h : ℕ, 0 < x → 0 < y → F x a → F y b → a < b → (P h x = P h y ↔ b ≤ h + 1 ∧ a + 2 * J b y = b + 2 * J a x))) := by
  intro T V J P F x y a b h _ _ hx hy hab
  change (V a x = 1 ∧ ∀ j : ℕ, j < a → V j x ≠ 1) at hx
  change (V b y = 1 ∧ ∀ j : ℕ, j < b → V j y ≠ 1) at hy
  have vStep (n u : ℕ) : V (n + 1) u = T (V n u) := rfl
  have tOne : T 1 = 2 := rfl
  have tTwo : T 2 = 1 := rfl
  have preimage (z : ℕ) (hz : T z = 1) : z = 2 := by
    change (if z % 2 = 0 then z / 2 else (3 * z + 1) / 2) = 1 at hz
    split at hz <;> omega
  have jStep (n u : ℕ) :
      J (n + 1) u = J n u + (if V n u % 2 = 1 then 1 else 0) := by
    change ((Finset.range (n + 1)).filter (fun i => V i u % 2 = 1)).card =
      ((Finset.range n).filter (fun i => V i u % 2 = 1)).card +
        (if V n u % 2 = 1 then 1 else 0)
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases ho : V n u % 2 = 1
    · simp only [ho, if_true]
      apply Finset.card_insert_of_notMem
      intro hn
      exact Finset.notMem_range_self (Finset.mem_filter.mp hn).1
    · simp only [ho, if_false, Nat.add_zero]
  have jOne (u n : ℕ) (hv : V n u = 1) : J (n + 1) u = J n u + 1 := by
    rw [jStep, hv] <;> rfl
  have jTwo (u n : ℕ) (hv : V n u = 2) : J (n + 1) u = J n u := by
    rw [jStep, hv] <;> rfl
  have advance (m : ℕ) (he : P m x = P m y) (n : ℕ) (hmn : m ≤ n) :
      P n x = P n y := by
    induction n, hmn using Nat.le_induction with
    | base => exact he
    | succ n _ ih =>
      have hv : V n x = V n y := congrArg Prod.fst ih
      have hj : J n x = J n y := congrArg Prod.snd ih
      apply Prod.ext
      · change V (n + 1) x = V (n + 1) y
        rw [vStep, vStep, hv]
      · change J (n + 1) x = J (n + 1) y
        rw [jStep, jStep, hv, hj]
  have phase (u c : ℕ) (hc : V c u = 1) (n : ℕ) (hcn : c ≤ n) :
      (V n u = 1 ∧ c + 2 * J n u = n + 2 * J c u) ∨
      (V n u = 2 ∧ c + 2 * J n u = n + 2 * J c u + 1) := by
    induction n, hcn using Nat.le_induction with
    | base => exact Or.inl ⟨hc, rfl⟩
    | succ n _ ih =>
      rcases ih with ⟨hv, hj⟩ | ⟨hv, hj⟩
      · right
        constructor
        · rw [vStep, hv, tOne]
        · rw [jOne u n hv]
          omega
      · left
        constructor
        · rw [vStep, hv, tTwo]
        · rw [jTwo u n hv]
          omega
  constructor
  · intro he
    constructor
    · by_cases hha : h < a
      · have hva : V a x = V a y := congrArg Prod.fst (advance h he a hha.le)
        exact (hy.2 a hab (hva.symm.trans hx.1)).elim
      · by_contra hbound
        have hb : h + 1 < b := by omega
        have hv : V h x = V h y := congrArg Prod.fst he
        rcases phase x a hx.1 h (Nat.le_of_not_gt hha) with ⟨hvx, _⟩ | ⟨hvx, _⟩
        · exact hy.2 h (by omega) (hv.symm.trans hvx)
        · have hvy : V h y = 2 := hv.symm.trans hvx
          apply hy.2 (h + 1) hb
          rw [vStep, hvy, tTwo]
    · let s := max h b
      have hhs : h ≤ s := le_max_left h b
      have hbs : b ≤ s := le_max_right h b
      have has : a ≤ s := le_trans hab.le hbs
      have hes := advance h he s hhs
      have hv : V s x = V s y := congrArg Prod.fst hes
      have hj : J s x = J s y := congrArg Prod.snd hes
      rcases phase x a hx.1 s has with ⟨hvx, hjx⟩ | ⟨hvx, hjx⟩ <;>
        rcases phase y b hy.1 s hbs with ⟨hvy, hjy⟩ | ⟨hvy, hjy⟩ <;> omega
  · rintro ⟨hbh, hj⟩
    let p := b - 1
    have hp : p + 1 = b := by dsimp [p]; omega
    have hap : a ≤ p := by omega
    have hph : p ≤ h := by omega
    have hvy : V p y = 2 := by
      apply preimage
      rw [← vStep, hp]
      exact hy.1
    have hjy : J b y = J p y := by rw [← hp, jTwo y p hvy]
    apply advance p _ h hph
    rcases phase x a hx.1 p hap with ⟨_, hjx⟩ | ⟨hvx, hjx⟩
    · omega
    · apply Prod.ext
      · exact hvx.trans hvy.symm
      · change J p x = J p y
        omega
