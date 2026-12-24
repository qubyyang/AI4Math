import Mathlib.GroupTheory.OrderOfElement

theorem Conjectures.CenterManuscripts.LocalCosetWitnessBound : (by
  classical
  exact ∀ (G : Type) [AddCommGroup G] (m : ℕ), 0 < m → ∀ (g x : G) (B : Finset G) (τ : G → Prop), addOrderOf g = 0 → (∀ u v : G, τ (u + m • v) ↔ τ u) → τ x → ∃ k : ℕ, k ≤ B.card ∧ τ (x + m • (k • g)) ∧ x + m • (k • g) ∉ B) := by
  classical
  intro G _ m hm g x B τ hg hperiod hx
  let f (k : ℕ) := x + m • (k • g)
  have hinj : Function.Injective f := by
    intro i j hij
    have heq : m • (i • g) = m • (j • g) := add_left_cancel hij
    rw [← mul_nsmul, ← mul_nsmul, Nat.mul_comm i m, Nat.mul_comm j m] at heq
    exact Nat.eq_of_mul_eq_mul_left hm ((nsmul_inj_iff_of_addOrderOf_eq_zero hg).mp heq)
  by_contra h
  have hmem : ∀ k < B.card + 1, f k ∈ B := by
    intro k hk
    by_contra hout
    exact h ⟨k, Nat.le_of_lt_succ hk, (hperiod x (k • g)).mpr hx, hout⟩
  exact Nat.not_succ_le_self B.card
    (Finset.le_card_of_inj_on_range f hmem (fun _ _ _ _ hij => hinj hij))
