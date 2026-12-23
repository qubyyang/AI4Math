import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomSeedC03aCat : (by classical exact ∀ {ι L : Type*} [Lattice L] [OrderBot L] (s : Finset ι) (U : ι → L) {x : L} (v : L → ℝ), s.sup U ≤ x → v ⊥ = 0 → (∀ a b, a ≤ x → b ≤ x → v (a ⊓ b) + v (a ⊔ b) = v a + v b) → (∀ a, a ≤ x → 0 ≤ v a) → v (s.sup U) ≤ ∑ i ∈ s, v (U i)) := by
  classical
  intro ι L _ _ s U x v hs hbot hmod hnonneg
  induction s using Finset.induction_on with
  | empty =>
    simp [hbot]
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hax : U a ≤ x := le_trans le_sup_left (by rwa [Finset.sup_insert] at hs)
    have hsx : s.sup U ≤ x := le_trans le_sup_right (by rwa [Finset.sup_insert] at hs)
    have hinfx : U a ⊓ s.sup U ≤ x := le_trans inf_le_left hax
    have hm := hmod (U a) (s.sup U) hax hsx
    have hn : 0 ≤ v (U a ⊓ s.sup U) := hnonneg _ hinfx
    have hih := ih hsx
    linarith
