import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomSeedC03bCoh : (by classical exact ∀ {ι L : Type*} [Lattice L] [OrderBot L] (s : Finset ι) (U : ι → L), s.SupIndep U → ∀ {x : L} (v : L → ℝ), s.sup U ≤ x → v ⊥ = 0 → (∀ a b, a ≤ x → b ≤ x → v (a ⊓ b) + v (a ⊔ b) = v a + v b) → v (s.sup U) = ∑ i ∈ s, v (U i)) := by
  classical
  intro ι L _ _ s U hIndep x v hs hbot hmod
  induction s using Finset.induction_on with
  | empty =>
    simp [hbot]
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hIndep_s : s.SupIndep U := hIndep.subset (Finset.subset_insert a s)
    have hdisj : Disjoint (U a) (s.sup U) :=
      hIndep (Finset.subset_insert a s) (Finset.mem_insert_self a s) ha
    have hax : U a ≤ x := le_trans le_sup_left (by rwa [Finset.sup_insert] at hs)
    have hsx : s.sup U ≤ x := le_trans le_sup_right (by rwa [Finset.sup_insert] at hs)
    have hm := hmod (U a) (s.sup U) hax hsx
    rw [disjoint_iff.mp hdisj, hbot, zero_add] at hm
    rw [hm, ih hIndep_s hsx]
