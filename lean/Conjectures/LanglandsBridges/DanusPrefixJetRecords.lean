import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.CompleteLattice.Finset

theorem Conjectures.LanglandsBridges.DanusPrefixJetRecords : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (f : ℕ → V →ₗ[k] (Fin 4 → k)) (m : ℕ),
      let W := fun n => ⨅ i ∈ Finset.range n, LinearMap.ker (f i)
      let S := (Finset.range m).filter (fun i => W (i+1) ≠ W i)
      S.card ≤ Module.finrank k V ∧
        ∀ n ≤ m, W n = ⨅ i ∈ S ∩ Finset.range n, LinearMap.ker (f i)) := by
  classical
  intro k V _ _ _ _ f m
  let W : ℕ → Submodule k V := fun n => ⨅ i ∈ Finset.range n, LinearMap.ker (f i)
  let records : ℕ → Finset ℕ := fun n =>
    (Finset.range n).filter (fun i => W (i + 1) ≠ W i)
  change (records m).card ≤ Module.finrank k V ∧
    ∀ n ≤ m, W n = ⨅ i ∈ records m ∩ Finset.range n, LinearMap.ker (f i)
  have step (n : ℕ) : W (n + 1) = LinearMap.ker (f n) ⊓ W n := by
    simp only [W, Finset.range_add_one, Finset.iInf_insert]
  have recordsStep (n : ℕ) :
      records (n + 1) = if W (n + 1) ≠ W n then insert n (records n) else records n := by
    simp only [records, Finset.range_add_one, Finset.filter_insert]
  have prefixInvariant (n : ℕ) :
      (records n).card + Module.finrank k (W n) ≤ Module.finrank k V ∧
        W n = ⨅ i ∈ records n, LinearMap.ker (f i) := by
    induction n with
    | zero =>
        simpa [records, W] using (Submodule.finrank_le (W 0))
    | succ n ih =>
        by_cases h : W (n + 1) ≠ W n
        · have hle : W (n + 1) ≤ W n := by
            rw [step n]
            exact inf_le_right
          have hdrop : Module.finrank k (W (n + 1)) < Module.finrank k (W n) :=
            Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle h)
          have hn : n ∉ records n := by
            intro hi
            exact Finset.notMem_range_self (Finset.mem_of_mem_filter n hi)
          have hrecords : records (n + 1) = insert n (records n) := by
            simp [recordsStep n, h]
          constructor
          · rw [hrecords, Finset.card_insert_of_notMem hn, add_right_comm, add_assoc]
            exact (Nat.add_le_add_left (Nat.succ_le_of_lt hdrop) _).trans ih.1
          · rw [step n, hrecords, Finset.iInf_insert, ← ih.2]
        · have heq : W (n + 1) = W n := Classical.byContradiction h
          have hrecords : records (n + 1) = records n := by
            simp [recordsStep n, h]
          rw [hrecords, heq]
          exact ih
  refine ⟨(Nat.le_add_right _ _).trans (prefixInvariant m).1, ?_⟩
  intro n hn
  have hrange : Finset.range m ∩ Finset.range n = Finset.range n :=
    Finset.inter_eq_right.mpr (Finset.range_mono hn)
  have hrestrict : records m ∩ Finset.range n = records n := by
    simp only [records, Finset.filter_inter, hrange]
  rw [hrestrict]
  exact (prefixInvariant n).2
