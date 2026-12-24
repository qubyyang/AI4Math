import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Choose.Basic

theorem Conjectures.Erdos.Hgt2LayerKraft : (∀ (C : Finset (List Bool)) (n k : ℕ),
  (∀ u ∈ C, ∀ v ∈ C, List.IsPrefix u v → u = v) →
  (∀ u ∈ C, u.length ≤ n) →
  (∑ u ∈ C, if u.count true ≤ k then (n-u.length).choose (k-u.count true) else 0) ≤
    n.choose k) := by
  classical
  intro C n k hcode hlen
  let w := fun p : List Bool =>
    if p.count true ≤ k then (n - p.length).choose (k - p.count true) else 0
  have branch (p : List Bool) (m : ℕ) (hm : p.length + m.succ = n) :
      w (p ++ [true]) + w (p ++ [false]) = w p := by
    simp only [w, List.length_append, List.count_append,
      show [true].length = 1 by rfl, show [false].length = 1 by rfl,
      show [true].count true = 1 by rfl, show [false].count true = 0 by rfl,
      Nat.add_zero, show n - (p.length + 1) = m by omega,
      show n - p.length = m.succ by omega]
    by_cases h : p.count true ≤ k
    · rw [ite_eq_left h, ite_eq_left h]
      by_cases ht : p.count true + 1 ≤ k
      · rw [ite_eq_left ht]
        have he : k - p.count true = (k - (p.count true + 1)).succ := by omega
        rw [he, Nat.choose_succ_succ]
      · rw [ite_eq_right ht, show k - p.count true = 0 by omega]
        simp
    · have ht : ¬ p.count true + 1 ≤ k := by omega
      simp only [ite_eq_right h, ite_eq_right ht, Nat.add_zero]
  have bound : ∀ (m : ℕ) (p : List Bool) (S : Finset (List Bool)),
      p.length + m = n → S ⊆ C → (∀ u ∈ S, List.IsPrefix p u) →
      (∑ u ∈ S, w u) ≤ w p := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro p S hm hS hp
      by_cases hmem : p ∈ S
      · have hs : S = {p} := by
          ext u
          rw [Finset.mem_singleton]
          constructor
          · intro hu
            exact (hcode p (hS hmem) u (hS hu) (hp u hu)).symm
          · rintro rfl
            exact hmem
        simp [hs]
      have longer (u : List Bool) (hu : u ∈ S) :
          ∃ (b : Bool) (t : List Bool), p ++ (b :: t) = u := by
        obtain ⟨s, hs⟩ := hp u hu
        cases s with
        | nil =>
          rw [List.append_nil] at hs
          exact False.elim (hmem (hs.symm ▸ hu))
        | cons b t => exact ⟨b, t, hs⟩
      cases m with
      | zero =>
        have hs : S = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro u hu
          have hl := hlen u (hS hu)
          obtain ⟨b, t, he⟩ := longer u hu
          rw [← he, List.length_append, List.length_cons] at hl
          omega
        simp [hs]
      | succ m =>
        let q := fun u => List.IsPrefix (p ++ [true]) u
        rw [← Finset.sum_filter_add_sum_filter_not S q w, ← branch p m hm]
        apply Nat.add_le_add
        · refine ih m (Nat.lt_succ_self m) (p ++ [true]) (S.filter q) ?_ ?_ ?_
          · simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          · exact fun _ hu => hS (Finset.mem_filter.mp hu).1
          · exact fun _ hu => (Finset.mem_filter.mp hu).2
        · refine ih m (Nat.lt_succ_self m) (p ++ [false]) (S.filter fun u => ¬ q u)
            ?_ ?_ ?_
          · simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          · exact fun _ hu => hS (Finset.mem_filter.mp hu).1
          · intro u hu
            obtain ⟨huS, hn⟩ := Finset.mem_filter.mp hu
            obtain ⟨b, t, he⟩ := longer u huS
            cases b with
            | false =>
              exact ⟨t, by simpa only [List.append_assoc, List.cons_append,
                List.nil_append] using he⟩
            | true =>
              exfalso
              apply hn
              exact ⟨t, by simpa only [List.append_assoc, List.cons_append,
                List.nil_append] using he⟩
  simpa [w] using bound n [] C (Nat.zero_add n) (fun _ hu => hu)
    (fun u _ => ⟨u, rfl⟩)
