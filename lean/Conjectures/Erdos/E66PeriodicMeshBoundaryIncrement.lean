import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

theorem Conjectures.Erdos.E66PeriodicMeshBoundaryIncrement : (by
    classical
    exact ∀ (m : ℕ) (Q : ℤ) (cut : ℕ → ℤ) (U : Finset ℤ)
      (weight : ℕ → ℤ → ℝ),
      0 < Q →
      (∀ s : ℕ, s < m → cut s ≤ cut (s + 1)) →
      ∀ (n : ℤ) (k : ℕ),
        let ker := fun (s : ℕ) (z : ℤ) => weight s (z % Q)
        let row := fun (r : ℤ) =>
          Finset.sum (Finset.range m) (fun s =>
            Finset.sum U (fun a =>
              if cut s ≤ r - a ∧ r - a < cut (s + 1) then ker s (r - a) else 0))
        row (n + (k : ℤ) * Q) - row n =
          Finset.sum (Finset.range (m + 1)) (fun s =>
            Finset.sum U (fun a =>
              if n < a + cut s ∧ a + cut s ≤ n + (k : ℤ) * Q then
                ((if s < m then ker s (n - a) else 0) -
                 (if 0 < s then ker (s - 1) (n - a) else 0))
              else 0))) := by
  classical
  intro m Q cut U weight hQ hcut n k ker row
  let upper := n + (k : ℤ) * Q
  have hstep : n ≤ upper :=
    le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg k) hQ.le)
  have hperiod (s : ℕ) (a : ℤ) : ker s (upper - a) = ker s (n - a) := by
    change weight s ((n + (k : ℤ) * Q - a) % Q) = weight s ((n - a) % Q)
    rw [add_sub_right_comm, Int.add_mul_emod_self_right]
  change row upper - row n = _
  simp only [row, Finset.sum_comm (s := Finset.range m) (t := U),
    Finset.sum_comm (s := Finset.range (m + 1)) (t := U), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  let boundary (s : ℕ) (w : ℝ) :=
    if n < a + cut s ∧ a + cut s ≤ upper then w else 0
  let value (s : ℕ) := ker s (n - a)
  have hcell (s : ℕ) (hs : s < m) :
      (if cut s ≤ upper - a ∧ upper - a < cut (s + 1) then ker s (upper - a) else 0) -
        (if cut s ≤ n - a ∧ n - a < cut (s + 1) then ker s (n - a) else 0) =
        boundary s (value s) - boundary (s + 1) (value s) := by
    have hordered := hcut s hs
    rw [hperiod]
    dsimp only [boundary, value]
    split_ifs <;> first | omega | simp
  have hright :
      (Finset.sum (Finset.range (m + 1))
        (fun s => boundary s (if s < m then value s else 0))) =
        Finset.sum (Finset.range m) (fun s => boundary s (value s)) := by
    rw [Finset.sum_range_succ]
    simp only [lt_irrefl, ite_false, boundary, ite_self, add_zero]
    exact Finset.sum_congr rfl (fun s hs => by rw [ite_eq_left (Finset.mem_range.mp hs)])
  have hleft :
      (Finset.sum (Finset.range (m + 1))
        (fun s => boundary s (if 0 < s then value (s - 1) else 0))) =
        Finset.sum (Finset.range m) (fun s => boundary (s + 1) (value s)) := by
    rw [Finset.sum_range_succ']
    simp [boundary]
  calc
    _ = Finset.sum (Finset.range m)
          (fun s => boundary s (value s) - boundary (s + 1) (value s)) :=
        Finset.sum_congr rfl (fun s hs => hcell s (Finset.mem_range.mp hs))
    _ = Finset.sum (Finset.range (m + 1))
          (fun s => boundary s (if s < m then value s else 0) -
            boundary s (if 0 < s then value (s - 1) else 0)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hright, hleft]
    _ = _ := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        dsimp only [boundary, value, upper]
        split_ifs with h <;> simp
