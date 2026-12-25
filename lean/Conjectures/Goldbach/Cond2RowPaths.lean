import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

theorem Conjectures.Goldbach.Cond2RowPaths : (∀ (I : Type) [Fintype I] [DecidableEq I] (A B : Matrix I I ℝ),
  let n := Fintype.card I
  A.det - B.det =
    ∑ i, ∑ s ∈ (Finset.univ.erase i).powerset,
      (Matrix.of fun j k : I =>
        if j = i then A j k - B j k else if j ∈ s then A j k else B j k).det /
          ((n : ℝ) * ((n-1).choose s.card : ℝ))) := by
  intro I instI decI A B n
  let M (s : Finset I) : Matrix I I ℝ :=
    Matrix.of fun j k => if j ∈ s then A j k else B j k
  let G (s : Finset I) := (M s).det / (n.choose s.card : ℝ)
  let share (t : Finset I) (x : ℝ) (i : I) := if i ∈ t then x / t.card else 0
  let D (i : I) (s : Finset I) := share s (G s) i - share sᶜ (G s) i
  have hshare (t : Finset I) (x : ℝ) :
      ∑ i, share t x i = x - (if t = ∅ then x else 0) := by
    unfold share
    rw [Finset.sum_ite_mem_eq t (fun _ => x / (t.card : ℝ)), Finset.sum_const,
      nsmul_eq_mul]
    by_cases ht : t = ∅
    · simp [ht]
    · have hc : (t.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mt Finset.card_eq_zero.mp ht)
      rw [if_neg ht, sub_zero, mul_div_cancel₀ _ hc]
  have hvertex (s : Finset I) :
      ∑ i, D i s = (if s = Finset.univ then G s else 0) -
        (if s = ∅ then G s else 0) := by
    unfold D
    rw [Finset.sum_sub_distrib, hshare, hshare, sub_sub_sub_cancel_left]
    simp only [Finset.compl_eq_empty_iff]
  have htotal : A.det - B.det = ∑ i, ∑ s ∈ (Finset.univ : Finset I).powerset, D i s := by
    have hu : M Finset.univ = A := by ext j k; simp [M]
    have he : M ∅ = B := by ext j k; simp [M]
    rw [Finset.sum_comm]
    simp_rw [hvertex]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [G, n, hu, he]
  rw [htotal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsplit := Finset.sum_powerset_insert (Finset.notMem_erase i Finset.univ) (D i)
  rw [Finset.insert_erase (Finset.mem_univ i)] at hsplit
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hi : i ∉ s := fun h => Finset.notMem_erase i Finset.univ (Finset.mem_powerset.mp hs h)
  have hn : n - 1 + 1 = n :=
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)
  have h₁ : n.choose s.card * (n - s.card) = n * (n - 1).choose s.card := by
    have h := Nat.choose_mul_succ_eq (n - 1) s.card
    rw [hn, Nat.mul_comm ((n - 1).choose s.card)] at h
    exact h.symm
  have h₂ : n.choose (s.card + 1) * (s.card + 1) = n * (n - 1).choose s.card := by
    have h := Nat.add_one_mul_choose_eq (n - 1) s.card
    rw [hn] at h
    exact h.symm
  have hA : (M s).updateRow i (A i) = M (insert i s) := by
    ext j k
    by_cases hj : j = i <;> simp [Matrix.updateRow_apply, M, hj]
  have hB : (M s).updateRow i (B i) = M s := by
    ext j k
    by_cases hj : j = i <;> simp [Matrix.updateRow_apply, M, hj, hi]
  have hrow : (M s).updateRow i (A i - B i) =
      (Matrix.of fun j k : I =>
        if j = i then A j k - B j k else if j ∈ s then A j k else B j k) := by
    ext j k
    by_cases hj : j = i <;> simp [Matrix.updateRow_apply, M, hj]
  have hdet := Matrix.det_updateRow_add (M s) i (A i - B i) (B i)
  rw [sub_add_cancel, hA, hB, hrow] at hdet
  have hout : D i s = -(G s / (sᶜ.card : ℝ)) := by
    simp [D, share, Finset.mem_compl, hi]
  have hin : D i (insert i s) = G (insert i s) / ((insert i s).card : ℝ) := by
    simp [D, share, Finset.mem_compl]
  rw [hout, hin, Finset.card_compl, add_comm, ← sub_eq_add_neg]
  change G (insert i s) / ((insert i s).card : ℝ) - G s / ((n - s.card : ℕ) : ℝ) = _
  unfold G
  rw [Finset.card_insert_of_notMem hi, div_div, div_div, ← Nat.cast_mul, h₂,
    ← Nat.cast_mul (n.choose s.card) (n - s.card), h₁, ← sub_div,
    sub_eq_iff_eq_add.mpr hdet, Nat.cast_mul]
