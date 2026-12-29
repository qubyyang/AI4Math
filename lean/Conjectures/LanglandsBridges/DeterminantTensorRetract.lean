import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm

theorem Conjectures.LanglandsBridges.DeterminantTensorRetract : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] (d : ℕ),
      let e : (Fin d → Fin d) → K := fun i =>
        (Matrix.of fun p q : Fin d => if i p = q then (1 : K) else 0).det
      (∑ i : Fin d → Fin d, e i * e i) = (Nat.factorial d : K) ∧
      ∀ (A : Matrix (Fin d) (Fin d) K) (i : Fin d → Fin d),
        (∑ j : Fin d → Fin d, (∏ p : Fin d, A (i p) (j p)) * e j) = A.det * e i ∧
        (∑ j : Fin d → Fin d, e j * (∏ p : Fin d, A (j p) (i p))) = A.det * e i) := by
  classical
  intro K _ _ d
  let S (i : Fin d → Fin d) : Matrix (Fin d) (Fin d) K :=
    Matrix.of fun p q => if i p = q then 1 else 0
  let e (i : Fin d → Fin d) : K := (S i).det
  change (∑ i : Fin d → Fin d, e i * e i) = (Nat.factorial d : K) ∧
    ∀ (A : Matrix (Fin d) (Fin d) K) (i : Fin d → Fin d),
      (∑ j : Fin d → Fin d, (∏ p : Fin d, A (i p) (j p)) * e j) = A.det * e i ∧
      (∑ j : Fin d → Fin d, e j * (∏ p : Fin d, A (j p) (i p))) = A.det * e i
  have e_perm (σ : Equiv.Perm (Fin d)) :
      e σ = ((Equiv.Perm.sign σ : ℤ) : K) := by
    change ((1 : Matrix (Fin d) (Fin d) K).submatrix σ id).det = _
    rw [Matrix.det_permute, Matrix.det_one, mul_one]
  have e_zero (i : Fin d → Fin d) (hi : ¬ Function.Injective i) : e i = 0 := by
    obtain ⟨p, q, hpq, hne⟩ := Function.not_injective_iff.mp hi
    change (S i).det = 0
    apply Matrix.det_zero_of_row_eq hne
    funext r
    change (if i p = r then (1 : K) else 0) = (if i q = r then 1 else 0)
    rw [hpq]
  let emb : Equiv.Perm (Fin d) ↪ (Fin d → Fin d) :=
    ⟨fun σ => ⇑σ, fun _ _ h => Equiv.ext (congrFun h)⟩
  have reduceSum (f : (Fin d → Fin d) → K)
      (hf : ∀ j, ¬ Function.Injective j → f j = 0) :
      (∑ j : Fin d → Fin d, f j) = ∑ σ : Equiv.Perm (Fin d), f σ := by
    calc
      (∑ j : Fin d → Fin d, f j) =
          ∑ j ∈ (Finset.univ.map emb), f j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        apply hf j
        intro hinj
        let σ := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hinj)
        exact hj (Finset.mem_map.mpr ⟨σ, Finset.mem_univ _, rfl⟩)
      _ = ∑ σ : Equiv.Perm (Fin d), f σ := Finset.sum_map _ emb f
  have leftIdentity (A : Matrix (Fin d) (Fin d) K) (i : Fin d → Fin d) :
      (∑ j : Fin d → Fin d, (∏ p : Fin d, A (i p) (j p)) * e j) =
        A.det * e i := by
    let B : Matrix (Fin d) (Fin d) K := A.submatrix i id
    have hB : B = S i * A := by
      ext p q
      rw [Matrix.mul_apply]
      change A (i p) q =
        ∑ r : Fin d, (if i p = r then (1 : K) else 0) * A r q
      symm
      rw [Finset.sum_eq_single_of_mem (i p) (Finset.mem_univ _)]
      · simp
      · intro r _ hr
        simp [Ne.symm hr]
    calc
      (∑ j : Fin d → Fin d, (∏ p : Fin d, A (i p) (j p)) * e j) =
          ∑ σ : Equiv.Perm (Fin d), (∏ p : Fin d, A (i p) (σ p)) * e σ := by
        apply reduceSum
        intro j hj
        simp [e_zero j hj]
      _ = B.transpose.det := by
        rw [Matrix.det_apply']
        apply Finset.sum_congr rfl
        intro σ _
        rw [e_perm]
        exact mul_comm _ _
      _ = A.det * e i := by
        rw [Matrix.det_transpose, hB, Matrix.det_mul]
        exact mul_comm _ _
  constructor
  · calc
      (∑ i : Fin d → Fin d, e i * e i) =
          ∑ σ : Equiv.Perm (Fin d), e σ * e σ := by
        apply reduceSum
        intro j hj
        simp [e_zero j hj]
      _ = ∑ _σ : Equiv.Perm (Fin d), (1 : K) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [e_perm]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      _ = (Nat.factorial d : K) := by
        simp [Fintype.card_perm, nsmul_eq_mul]
  · intro A i
    refine ⟨leftIdentity A i, ?_⟩
    calc
      (∑ j : Fin d → Fin d, e j * (∏ p : Fin d, A (j p) (i p))) =
          ∑ j : Fin d → Fin d, (∏ p : Fin d, A.transpose (i p) (j p)) * e j := by
        apply Finset.sum_congr rfl
        intro j _
        exact mul_comm _ _
      _ = A.det * e i := by
        simpa only [Matrix.det_transpose] using leftIdentity A.transpose i
