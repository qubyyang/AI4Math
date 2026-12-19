import Mathlib

open scoped BigOperators Matrix

private theorem hpz_pair_trace {k : ℕ} (X : Matrix (Fin k) (Fin k) ℚ)
    (hX : Xᵀ = -X) (hdet : X.det ≠ 0) (a b : Fin k → ℚ)
    (hremove : (X - Matrix.of fun i j => a i * b j - b i * a j).det = 0) :
    Matrix.trace (X⁻¹ * (Matrix.of fun i j => a i * b j - b i * a j)) = 2 := by
  classical
  have hu : IsUnit X.det := isUnit_iff_ne_zero.mpr hdet
  have hY : (X⁻¹)ᵀ = -X⁻¹ := by
    apply Matrix.left_inv_eq_left_inv (A := Xᵀ)
    · rw [Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_mul]
      rwa [Matrix.det_transpose]
    · rw [hX, neg_mul_neg, Matrix.nonsing_inv_mul X hu]
  let U : Matrix (Fin k) (Fin 2) ℚ := Matrix.of fun i t => if t = 0 then a i else b i
  let J : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]
  let V : Matrix (Fin 2) (Fin k) ℚ := J * Uᵀ
  have hUV : U * V = Matrix.of fun i j => a i * b j - b i * a j := by
    ext i j
    simp only [V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, U, Matrix.of_apply]
    simp [J, sub_eq_add_neg]
  let L := Uᵀ * X⁻¹ * U
  have hL : Lᵀ = -L := by
    simp only [L, Matrix.transpose_mul, Matrix.transpose_transpose, hY, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  have hLentry (i j : Fin 2) : L j i = -L i j :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M i j) hL
  have hLdiag (i : Fin 2) : L i i = 0 := by
    linarith [hLentry i i]
  let c := L 1 0
  have hc : V * (X⁻¹ * U) = Matrix.diagonal (fun _ => c) := by
    have heq : V * (X⁻¹ * U) = J * L := by
      simp only [V, L, Matrix.mul_assoc]
    rw [heq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two, hLdiag, c]; linarith [hLentry 0 1]
  have hz : (1 - (X⁻¹ * U) * V).det = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hdet
    rw [← Matrix.det_mul, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc X (X⁻¹ * U) V, Matrix.mul_nonsing_inv_cancel_left X U hu, hUV]
    exact hremove
  rw [Matrix.det_one_sub_mul_comm, hc] at hz
  have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℚ) - Matrix.diagonal (fun _ => c) =
      Matrix.diagonal (fun _ => 1 - c) := by
    rw [← Matrix.diagonal_sub, Matrix.diagonal_one]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two] at hz
  have hc1 : c = 1 := by
    rcases mul_eq_zero.mp hz with h | h <;> exact (sub_eq_zero.mp h).symm
  rw [← hUV, ← Matrix.mul_assoc, Matrix.trace_mul_comm (X⁻¹ * U) V, hc, hc1]
  simp

private theorem hpz_pair_minimal {n m k : ℕ} (u v : Fin m → Fin n)
    (A : Matrix (Fin n) (Fin k) ℚ) (w : Fin m → ℚ)
    (h : (Matrix.of fun i j : Fin k => ∑ e : Fin m,
      w e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j)).det ≠ 0) :
    ∃ S : Finset (Fin m), k = S.card * 2 ∧
      (Matrix.of fun i j : Fin k => ∑ e ∈ S,
        w e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j)).det ≠ 0 := by
  classical
  let M (e : Fin m) : Matrix (Fin k) (Fin k) ℚ :=
    Matrix.of fun i j => w e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j)
  let K (S : Finset (Fin m)) := ∑ e ∈ S, M e
  have hK (S : Finset (Fin m)) : K S = Matrix.of fun i j : Fin k => ∑ e ∈ S,
      w e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j) := by
    ext i j
    simp [K, M, Matrix.sum_apply]
  have hnonempty : (Finset.univ.filter fun S : Finset (Fin m) => (K S).det ≠ 0).Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hK]
    exact h
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ Finset.card hnonempty
  have hdet : (K S).det ≠ 0 := (Finset.mem_filter.mp hS).2
  refine ⟨S, ?_, hK S ▸ hdet⟩
  have hskew : (K S)ᵀ = -K S := by
    ext i j
    simp only [K, M, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sum_apply,
      Matrix.of_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have htr (e : Fin m) (he : e ∈ S) : Matrix.trace ((K S)⁻¹ * M e) = 2 := by
    have hremove : (K (S.erase e)).det = 0 := by
      by_contra hne
      have hmem : S.erase e ∈ Finset.univ.filter
          (fun T : Finset (Fin m) => (K T).det ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact (not_lt_of_ge (hmin _ hmem)) (Finset.card_erase_lt_of_mem he)
    have hsub : K S - M e = K (S.erase e) := by
      dsimp [K]
      rw [← Finset.sum_erase_add S M he, add_sub_cancel_right]
    have hm : M e = Matrix.of (fun i j =>
        (w e * A (u e) i) * A (v e) j - A (v e) i * (w e * A (u e) j)) := by
      ext i j
      simp only [M, Matrix.of_apply]
      ring
    rw [hm]
    apply hpz_pair_trace (K S) hskew hdet
    rwa [← hm, hsub]
  have ht := congrArg Matrix.trace ((K S).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet))
  change Matrix.trace ((K S)⁻¹ * ∑ e ∈ S, M e) = _ at ht
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_one] at ht
  rw [Finset.sum_congr rfl htr, Finset.sum_const, nsmul_eq_mul, Fintype.card_fin] at ht
  exact_mod_cast ht.symm

private theorem hpz_paired_factor_forward {n m k : ℕ} (u v : Fin m → Fin n)
    (A : Matrix (Fin n) (Fin k) ℚ) (w : Fin m → ℚ) (S : Finset (Fin m))
    (f : Fin k ≃ (↥S × Bool))
    (h : (Matrix.of fun i j : Fin k => ∑ e ∈ S,
      w e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j)).det ≠ 0) :
    (A.submatrix (fun i => if (f i).2 then u (f i).1.val else v (f i).1.val) id).det ≠ 0 := by
  classical
  let B := A.submatrix (fun i => if (f i).2 then u (f i).1.val else v (f i).1.val) id
  let C := ∑ e ∈ S, w e •
    (Matrix.vecMulVec (A (u e)) (A (v e)) - Matrix.vecMulVec (A (v e)) (A (u e)))
  have hCeq : C = Matrix.of fun i j : Fin k => ∑ e ∈ S,
      w e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j) := by
    ext i j
    simp only [C, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul]
  have hC : Function.Injective C.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    (C.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hCeq.symm ▸ h)))
  change B.det ≠ 0
  apply isUnit_iff_ne_zero.mp
  apply B.isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  have hB : B *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hu (e : Fin m) (he : e ∈ S) : A (u e) ⬝ᵥ (x - y) = 0 := by
    have hr := congrFun hB (f.symm (⟨e, he⟩, true))
    simpa [B, Matrix.mulVec_apply, dotProduct, Matrix.submatrix_apply] using hr
  have hv (e : Fin m) (he : e ∈ S) : A (v e) ⬝ᵥ (x - y) = 0 := by
    have hr := congrFun hB (f.symm (⟨e, he⟩, false))
    simpa [B, Matrix.mulVec_apply, dotProduct, Matrix.submatrix_apply] using hr
  have hh : C *ᵥ (x - y) = 0 := by
    dsimp only [C]
    rw [Matrix.sum_mulVec]
    apply Finset.sum_eq_zero
    intro e he
    simp [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, hu e he, hv e he]
  apply sub_eq_zero.mp
  apply hC
  rw [hh, Matrix.mulVec_zero]

private theorem hpz80a_of_pairs {n m k : ℕ} (u v : Fin m → Fin n)
    (A : Matrix (Fin n) (Fin k) ℤ) (S : Finset (Fin m)) (f : Fin k ≃ (↥S × Bool))
    (hB : (A.submatrix (fun i => if (f i).2 then u (f i).1.val else v (f i).1.val) id).det ≠ 0) :
    ∃ z : Fin m → ℤ, (Matrix.of fun i j : Fin k => ∑ e : Fin m,
      z e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j)).det ≠ 0 := by
  classical
  let B : Matrix (Fin k) (Fin k) ℤ :=
    A.submatrix (fun i => if (f i).2 then u (f i).1.val else v (f i).1.val) id
  let g : Fin k → Fin k := fun i => f.symm ((f i).1, !(f i).2)
  let s : Fin k → ℤ := fun i => if (f i).2 then 1 else -1
  let J : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => if j = g i then s i else 0
  have hmul (C : Matrix (Fin k) (Fin k) ℤ) (i j : Fin k) :
      (J * C) i j = s i * C (g i) j := by
    simp [J, Matrix.mul_apply, ite_mul]
  have hgg (i : Fin k) : g (g i) = i := by simp [g]
  have hss (i : Fin k) : s i * s (g i) = -1 := by
    cases h : (f i).2 <;> simp [s, g, h]
  have hJ : J * J = -1 := by
    ext i j
    rw [hmul]
    change s i * (if j = g (g i) then s (g i) else 0) = (-(1 : Matrix (Fin k) (Fin k) ℤ)) i j
    rw [hgg]
    by_cases h : j = i
    · subst j
      simp [hss]
    · simp [h, Ne.symm h]
  have hdJ : J.det ≠ 0 := by
    intro hz
    have hd := congrArg Matrix.det hJ
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_neg, Matrix.det_one, mul_one] at hd
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero : (-1 : ℤ) ≠ 0)) hd.symm
  let z : Fin m → ℤ := fun e => if e ∈ S then 1 else 0
  refine ⟨z, ?_⟩
  have heq : (Matrix.of fun i j : Fin k => ∑ e : Fin m,
      z e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j)) =
      B.transpose * (J * B) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply (M := B.transpose), Matrix.transpose_apply, hmul]
    rw [Fintype.sum_equiv f _ (fun p => B (f.symm p) i * (s (f.symm p) * B (g (f.symm p)) j))
      (fun p => by rw [f.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    simp only [z, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    rw [Finset.sum_subtype S (fun _ => Iff.rfl)]
    apply Finset.sum_congr rfl
    intro e _
    rw [Fintype.sum_bool]
    simp [B, s, g, sub_eq_add_neg]
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hB (mul_ne_zero hdJ hB)

theorem Conjectures.Goldbach.Hpz80aPaired : (by
  classical
  exact
    ∀ (n m k : ℕ) (u v : Fin m → Fin n) (A : Matrix (Fin n) (Fin k) ℤ), Even k →
      let D := fun (A : Matrix (Fin n) (Fin k) ℤ) (z : Fin m → ℤ) =>
        (Matrix.of fun i j : Fin k => ∑ e : Fin m,
          z e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j)).det
      ((∃ z, D A z ≠ 0) ↔ ∃ (S : Finset (Fin m)) (f : Fin k ≃ (↥S × Bool)),
        (A.submatrix (fun i => if (f i).2 then u (f i).1.val else v (f i).1.val) id).det ≠ 0)) := by
  classical
  intro n m k u v A _hk
  dsimp only
  constructor
  · rintro ⟨z, hz⟩
    let c : ℤ →+* ℚ := Int.castRingHom ℚ
    let B := A.map c
    let w : Fin m → ℚ := fun e => c (z e)
    let Z : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => ∑ e : Fin m,
      z e * (A (u e) i * A (v e) j - A (v e) i * A (u e) j)
    have hcast : c.mapMatrix Z = (Matrix.of fun i j : Fin k => ∑ e : Fin m,
        w e * (B (u e) i * B (v e) j - B (v e) i * B (u e) j)) := by
      ext i j
      change c (Z i j) = _
      simp only [Z, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, map_sub, w, B]
    have hq : (Matrix.of fun i j : Fin k => ∑ e : Fin m,
        w e * (B (u e) i * B (v e) j - B (v e) i * B (u e) j)).det ≠ 0 := by
      rw [← hcast, ← c.map_det]
      intro h
      apply hz
      exact Rat.intCast_injective (h.trans c.map_zero.symm)
    obtain ⟨S, hcard, hS⟩ := hpz_pair_minimal u v B w hq
    let f : Fin k ≃ (↥S × Bool) := Fintype.equivOfCardEq (by simpa using hcard)
    have hB := hpz_paired_factor_forward u v B w S f hS
    refine ⟨S, f, fun h => hB ?_⟩
    exact (c.map_det_submatrix A (fun i : Fin k =>
      if (f i).2 then u (f i).1.val else v (f i).1.val) id).symm.trans
      ((congrArg c h).trans c.map_zero)
  · rintro ⟨S, f, hf⟩
    exact hpz80a_of_pairs u v A S f hf
