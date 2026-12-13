import Conjectures.LonelyRunner.LargePrimeCommonShiftMeasure.Part3

open scoped BigOperators
open Matrix

namespace LargePrimeCommonShift

private theorem smallIntCast_ne_zero {p : ℕ} {a : ℤ}
    (ha : a ≠ 0) (habs : a.natAbs < p) : (a : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h
  have hh : p ∣ a.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
  exact (not_le_of_gt habs) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hh)

theorem mergeUnits {p K₁ K₂ : ℕ} [Fact p.Prime]
    {U₁ U₂ : ZMod p} (h₁ : U₁ ≠ 0) (h₂ : U₂ ≠ 0)
    (hp : 60 * max K₁ K₂ < p)
    (h : ¬ ∀ a b : ℤ, a.natAbs < 60 * K₁ → b.natAbs < 60 * K₂ →
      (a : ZMod p) * U₁ + (b : ZMod p) * U₂ = 0 → a = 0 ∧ b = 0) :
    ∃ (U : ZMod p) (a b : ℤ), U ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      U₁ = (a : ZMod p) * U ∧ U₂ = (b : ZMod p) * U ∧
      a.natAbs * K₁ + b.natAbs * K₂ < 120 * K₁ * K₂ := by
  classical
  push Not at h
  obtain ⟨a, b, ha, hb, hab, hn⟩ := h
  have ha' := ha.trans (lt_of_le_of_lt (Nat.mul_le_mul_left 60 (le_max_left K₁ K₂)) hp)
  have hb' := hb.trans (lt_of_le_of_lt (Nat.mul_le_mul_left 60 (le_max_right K₁ K₂)) hp)
  have han : a ≠ 0 := by
    intro haz
    have hbn : b ≠ 0 := fun hbz => hn haz hbz
    exact (mul_ne_zero (smallIntCast_ne_zero hbn hb') h₂) (by simpa [haz] using hab)
  have hbn : b ≠ 0 := by
    intro hbz
    exact (mul_ne_zero (smallIntCast_ne_zero han ha') h₁) (by simpa [hbz] using hab)
  have haZ : (a : ZMod p) ≠ 0 := smallIntCast_ne_zero han ha'
  let U := U₂ / (a : ZMod p)
  refine ⟨U, -b, a, div_ne_zero h₂ haZ, neg_ne_zero.mpr hbn, han, ?_, ?_, ?_⟩
  · have hr : (a : ZMod p) * U₁ = -((b : ZMod p) * U₂) := eq_neg_of_add_eq_zero_left hab
    dsimp [U]
    rw [Int.cast_neg, ← mul_div_assoc, neg_mul, eq_div_iff haZ, mul_comm U₁, hr]
  · exact (mul_div_cancel₀ U₂ haZ).symm
  · rw [Int.natAbs_neg]
    have hK₁ : 0 < K₁ := by omega
    have hK₂ : 0 < K₂ := by omega
    have hL := Nat.mul_lt_mul_of_pos_right hb hK₁
    have hR := Nat.mul_lt_mul_of_pos_right ha hK₂
    calc
      _ < (60 * K₂) * K₁ + (60 * K₁) * K₂ := Nat.add_lt_add hL hR
      _ = _ := by ring

private def cofactor {S : Type*} [CommRing S] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) S) (j : Fin (n + 1)) : S :=
  (-1 : S) ^ j.val * (A.submatrix id j.succAbove).det

private def consRow {S : Type*} {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) S) (v : Fin m → S) :
    Matrix (Fin (n + 1)) (Fin m) S :=
  Matrix.of (Fin.cons v (fun i j => A i j))

private theorem consRow_zero {S : Type*} {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) S) (v : Fin m → S) (j : Fin m) :
    consRow A v 0 j = v j := rfl

private theorem consRow_succ {S : Type*} {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) S) (v : Fin m → S) (i : Fin n)
    (j : Fin m) :
    consRow A v i.succ j = A i j := rfl

private theorem det_consRow {S : Type*} [CommRing S] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) S) (v : Fin (n + 1) → S) :
    (consRow A v).det =
      ∑ j, v j * cofactor A j := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : (consRow A v).submatrix Fin.succ j.succAbove =
      A.submatrix id j.succAbove := rfl
  rw [consRow_zero, hsub, cofactor, mul_comm ((-1 : S) ^ j.val) (v j), mul_assoc]

private theorem cofactor_kernel {S : Type*} [CommRing S] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) S) (i : Fin n) :
    ∑ j, A i j * cofactor A j = 0 := by
  rw [← det_consRow]
  exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by funext j; rfl)


private theorem map_cofactor {S T : Type*} [CommRing S] [CommRing T] {n : ℕ}
    (f : S →+* T) (A : Matrix (Fin n) (Fin (n + 1)) S) (j : Fin (n + 1)) :
    f (cofactor A j) = cofactor (A.map f) j := by
  rw [cofactor, cofactor, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl

private theorem cofactorUnit {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) K) (u : Fin (n + 1) → K)
    (k₀ : Fin (n + 1)) (hA : LinearIndependent K (fun i j => A i j)) (hu : u k₀ ≠ 0)
    (hAu : ∀ i, ∑ j, A i j * u j = 0) :
    cofactor A k₀ ≠ 0 ∧ ∃ U : K, U ≠ 0 ∧ ∀ j, u j = cofactor A j * U := by
  classical
  let e : Fin (n + 1) → K := Pi.single k₀ 1
  let L : (Fin (n + 1) → K) →ₗ[K] K :=
    ∑ j : Fin (n + 1), u j • LinearMap.proj j
  have hL (v : Fin (n + 1) → K) : L v = ∑ j, v j * u j := by
    simp [L, mul_comm]
  have hsingle (v : Fin (n + 1) → K) : (∑ j, e j * v j) = v k₀ := by
    rw [Finset.sum_eq_single k₀]
    · simp [e]
    · intro j _ hj
      simp [e, Pi.single_eq_of_ne hj]
    · simp
  have hLe : L e = u k₀ := (hL e).trans (hsingle u)
  have hspan : Submodule.span K (Set.range (fun i j => A i j)) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr ((hL _).trans (hAu i))
  have he : e ∉ Submodule.span K (Set.range (fun i j => A i j)) := by
    intro hm
    have hh := LinearMap.mem_ker.mp (hspan hm)
    exact hu (hLe.symm.trans hh)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := consRow A e
  have hM : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.mp (hA.finCons he)
  have hdet : M.det = cofactor A k₀ := by
    dsimp only [M]
    exact (det_consRow A e).trans (hsingle (cofactor A))
  have hd : cofactor A k₀ ≠ 0 := hdet ▸ ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  let U := u k₀ / cofactor A k₀
  refine ⟨hd, U, div_ne_zero hu hd, ?_⟩
  have hvec : M *ᵥ u = M *ᵥ (fun j => cofactor A j * U) := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [M, Matrix.mulVec, dotProduct, consRow_zero, hsingle]
      exact (mul_div_cancel₀ (u k₀) hd).symm
    · simp only [M, Matrix.mulVec, dotProduct, consRow_succ, hAu]
      simp_rw [← mul_assoc, ← Finset.sum_mul, cofactor_kernel, zero_mul]
  exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hM hvec)

private theorem cofactorGram {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (h : cofactor A 0 ≠ 0) :
    (∑ j, (cofactor A j)^2) = (A * Aᵀ).det := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := consRow A (cofactor A)
  let d := ∑ j, (cofactor A j)^2
  have hdpos : 0 < d := by
    have hle : (cofactor A 0)^2 ≤ d :=
      Finset.single_le_sum (f := fun j => (cofactor A j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ 0)
    exact (sq_pos_of_ne_zero h).trans_le hle
  have hdet : B.det = d := by
    dsimp only [B]
    rw [det_consRow]
    simp [d, pow_two]
  have h00 : (B * Bᵀ) 0 0 = d := by
    simp [d, B, Matrix.mul_apply, consRow_zero, pow_two]
  have h0 (j : Fin n) : (B * Bᵀ) 0 j.succ = 0 := by
    simp [B, Matrix.mul_apply, consRow_zero, consRow_succ, mul_comm (cofactor A _), cofactor_kernel]
  have hm : (B * Bᵀ).submatrix Fin.succ (Fin.succAbove 0) = A * Aᵀ := by
    ext i j
    simp [B, Matrix.mul_apply, consRow_succ]
  have hblock : (B * Bᵀ).det = d * (A * Aᵀ).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
    · rw [h00, hm]
      simp
    · intro j _ hj
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hj
      simp [h0]
    · simp
  have hsq : d * d = d * (A * Aᵀ).det := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, hdet] using hblock
  exact mul_left_cancel₀ hdpos.ne' hsq


open scoped ComplexOrder
open Complex Finset

/- Adapted from the Gram determinant estimates in the GRH toolkit. -/
section
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem one_le_re_of_mem_roots_charpoly_inv_mul {Θ H : Matrix n n ℂ} (hH : H.PosDef)
    (h_sub : (Θ + Θᴴ - H).PosSemidef) {l : ℂ} (hl : l ∈ (H⁻¹ * (Θ + Θ)).charpoly.roots) :
    1 ≤ l.re := by
  -- For an eigenvector `v`, `l.re * vᴴ H v = vᴴ (Θ + Θᴴ) v ≥ vᴴ H v > 0`.
  obtain ⟨v, hv_ne, hv⟩ : ∃ v : n → ℂ, v ≠ 0 ∧ l • v = (H⁻¹ * (Θ + Θ)) *ᵥ v := by
    simpa [eval_charpoly, ← exists_mulVec_eq_zero_iff, sub_mulVec, sub_eq_zero] using
      Polynomial.isRoot_of_mem_roots hl
  have h_eigen : l • H *ᵥ v = Θ *ᵥ v + Θ *ᵥ v := by
    simp [← mulVec_smul, hv, ← add_mulVec, hH.det_pos.ne']
  obtain ⟨h_pos, h_im⟩ : 0 < (star v ⬝ᵥ H *ᵥ v).re ∧ 0 = (star v ⬝ᵥ H *ᵥ v).im :=
    Complex.pos_iff.1 (hH.dotProduct_mulVec_pos hv_ne)
  have h_re : l.re * (star v ⬝ᵥ H *ᵥ v).re = 2 * (star v ⬝ᵥ Θ *ᵥ v).re := by
    simpa [← h_im, two_mul] using congrArg (fun w : n → ℂ ↦ (star v ⬝ᵥ w).re) h_eigen
  have h_le : (star v ⬝ᵥ H *ᵥ v).re ≤ 2 * (star v ⬝ᵥ Θ *ᵥ v).re := by
    simpa [add_mulVec, sub_mulVec, mulVec_conjTranspose, dotProduct_star, ← dotProduct_mulVec,
      two_mul] using h_sub.re_dotProduct_nonneg v
  exact le_of_mul_le_mul_right (by rwa [one_mul, h_re]) h_pos

/-- Ostrowski–Taussky inequality: if `H` and `Θ + Θᴴ - H` are positive semidefinite complex matrices
indexed by `n`, then `|det H| ≤ 2 ^ Fintype.card n |det Θ|`. -/
private theorem ostrowski_taussky {Θ H : Matrix n n ℂ} (hH : H.PosSemidef)
    (h_sub : (Θ + Θᴴ - H).PosSemidef) : ‖H.det‖ ≤ 2 ^ Fintype.card n * ‖Θ.det‖ := by
  by_cases h_det : H.det = 0
  · simp [h_det]
  set M : Matrix n n ℂ := H⁻¹ * (Θ + Θ)
  have h_root (l : ℂ) (hl : l ∈ M.charpoly.roots) : 1 ≤ ‖l‖ :=
    (one_le_re_of_mem_roots_charpoly_inv_mul (hH.posDef_iff_det_ne_zero.2 h_det) h_sub hl).trans
      l.re_le_norm
  -- The determinant of `M` is the product of its eigenvalues.
  have h_prod : 1 ≤ ‖M.det‖ := by
    rw [det_eq_prod_roots_charpoly]
    exact Multiset.prod_induction (1 ≤ ‖·‖) _
      (fun a b ha hb ↦ by simpa using one_le_mul_of_one_le_of_one_le ha hb) norm_one.ge h_root
  have h_norm : ‖M.det‖ = 2 ^ Fintype.card n * ‖Θ.det‖ / ‖H.det‖ := by simp [M, ← two_smul ℂ, field]
  rwa [h_norm, one_le_div (norm_pos_iff.2 h_det)] at h_prod

end

-- Fischer's inequality, using the Ostrowski–Taussky estimate on the block
-- upper triangular matrix whose Hermitian part equals the given matrix.
private theorem fischer {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {z : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by
  let Θ := fromBlocks z.toBlocks₁₁ (z.toBlocks₁₂ + z.toBlocks₁₂) 0 z.toBlocks₂₂
  have hΘ_add : Θ + Θᴴ = z + z := by
    ext (i | i) (j | j) <;> simp [Θ, hz.1.apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₂]
  have hb : ‖(z + z).det‖ ≤ 2 ^ Fintype.card (m ⊕ n) * ‖Θ.det‖ :=
    ostrowski_taussky (hz.add hz) (by simp [hΘ_add, PosSemidef.zero])
  simpa [← two_smul ℂ z, Θ] using hb

private theorem gramHadamard {k : ℕ} {z : Matrix (Fin k) (Fin k) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ∏ i : Fin k, ‖z i i‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    let z' : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℂ :=
      z.submatrix finSumFinEquiv finSumFinEquiv
    have h_last : z'.toBlocks₂₂.det = z (Fin.last k) (Fin.last k) := det_unique _
    calc
      ‖z.det‖ = ‖z'.det‖ := by rw [det_submatrix_equiv_self]
      _ ≤ ‖z'.toBlocks₁₁.det‖ * ‖z'.toBlocks₂₂.det‖ := fischer (hz.submatrix _)
      _ ≤ (∏ i : Fin k, ‖z i.castSucc i.castSucc‖) * ‖z (Fin.last k) (Fin.last k)‖ := by
        rw [h_last]
        gcongr
        exact ih (hz.submatrix Fin.castSucc)
      _ = ∏ i : Fin (k + 1), ‖z i i‖ := (Fin.prod_univ_castSucc fun i ↦ ‖z i i‖).symm

private theorem gramIntBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (A * Aᵀ).det ≤ ∏ i, ∑ j, (A i j)^2 := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  let B := A.map f
  have hG : (A * Aᵀ).map f = B * Bᴴ := by
    rw [Matrix.map_mul]
    congr 1
  have h := gramHadamard (Matrix.posSemidef_self_mul_conjTranspose B)
  have hdet : (B * Bᴴ).det = ((A * Aᵀ).det : ℂ) := by
    rw [← hG]
    exact (f.map_det (A * Aᵀ)).symm
  have hdiag (i : Fin m) : (B * Bᴴ) i i = ((∑ j, (A i j)^2 : ℤ) : ℂ) := by
    simp [B, f, Matrix.mul_apply, pow_two]
  rw [hdet] at h
  simp_rw [hdiag, Complex.norm_intCast] at h
  have hdiagabs (i : Fin m) :
      |((∑ j, (A i j)^2 : ℤ) : ℝ)| = ((∑ j, (A i j)^2 : ℤ) : ℝ) := by
    exact abs_of_nonneg (by exact_mod_cast Finset.sum_nonneg fun j _ => sq_nonneg (A i j))
  simp_rw [hdiagabs] at h
  exact_mod_cast (le_abs_self ((A * Aᵀ).det : ℝ)).trans h


abbrev Row := Fin 11 → ℤ
def ShortRow (H k : ℕ) (r : Row) : Prop :=
  (∀ j, (r j).natAbs ≤ H) ∧ (Finset.univ.filter (fun j => r j ≠ 0)).card ≤ k

private theorem rowSqBound {H k : ℕ} (r : Row) (hr : ShortRow H k r) :
    ∑ j, (r j)^2 ≤ (k * H^2 : ℕ) := by
  classical
  have hNat : (∑ j, (r j).natAbs^2) ≤ k * H^2 := by
    have hf : (∑ j ∈ Finset.univ.filter (fun j => r j ≠ 0), (r j).natAbs^2) =
        ∑ j, (r j).natAbs^2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : r j = 0 <;> simp [hj]
    rw [← hf]
    calc
      _ ≤ ∑ _ ∈ Finset.univ.filter (fun j => r j ≠ 0), H^2 :=
        Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (hr.1 j) _
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (H^2) hr.2
  have ht : ((∑ j, (r j).natAbs^2 : ℕ) : ℤ) ≤ (k * H^2 : ℕ) := by exact_mod_cast hNat
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Int.natAbs_pow_two] at ht ⊢
  exact ht

theorem expandCofactors {p : ℕ} [Fact p.Prime] (R : Fin 9 → Row) (e : Row)
    (u : Fin 11 → ZMod p)
    (hR : ∀ i, ShortRow (if i.val < 8 then 39 else 49) 3 (R i))
    (he : ShortRow 378 2 e) (hu : ∀ j, u j ≠ 0)
    (hRu : ∀ i, ∑ j, (R i j : ZMod p) * u j = 0)
    (heu : ∑ j, (e j : ZMod p) * u j = 0)
    (hA : LinearIndependent (ZMod p) (fun (i : Fin 10) j => (((Fin.snoc R e : Fin 10 → Row) i j) : ZMod p))) :
    let A : Fin 10 → Row := Fin.snoc R e
    let d : Row := fun j => (-1 : ℤ)^j.val *
      Matrix.det (fun i k : Fin 10 => A i (j.succAbove k))
    (∀ i, (∑ j, A i j * d j) = 0) ∧
    (∑ j, (d j)^2) = Matrix.det (fun i k : Fin 10 => ∑ j, A i j * A k j) ∧
    (∑ j, ((d j).natAbs)^2) ≤ 2 * 378^2 * (3 ^ 9 * 39 ^ 16 * 49 ^ 2) ∧
    (∑ j, (d j).natAbs)^2 ≤ 22 * 378^2 * (3 ^ 9 * 39 ^ 16 * 49 ^ 2) ∧
    ∃ U : ZMod p, U ≠ 0 ∧ ∀ j, u j = (d j : ZMod p) * U := by
  classical
  let A : Matrix (Fin 10) (Fin 11) ℤ := Matrix.of (Fin.snoc R e)
  let F := Int.castRingHom (ZMod p)
  let B := A.map F
  have hBu (i : Fin 10) : ∑ j, B i j * u j = 0 := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa only [B, A, F, map_apply, of_apply, Fin.snoc_last, Int.coe_castRingHom] using heu
    · simpa [B, A, F] using hRu k
  obtain ⟨hB0, U, hU, hcoef⟩ := cofactorUnit B u 0 hA (hu 0) hBu
  have hcast (j : Fin 11) : ((cofactor A j : ℤ) : ZMod p) = cofactor B j :=
    map_cofactor F A j
  have hA0 : cofactor A 0 ≠ 0 := fun h =>
    hB0 (by rw [← hcast, h]; simp)
  have hGram := cofactorGram A hA0
  let M : Fin 10 → ℕ := Fin.snoc
    (fun i : Fin 9 => 3 * (if i.val < 8 then 39 else 49)^2) (2 * 378^2)
  have hbound (i : Fin 10) : ∑ j, (A i j)^2 ≤ (M i : ℤ) := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa only [A, M, Matrix.of_apply, Fin.snoc_last] using rowSqBound e he
    · simpa only [A, M, Matrix.of_apply, Fin.snoc_castSucc] using rowSqBound (R k) (hR k)
  have hprod : (∏ i, M i) = 2 * 378^2 * (3 ^ 9 * 39 ^ 16 * 49 ^ 2) := by decide
  have hsq : (∑ j, (cofactor A j).natAbs^2) ≤ 2 * 378^2 * (3 ^ 9 * 39 ^ 16 * 49 ^ 2) := by
    have hmul : (∏ i, ∑ j, (A i j)^2) ≤ ∏ i, (M i : ℤ) :=
      Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))
        (fun i _ => hbound i)
    have hh := (gramIntBound A).trans hmul
    rw [← hGram] at hh
    rw [← hprod]
    have hh' : ((∑ j, (cofactor A j).natAbs^2 : ℕ) : ℤ) ≤ (∏ i, (M i : ℤ)) := by
      simpa only [Nat.cast_sum, Nat.cast_pow, Int.natAbs_pow_two] using hh
    exact_mod_cast hh'
  have hsum : (∑ j, (cofactor A j).natAbs)^2 ≤
      22 * 378^2 * (3 ^ 9 * 39 ^ 16 * 49 ^ 2) := by
    have hc : (∑ j, ((cofactor A j).natAbs : ℤ))^2 ≤
        11 * ∑ j, ((cofactor A j).natAbs : ℤ)^2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun j : Fin 11 => ((cofactor A j).natAbs : ℤ))
    have hcNat : (∑ j, (cofactor A j).natAbs)^2 ≤
        11 * ∑ j, (cofactor A j).natAbs^2 := by exact_mod_cast hc
    exact hcNat.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 11 hsq)
  refine ⟨cofactor_kernel A, hGram, hsq, hsum, U, hU, ?_⟩
  intro j
  exact (hcoef j).trans (congrArg (· * U) (hcast j).symm)

end LargePrimeCommonShift

open Finset Module
open scoped BigOperators

namespace LargePrimeCommonShift

theorem splitModularKernel {K : Type*} [Field K] {n m : ℕ}
    (R E : Fin n → Fin m → K) (J : Finset (Fin m)) (u : Fin m → K)
    (hR : LinearIndependent K R) (hE : LinearIndependent K E)
    (hErel : ∀ i, ∑ j, E i j * u j = 0)
    (hEblock : ∀ i, (∀ j, j ∉ J → E i j = 0) ∨ (∀ j ∈ J, E i j = 0))
    (hEnoexpand : ∀ i, ¬ LinearIndependent K (Fin.snoc R (E i))) :
    (∀ i, ∑ j, R i j * (if j ∈ J then u j else 0) = 0) ∧
    (∀ i, ∑ j, R i j * (if j ∈ J then 0 else u j) = 0) := by
  classical
  let S := Submodule.span K (Set.range R)
  let T := Submodule.span K (Set.range E)
  have hTS : T ≤ S := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    by_contra hi
    exact hEnoexpand i (hR.finSnoc hi))
  have heq : T = S := Submodule.eq_of_le_of_finrank_eq hTS (by
    dsimp [T, S]
    rw [finrank_span_eq_card hE, finrank_span_eq_card hR])
  let dotLinear (w : Fin m → K) : (Fin m → K) →ₗ[K] K :=
    ∑ j, w j • LinearMap.proj j
  have hdot (v w : Fin m → K) : dotLinear w v = ∑ j, v j * w j := by
    simp [dotLinear, mul_comm]
  let u₁ (j : Fin m) := if j ∈ J then u j else 0
  let u₂ (j : Fin m) := if j ∈ J then 0 else u j
  have huE (i : Fin n) : dotLinear u₁ (E i) = 0 ∧ dotLinear u₂ (E i) = 0 := by
    rw [hdot, hdot]
    rcases hEblock i with hi | hi
    · constructor
      · rw [← hErel i]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ J <;> simp [u₁, hj, hi]
      · apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j ∈ J <;> simp [u₂, hj, hi]
    · constructor
      · apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j ∈ J <;> simp [u₁, hj, hi]
      · rw [← hErel i]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ J <;> simp [u₂, hj, hi]
  have liftZero {w : Fin m → K} (hw : ∀ i, dotLinear w (E i) = 0) (i : Fin n) :
      ∑ j, R i j * w j = 0 := by
    have hT : T ≤ (dotLinear w).ker := Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      exact LinearMap.mem_ker.mpr (hw k))
    have hi : R i ∈ S := Submodule.subset_span (Set.mem_range_self i)
    rw [← heq] at hi
    exact (hdot (R i) w).symm.trans (LinearMap.mem_ker.mp (hT hi))
  exact ⟨liftZero (fun i => (huE i).1), liftZero (fun i => (huE i).2)⟩

end LargePrimeCommonShift

open Finset
open scoped BigOperators ComplexConjugate

namespace LargePrimeCommonShift

private noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private def band (n : ℕ) : Finset ℤ := Icc (1 - (n : ℤ)) ((n : ℤ) - 1)

private noncomputable def poly (n : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℝ :=
  (∑ k ∈ band n, c k * phase ((k : ℝ) * x)).re

private theorem polyReal {n : ℕ} {c : ℤ → ℂ} (hc : ∀ k, c (-k) = star (c k)) (x : ℝ) :
    (poly n c x : ℂ) = ∑ k ∈ band n, c k * phase ((k : ℝ) * x) := by
  let f : ℤ → ℂ := fun k => c k * phase ((k : ℝ) * x)
  have hsymm : conj (∑ k ∈ band n, f k) = ∑ k ∈ band n, f k := by
    rw [map_sum]
    refine sum_bij' (fun k _ => -k) (fun k _ => -k) ?_ ?_ ?_ ?_ ?_
    · simp [band]; omega
    · simp [band]; omega
    · simp
    · simp
    · intro k _
      simp only [f, hc, phase, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
        Complex.conj_I, Int.cast_neg, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.star_def, map_ofNat]
      push_cast
      congr 2; ring
  have him := congrArg Complex.im hsymm
  simp only [Complex.conj_im] at him
  change (((∑ k ∈ band n, f k).re : ℝ) : ℂ) = ∑ k ∈ band n, f k
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im]; linarith

private theorem mode {p : ℕ} [NeZero p] (w l : ZMod p) (k : ℤ) :
    ZMod.stdAddChar ((k : ZMod p) * w * l) =
      phase ((k : ℝ) * (((l*w).val : ℝ)/(p : ℝ))) := by
  have hm : ((k : ZMod p) * w * l) = ((k * ((l*w).val : ℤ) : ℤ) : ZMod p) := by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    ac_rfl
  rw [hm, ZMod.stdAddChar_coe, phase]
  congr 1
  push_cast
  ring

private theorem charSum {p : ℕ} [NeZero p] (z : ZMod p) :
    ∑ l : ZMod p, ZMod.stdAddChar (z * l) = if z = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card p]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

private theorem pairPolySum {p n m : ℕ} [NeZero p] (hn : 0 < n) (hm : 0 < m)
    (U₁ U₂ : ZMod p)
    (h : ∀ a b : ℤ, a.natAbs < n → b.natAbs < m →
      (a : ZMod p)*U₁ + (b : ZMod p)*U₂ = 0 → a = 0 ∧ b = 0)
    (c d : ℤ → ℂ) (hc : ∀ k, c (-k) = star (c k)) (hd : ∀ k, d (-k) = star (d k)) :
    ∑ l : ZMod p, (poly n c (((l * U₁).val : ℝ) / p) : ℂ) *
      (poly m d (((l * U₂).val : ℝ) / p) : ℂ) = c 0 * d 0 * p := by
  classical
  let T := (band n) ×ˢ (band m)
  let r : ℤ × ℤ → ZMod p := fun q => (q.1 : ZMod p) * U₁ + (q.2 : ZMod p) * U₂
  have hmem : (0, 0) ∈ T := by simp [T, band]; omega
  have honly : ∀ q ∈ T, r q = 0 → q = (0, 0) := by
    rintro ⟨a, b⟩ hq hqz
    have ha := mem_Icc.mp (mem_product.mp hq).1
    have hb := mem_Icc.mp (mem_product.mp hq).2
    obtain ⟨rfl, rfl⟩ := h a b (by omega) (by omega) hqz
    rfl
  trans ∑ l : ZMod p, ∑ q ∈ T, (c q.1 * d q.2) * ZMod.stdAddChar (r q * l)
  · apply sum_congr rfl
    intro l _
    simp_rw [polyReal hc, polyReal hd, ← mode, sum_mul_sum]
    rw [show T = band n ×ˢ band m from rfl, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    dsimp only [r]
    rw [add_mul, AddChar.map_add_eq_mul]
    ring
  · rw [sum_comm, sum_eq_single_of_mem (0, 0) hmem]
    · rw [← mul_sum, charSum]
      simp [r]
    · intro q hq hne
      rw [← mul_sum, charSum, ite_eq_right (mt (honly q hq) hne), mul_zero]

private def ArcCertificate : Prop :=
  ∀ (n : ℕ), 3 < n → ∀ s : ℝ, ∃ c d : ℤ → ℂ,
    c 0 = 3 / (n : ℂ) ∧ d 0 = 1 / (n : ℂ) ∧
    (∀ k, c (-k) = star (c k)) ∧ (∀ k, d (-k) = star (d k)) ∧
    ∀ x, 0 ≤ poly n c x ∧ poly n c x ≤ 1 ∧
      |(if Int.fract (x - s) ≤ 3 / (n : ℝ) then (1 : ℝ) else 0) - poly n c x| ≤ poly n d x

private theorem windowCountOfArc (certificate : ArcCertificate)
    {p K₁ K₂ : ℕ} [NeZero p] (h₁ : 0 < K₁) (h₂ : 0 < K₂)
    (U₁ U₂ : ZMod p) (s₁ s₂ : ℝ)
    (h : ∀ a b : ℤ, a.natAbs < 60*K₁ → b.natAbs < 60*K₂ →
      (a : ZMod p)*U₁ + (b : ZMod p)*U₂ = 0 → a = 0 ∧ b = 0) :
    let hits : Finset (ZMod p) := Finset.univ.filter (fun l : ZMod p =>
      Int.fract (((l*U₁).val : ℝ) / (p : ℝ) - s₁) ≤ 1/(20*(K₁ : ℝ)) ∧
      Int.fract (((l*U₂).val : ℝ) / (p : ℝ) - s₂) ≤ 1/(20*(K₂ : ℝ)))
    1/(1200*(K₁ : ℝ)*(K₂ : ℝ)) ≤ (hits.card : ℝ)/(p : ℝ) := by
  classical
  let n := 60 * K₁
  let m := 60 * K₂
  have hn : 3 < n := by dsimp [n]; omega
  have hm : 3 < m := by dsimp [m]; omega
  obtain ⟨c₁, d₁, hc₁₀, hd₁₀, hc₁, hd₁, hp₁⟩ := certificate n hn s₁
  obtain ⟨c₂, d₂, hc₂₀, hd₂₀, hc₂, hd₂, hp₂⟩ := certificate m hm s₂
  let x₁ (l : ZMod p) : ℝ := ((l * U₁).val : ℝ) / p
  let x₂ (l : ZMod p) : ℝ := ((l * U₂).val : ℝ) / p
  let V₁ l := poly n c₁ (x₁ l)
  let V₂ l := poly m c₂ (x₂ l)
  let Q₁ l := poly n d₁ (x₁ l)
  let Q₂ l := poly m d₂ (x₂ l)
  let good₁ l := Int.fract (x₁ l - s₁) ≤ 3 / (n : ℝ)
  let good₂ l := Int.fract (x₂ l - s₂) ≤ 3 / (m : ℝ)
  have indicator (l : ZMod p) :
      V₁ l * V₂ l - Q₁ l * V₂ l - V₁ l * Q₂ l ≤ (if good₁ l ∧ good₂ l then 1 else 0) := by
    have ⟨hv₁, hv₁', hb₁⟩ := hp₁ (x₁ l)
    have ⟨hv₂, hv₂', hb₂⟩ := hp₂ (x₂ l)
    have hq₁ : 0 ≤ Q₁ l := (abs_nonneg _).trans hb₁
    have hq₂ : 0 ≤ Q₂ l := (abs_nonneg _).trans hb₂
    by_cases h₁l : good₁ l <;> by_cases h₂l : good₂ l
    · simp only [h₁l, h₂l, and_self, ite_true]
      have hm₁ : V₁ l * V₂ l ≤ 1 := by
        calc
          _ ≤ 1 * V₂ l := mul_le_mul_of_nonneg_right hv₁' hv₂
          _ ≤ _ := by simpa only [one_mul] using hv₂'
      exact (sub_le_self _ (mul_nonneg hv₁ hq₂)).trans
        ((sub_le_self _ (mul_nonneg hq₁ hv₂)).trans hm₁)
    · have hq : V₂ l ≤ Q₂ l := by
        simpa only [show ¬ Int.fract (x₂ l - s₂) ≤ 3 / (m : ℝ) from h₂l, ite_false, zero_sub,
          abs_neg, abs_of_nonneg hv₂] using hb₂
      have hh := mul_le_mul_of_nonneg_left hq hv₁
      have := mul_nonneg hq₁ hv₂
      simp only [h₂l, and_false, ite_false]
      linarith only [hh, this]
    · have hq : V₁ l ≤ Q₁ l := by
        simpa only [show ¬ Int.fract (x₁ l - s₁) ≤ 3 / (n : ℝ) from h₁l, ite_false, zero_sub,
          abs_neg, abs_of_nonneg hv₁] using hb₁
      have hh := mul_le_mul_of_nonneg_right hq hv₂
      have := mul_nonneg hv₁ hq₂
      simp only [h₁l, false_and, ite_false]
      linarith only [hh, this]
    · have hq : V₁ l ≤ Q₁ l := by
        simpa only [show ¬ Int.fract (x₁ l - s₁) ≤ 3 / (n : ℝ) from h₁l, ite_false, zero_sub,
          abs_neg, abs_of_nonneg hv₁] using hb₁
      have hh := mul_le_mul_of_nonneg_right hq hv₂
      have := mul_nonneg hv₁ hq₂
      simp only [h₁l, false_and, ite_false]
      linarith only [hh, this]
  let count := (univ : Finset (ZMod p)).filter (fun l => good₁ l ∧ good₂ l)
  have hsum := Finset.sum_le_sum (s := (univ : Finset (ZMod p))) (fun l _ => indicator l)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← sum_filter] at hsum
  have hcoerce (c d : ℤ → ℂ) (hc : ∀ k, c (-k) = star (c k)) (hd : ∀ k, d (-k) = star (d k))
      (a b : ℝ) (ha : c 0 = a) (hb : d 0 = b) :
      (∑ l, poly n c (x₁ l) * poly m d (x₂ l)) = a * b * p := by
    have he := pairPolySum (Nat.zero_lt_of_lt hn) (Nat.zero_lt_of_lt hm) U₁ U₂ h c d hc hd
    rw [ha, hb] at he
    exact_mod_cast he
  have ha : c₁ 0 = ((3 / (n : ℝ) : ℝ) : ℂ) := by simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat] using hc₁₀
  have hb : c₂ 0 = ((3 / (m : ℝ) : ℝ) : ℂ) := by simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat] using hc₂₀
  have hd : d₁ 0 = ((1 / (n : ℝ) : ℝ) : ℂ) := by simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one] using hd₁₀
  have he : d₂ 0 = ((1 / (m : ℝ) : ℝ) : ℂ) := by simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one] using hd₂₀
  have hA : ∑ l, V₁ l * V₂ l = (3 / (n : ℝ)) * (3 / (m : ℝ)) * p :=
    hcoerce c₁ c₂ hc₁ hc₂ _ _ ha hb
  have hB : ∑ l, Q₁ l * V₂ l = (1 / (n : ℝ)) * (3 / (m : ℝ)) * p :=
    hcoerce d₁ c₂ hd₁ hc₂ _ _ hd hb
  have hC : ∑ l, V₁ l * Q₂ l = (3 / (n : ℝ)) * (1 / (m : ℝ)) * p :=
    hcoerce c₁ d₂ hc₁ hd₂ _ _ ha he
  have hcount : (3 / (n : ℝ)) * (3 / (m : ℝ)) * p -
      (1 / (n : ℝ)) * (3 / (m : ℝ)) * p - (3 / (n : ℝ)) * (1 / (m : ℝ)) * p ≤
      (count.card : ℝ) := by
    simpa only [count, ← hA, ← hB, ← hC, Finset.sum_const, nsmul_eq_mul, mul_one] using hsum
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hnorm (k : ℕ) (hk : 0 < k) : 3 / ((60 * k : ℕ) : ℝ) = 1 / (20 * (k : ℝ)) := by
    push_cast
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
    ring
  have hdef : (3 / (n : ℝ)) * (3 / (m : ℝ)) * p -
      (1 / (n : ℝ)) * (3 / (m : ℝ)) * p - (3 / (n : ℝ)) * (1 / (m : ℝ)) * p =
      (1 / (1200 * (K₁ : ℝ) * (K₂ : ℝ))) * (p : ℝ) := by
    dsimp [n, m]
    push_cast
    have : (K₁ : ℝ) ≠ 0 := by exact_mod_cast h₁.ne'
    have : (K₂ : ℝ) ≠ 0 := by exact_mod_cast h₂.ne'
    field_simp
    ring
  rw [hdef] at hcount
  dsimp only
  apply (le_div_iff₀ hp).mpr
  simpa only [count, good₁, good₂, n, m, hnorm K₁ h₁, hnorm K₂ h₂, x₁, x₂] using hcount

private theorem arcCertificate : ArcCertificate := by
  intro n hn s
  let shift : ℤ → ℂ := fun k =>
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (s : ℂ)))
  refine ⟨fun k => ClosedArcTrigSandwichAux.v0 n 3 k * shift k,
    fun k => ClosedArcTrigSandwichAux.q0 n 3 k * shift k, ?_, ?_, ?_, ?_, ?_⟩
  · simp [shift, ClosedArcTrigSandwichAux.v0_zero]
  · simp [shift, ClosedArcTrigSandwichAux.q0_zero n 3 (by omega : 1 ≤ n)]
  · intro k
    have hshift : shift (-k) = star (shift k) := by
      simp only [shift, Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, Int.cast_neg]
      ring
    dsimp only
    rw [ClosedArcTrigSandwichAux.v0_neg, hshift, star_mul']
  · intro k
    have hshift : shift (-k) = star (shift k) := by
      simp only [shift, Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, Int.cast_neg]
      ring
    dsimp only
    rw [ClosedArcTrigSandwichAux.q0_neg, hshift, star_mul']
  · intro x
    have hshift_poly (c : ℤ → ℂ) :
        poly n (fun k => c k * shift k) x = ClosedArcTrigSandwichAux.trigPoly n c (x - s) := by
      unfold poly ClosedArcTrigSandwichAux.trigPoly band
      apply congrArg Complex.re
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc]
      apply congrArg (c k * ·)
      simp only [phase, shift, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hshift_poly, hshift_poly]
    exact ClosedArcTrigSandwichAux.pointwise_bounds_zero n 3 (by decide) hn (x - s)

theorem windowCount {p K₁ K₂ : ℕ} [NeZero p] (h₁ : 0 < K₁) (h₂ : 0 < K₂)
    (U₁ U₂ : ZMod p) (s₁ s₂ : ℝ)
    (h : ∀ a b : ℤ, a.natAbs < 60*K₁ → b.natAbs < 60*K₂ →
      (a : ZMod p)*U₁ + (b : ZMod p)*U₂ = 0 → a = 0 ∧ b = 0) :
    let hits : Finset (ZMod p) := Finset.univ.filter (fun l : ZMod p =>
      Int.fract (((l*U₁).val : ℝ) / (p : ℝ) - s₁) ≤ 1/(20*(K₁ : ℝ)) ∧
      Int.fract (((l*U₂).val : ℝ) / (p : ℝ) - s₂) ≤ 1/(20*(K₂ : ℝ)))
    1/(1200*(K₁ : ℝ)*(K₂ : ℝ)) ≤ (hits.card : ℝ)/(p : ℝ) :=
  windowCountOfArc arcCertificate h₁ h₂ U₁ U₂ s₁ s₂ h

end LargePrimeCommonShift

namespace LargePrimeCommonShift

private def augmentedDet {n : ℕ} (R : Matrix (Fin n) (Fin (n + 2)) ℤ)
    (v w : Fin (n + 2) → ℤ) : ℤ := (consRow (consRow R w) v).det

private theorem augmentedDetSwap {n : ℕ} (R : Matrix (Fin n) (Fin (n + 2)) ℤ)
    (v w : Fin (n + 2) → ℤ) : augmentedDet R v w = -augmentedDet R w v := by
  let j₁ : Fin (n + 2) := (0 : Fin (n + 1)).succ
  have hj : (0 : Fin (n + 2)) ≠ j₁ := (Fin.succ_ne_zero _).symm
  let σ := Equiv.swap (0 : Fin (n + 2)) j₁
  have heq : (consRow (consRow R v) w).submatrix σ id = consRow (consRow R w) v := by
    ext i j
    refine Fin.cases ?_ (fun t => ?_) i
    · rw [Matrix.submatrix_apply, id_eq, show σ 0 = j₁ from Equiv.swap_apply_left _ _]
      rfl
    · refine Fin.cases ?_ (fun k => ?_) t
      · change (consRow (consRow R v) w).submatrix σ id j₁ j = _
        rw [Matrix.submatrix_apply, id_eq, show σ j₁ = 0 from Equiv.swap_apply_right _ _]
        rfl
      · have hne : k.succ.succ ≠ j₁ := by
          intro h
          exact Fin.succ_ne_zero k (Fin.succ_injective _ h)
        rw [Matrix.submatrix_apply, id_eq, show σ k.succ.succ = k.succ.succ from
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne]
        rfl
  unfold augmentedDet
  rw [← heq, Matrix.det_permute, show Equiv.Perm.sign σ = -1 from Equiv.Perm.sign_swap hj]
  simp

private abbrev pairDot {m : ℕ} (v w : Fin m → ℤ) : ℤ := ∑ j, v j * w j

private theorem orthogonalHeadDet {n : ℕ} (R : Matrix (Fin n) (Fin (n + 2)) ℤ)
    (a b v w : Fin (n + 2) → ℤ)
    (k l : Fin (n + 2)) (hak : a k ≠ 0) (hbl : b l ≠ 0) (hal : a l = 0)
    (haR : ∀ i, pairDot (R i) a = 0) (hbR : ∀ i, pairDot (R i) b = 0)
    (hvA : pairDot v a = 0) (hvB : pairDot v b = 0) : augmentedDet R v w = 0 := by
  let B := consRow (consRow R w) v
  have vanishes (x : Fin (n + 2) → ℤ)
      (hx : x ≠ 0) (hv : pairDot v x = 0) (hw : pairDot w x = 0)
      (hR : ∀ i, pairDot (R i) x = 0) : B.det = 0 := by
    by_contra hz
    have hh : B *ᵥ x = B *ᵥ 0 := by
      ext i
      rw [Matrix.mulVec_zero]
      change (B *ᵥ x) i = 0
      refine Fin.cases ?_ (fun t => ?_) i
      · simpa only [B, Matrix.mulVec, dotProduct, consRow_zero] using hv
      · refine Fin.cases ?_ (fun k => ?_) t
        · simpa only [B, Matrix.mulVec, dotProduct, consRow_succ, consRow_zero] using hw
        · simpa only [B, Matrix.mulVec, dotProduct, consRow_succ] using hR k
    exact hx (Matrix.mulVec_injective_of_det_ne_zero hz hh)
  by_cases hwa : pairDot w a = 0
  · exact vanishes a (fun h => hak (congrFun h k)) hvA hwa haR
  · let x (j : Fin (n + 2)) := pairDot w b * a j - pairDot w a * b j
    have hx : x ≠ 0 := by
      intro he
      have hl := congrFun he l
      simp only [x, hal, mul_zero, zero_sub, Pi.zero_apply, neg_eq_zero] at hl
      exact (mul_ne_zero hwa hbl) hl
    have hdot (y : Fin (n + 2) → ℤ) :
        pairDot y x = pairDot w b * pairDot y a - pairDot w a * pairDot y b := by
      calc
        _ = ∑ j, (pairDot w b * (y j * a j) - pairDot w a * (y j * b j)) := by
          apply Finset.sum_congr rfl
          intro j _
          dsimp only [x]
          ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact vanishes x hx (by simp [hdot, hvA, hvB]) (by rw [hdot]; ring)
      (fun i => by simp [hdot, haR, hbR])

private theorem detFromDualRows {n : ℕ} (R : Matrix (Fin n) (Fin (n + 2)) ℤ)
    (a b f g : Fin (n + 2) → ℤ) (k l : Fin (n + 2))
    (hak : a k ≠ 0) (hbl : b l ≠ 0) (hal : a l = 0)
    (haR : ∀ i, pairDot (R i) a = 0) (hbR : ∀ i, pairDot (R i) b = 0)
    (hfA : pairDot f a = 1) (hfB : pairDot f b = 0)
    (hgA : pairDot g a = 0) (hgB : pairDot g b = 1)
    (v w : Fin (n + 2) → ℤ) :
    augmentedDet R v w = augmentedDet R f g *
      (pairDot v a * pairDot w b - pairDot v b * pairDot w a) := by
  have hdecomp (x y : Fin (n + 2) → ℤ) : augmentedDet R x y =
      pairDot x a * augmentedDet R f y + pairDot x b * augmentedDet R g y := by
    let d (j : Fin (n + 2)) := x j - pairDot x a * f j - pairDot x b * g j
    have hdDot (c : Fin (n + 2) → ℤ) : pairDot d c =
        pairDot x c - pairDot x a * pairDot f c - pairDot x b * pairDot g c := by
      dsimp only [pairDot, d]
      simp_rw [sub_mul, mul_assoc]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hdA : pairDot d a = 0 := by simp [hdDot, hfA, hgA]
    have hdB : pairDot d b = 0 := by simp [hdDot, hfB, hgB]
    have hz := orthogonalHeadDet R a b d y k l hak hbl hal haR hbR hdA hdB
    unfold augmentedDet at hz ⊢
    simp only [det_consRow] at hz ⊢
    dsimp only [d] at hz
    simp_rw [sub_mul, mul_assoc] at hz
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hz
    linarith only [hz]
  have hdiag (x : Fin (n + 2) → ℤ) : augmentedDet R x x = 0 := by
    have hr := augmentedDetSwap R x x
    omega
  have h₁ := hdecomp w f
  have h₂ := hdecomp w g
  rw [hdiag f, mul_zero, zero_add, augmentedDetSwap R g f] at h₁
  rw [hdiag g, mul_zero, add_zero] at h₂
  rw [hdecomp v w, augmentedDetSwap R f w, augmentedDetSwap R g w, h₁, h₂]
  ring

end LargePrimeCommonShift

namespace LargePrimeCommonShift

private theorem singleRowDet {S : Type*} [CommRing S] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) S) (j : Fin (n + 1)) :
    (consRow A (Pi.single j 1)).det = cofactor A j := by
  rw [det_consRow, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

theorem signedTwoColumnDeletion {n : ℕ} (R : Matrix (Fin n) (Fin (n + 2)) ℤ)
    (i j : Fin (n + 2)) (h : i < j) :
    ∃ skip : Fin n ↪ Fin (n + 2),
      StrictMono skip ∧ (∀ k, skip k ≠ i ∧ skip k ≠ j) ∧
      (-1 : ℤ)^(i.val+j.val) * (R.submatrix id skip).det =
        -augmentedDet R (Pi.single i 1) (Pi.single j 1) := by
  let j' := j.pred (ne_of_gt (Fin.zero_le i |>.trans_lt h))
  have hij : i.succAbove j' = j := Fin.succAbove_pred_of_lt i j h
  let skip : Fin n ↪ Fin (n + 2) := j'.succAboveEmb.trans i.succAboveEmb
  refine ⟨skip, ?_, ?_, ?_⟩
  · exact (Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove j')
  · intro k
    change i.succAbove (j'.succAbove k) ≠ i ∧ i.succAbove (j'.succAbove k) ≠ j
    refine ⟨Fin.succAbove_ne _ _, ?_⟩
    rw [← hij]
    exact fun he => Fin.succAbove_ne j' k (Fin.succAbove_right_injective he)
  · unfold augmentedDet
    rw [singleRowDet, cofactor]
    have hsub : (consRow R (Pi.single j 1)).submatrix id i.succAbove =
        consRow (R.submatrix id i.succAbove) (Pi.single j' 1) := by
      ext k t
      refine Fin.cases ?_ (fun l => ?_) k
      · simp only [Matrix.submatrix_apply, id_eq, consRow_zero]
        by_cases ht : t = j'
        · subst t
          simp [hij]
        · have hn : i.succAbove t ≠ j := fun he =>
            ht (Fin.succAbove_right_injective (he.trans hij.symm))
          simp [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne ht]
      · rfl
    rw [hsub, singleRowDet, cofactor]
    have hM : ((R.submatrix id i.succAbove).submatrix id j'.succAbove) =
        R.submatrix id skip := rfl
    rw [hM]
    have he : i.val + j.val = (i.val + j'.val) + 1 := by
      have he' := congrArg Fin.val (Fin.succ_pred j (ne_of_gt (Fin.zero_le i |>.trans_lt h)))
      change j'.val + 1 = j.val at he'
      omega
    rw [he, pow_succ, pow_add]
    ring

end LargePrimeCommonShift

namespace LargePrimeCommonShift

private theorem determinantRowProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (H : Fin n → ℕ) (hH : ∀ i j, (A i j).natAbs ≤ H i) :
    A.det.natAbs ≤ n.factorial * ∏ i, H i := by
  classical
  rw [Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), ∏ i, H i := by
      apply Finset.sum_le_sum
      intro σ _
      have hsign : ((Equiv.Perm.sign σ : ℤˣ) : ℤ).natAbs = 1 :=
        Int.isUnit_iff_natAbs_eq.mp (Equiv.Perm.sign σ).isUnit
      rw [Int.natAbs_mul, Int.natAbs_prod]
      change ((Equiv.Perm.sign σ : ℤˣ) : ℤ).natAbs * (∏ i, (A (σ i) i).natAbs) ≤ _
      rw [hsign, one_mul]
      calc
        _ ≤ ∏ i, H (σ i) := Finset.prod_le_prod fun i _ => hH (σ i) i
        _ = _ := Equiv.prod_comp σ H
    _ = _ := by simp [Fintype.card_perm]

theorem liftSupportedKernel {p : ℕ} [Fact p.Prime] (R : Fin 9 → Row)
    (u : Fin 11 → ZMod p) (J : Finset (Fin 11)) (k l : Fin 11)
    (hk : k ∈ J) (hl : l ∉ J)
    (hp : 2609286180043468971676 ≤ p)
    (hR : ∀ i, ShortRow (if i.val < 8 then 39 else 49) 3 (R i))
    (hRI : LinearIndependent (ZMod p) (fun i j => (R i j : ZMod p)))
    (hu : ∀ j, u j ≠ 0)
    (hRu : ∀ i, ∑ j, (R i j : ZMod p) * (if j ∈ J then u j else 0) = 0)
    (hRu' : ∀ i, ∑ j, (R i j : ZMod p) * (if j ∈ J then 0 else u j) = 0) :
    ∃ (a : Row) (U : ZMod p), U ≠ 0 ∧
      (∀ j, j ∈ J ↔ a j ≠ 0) ∧
      (∀ i, ∑ j, R i j * a j = 0) ∧
      (∀ j, (if j ∈ J then u j else 0) = (a j : ZMod p) * U) ∧
      augmentedDet (Matrix.of R) (Pi.single k 1) (Pi.single l 1) ≠ 0 := by
  classical
  let Rmat : Matrix (Fin 9) (Fin 11) ℤ := Matrix.of R
  let e : Row := Pi.single l 1
  let A := consRow Rmat e
  let F : ℤ →+* ZMod p := Int.castRingHom _
  let B := A.map F
  let C : Fin 9 → Fin 11 → ZMod p := fun i j => (R i j : ZMod p)
  let v : Fin 11 → ZMod p := fun j => if j ∈ J then u j else 0
  let w : Fin 11 → ZMod p := Pi.single l 1
  have hcastE (j) : F (e j) = w j := by
    by_cases h : j = l
    · subst j; simp [e, w, F]
    · simp [e, w, F, Pi.single_eq_of_ne h]
  have hrows : (fun i j => B i j) = Fin.cons w C := by
    funext i j
    refine Fin.cases ?_ (fun t => ?_) i
    · exact hcastE j
    · rfl
  let L' : (Fin 11 → ZMod p) →ₗ[ZMod p] (ZMod p) :=
    ∑ j, v j • LinearMap.proj j
  have hEval (a : Fin 11 → ZMod p) : L' a = ∑ j, a j * v j := by
    simp [L', mul_comm]
  have hL' : L' w = 0 := by
    rw [hEval, Finset.sum_eq_single l]
    · simp [w, v, hl]
    · intro j _ hj
      simp [w, Pi.single_eq_of_ne hj]
    · simp
  have hBv (i : Fin 10) : ∑ j, B i j * v j = 0 := by
    change ∑ j, (fun i j => B i j) i j * v j = 0
    rw [hrows]
    refine Fin.cases ?_ (fun t => ?_) i
    · simpa only [Fin.cons_zero, ← hEval] using hL'
    · exact hRu _
  -- Membership in the span is excluded by a second kernel vector, supported on the complement.
  let v' : Fin 11 → ZMod p := fun j => if j ∈ J then 0 else u j
  have hBI :
      LinearIndependent (ZMod p) (fun i j => B i j) := by
    let P : (Fin 11 → ZMod p) →ₗ[ZMod p] ZMod p :=
      ∑ j, v' j • LinearMap.proj j
    have hP (a : Fin 11 → ZMod p) : P a = ∑ j, a j * v' j := by simp [P, mul_comm]
    have hspan : Submodule.span (ZMod p) (Set.range C) ≤ P.ker :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact LinearMap.mem_ker.mpr ((hP _).trans (hRu' i)))
    have hw : w ∉ Submodule.span (ZMod p) (Set.range C) := by
      intro h
      have hn := LinearMap.mem_ker.mp (hspan h)
      rw [hP, Finset.sum_eq_single l] at hn
      · exact hu l (by simpa [w, v', hl] using hn)
      · intro j _ hj
        simp [w, Pi.single_eq_of_ne hj]
      · simp
    rw [hrows]
    exact LinearIndependent.finCons hRI hw
  have hvk : v k ≠ 0 := by simpa [v, hk] using hu k
  obtain ⟨hBk, U, hU, hker⟩ := cofactorUnit B v k hBI hvk hBv
  let a := cofactor A
  have hmap (j : Fin 11) : ((a j : ℤ) : ZMod p) = cofactor B j := map_cofactor F A j
  have hmod (j : Fin 11) : v j = ((a j : ℤ) : ZMod p) * U :=
    (hker j).trans (congrArg (· * U) (hmap j).symm)
  have hsmall (j : Fin 11) : (a j).natAbs < p := by
    let H : Fin 10 → ℕ := Fin.cons 1 (fun (i : Fin 9) => if i.val < 8 then 39 else 49)
    have hH (i q : Fin 10) : ((A.submatrix id j.succAbove) i q).natAbs ≤ H i := by
      refine Fin.cases ?_ (fun t => ?_) i
      · change (e (j.succAbove q)).natAbs ≤ 1
        by_cases h : j.succAbove q = l <;> simp [e, h, Pi.single_eq_of_ne]
      · exact (hR t).1 _
    have hn := determinantRowProduct (A.submatrix id j.succAbove) H hH
    have ha : (a j).natAbs = (A.submatrix id j.succAbove).det.natAbs := by
      simp [a, cofactor, Int.natAbs_mul, Int.natAbs_pow]
    have hnum : (10 : ℕ).factorial * ∏ i, H i < 2609286180043468971676 := by decide
    rw [ha]
    exact (hn.trans_lt hnum).trans_le hp
  have hdet : augmentedDet (Matrix.of R) (Pi.single k 1) (Pi.single l 1) ≠ 0 := by
    unfold augmentedDet
    rw [singleRowDet]
    intro hz
    change cofactor A k = 0 at hz
    exact hBk (by rw [← hmap]; change ((cofactor A k : ℤ) : ZMod p) = 0; rw [hz, Int.cast_zero])
  refine ⟨a, U, hU, ?_, fun i => cofactor_kernel A i.succ, hmod, hdet⟩
  intro j
  constructor
  · intro hj hzero
    apply hu j
    simpa [v, hj, hzero] using hmod j
  · intro haj
    by_contra hj
    have hz : ((a j : ℤ) : ZMod p) * U = 0 := by simpa [v, hj] using (hmod j).symm
    exact (mul_ne_zero (smallIntCast_ne_zero haj (hsmall j)) hU) hz

end LargePrimeCommonShift

namespace LargePrimeCommonShift

private theorem dvd_foldGcd (d b : ℕ) (L : List ℕ) :
    d ∣ L.foldl Nat.gcd b ↔ d ∣ b ∧ ∀ x ∈ L, d ∣ x := by
  induction L generalizing b with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons, ih, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hb, ha⟩, hL⟩
      exact ⟨hb, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ ha) (hL x)⟩
    · rintro ⟨hb, hall⟩
      exact ⟨⟨hb, hall a (List.mem_cons_self ..)⟩, fun x hx => hall x (List.mem_cons_of_mem a hx)⟩

private theorem gcd_ofFn {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).foldl Nat.gcd 0 = Finset.univ.gcd f := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro i _
    exact (dvd_foldGcd _ 0 _).mp dvd_rfl |>.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · apply (dvd_foldGcd _ 0 _).mpr
    refine ⟨dvd_zero _, ?_⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact Finset.gcd_dvd (Finset.mem_univ i)

theorem primitiveSupportedKernel {p : ℕ} [Fact p.Prime] (R : Fin 9 → Row)
    (u : Fin 11 → ZMod p) (J : Finset (Fin 11)) (k : Fin 11) (hk : k ∈ J)
    (hu : u k ≠ 0) (a : Row) (U : ZMod p)
    (ha : ∀ j, j ∈ J ↔ a j ≠ 0)
    (haR : ∀ i, ∑ j, R i j * a j = 0)
    (haU : ∀ j, (if j ∈ J then u j else 0) = (a j : ZMod p) * U) :
    ∃ (b : Row) (W : ZMod p), W ≠ 0 ∧
      (∀ j, j ∈ J ↔ b j ≠ 0) ∧
      (List.ofFn (fun j => (b j).natAbs)).foldl Nat.gcd 0 = 1 ∧
      (∀ i, ∑ j, R i j * b j = 0) ∧
      ∀ j, (if j ∈ J then u j else 0) = (b j : ZMod p) * W := by
  classical
  let g := Finset.univ.gcd fun j => (a j).natAbs
  have hk' : a k ≠ 0 := (ha k).mp hk
  have hg : g ≠ 0 := by
    intro hg
    exact hk' (Int.natAbs_eq_zero.mp ((Finset.gcd_eq_zero_iff.mp hg) k (Finset.mem_univ k)))
  have hgd (j : Fin 11) : (g : ℤ) ∣ a j := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Finset.gcd_dvd (Finset.mem_univ j)
  let b (j : Fin 11) := a j / (g : ℤ)
  have hdecomp (j) : a j = b j * (g : ℤ) := (Int.ediv_mul_cancel (hgd j)).symm
  have hdecompNat (j) : (a j).natAbs = g * (b j).natAbs := by
    rw [hdecomp j, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  have hgcd : (List.ofFn (fun j => (b j).natAbs)).foldl Nat.gcd 0 = 1 := by
    rw [gcd_ofFn]
    exact Finset.extract_gcd' _ _ ⟨k, Finset.mem_univ _, Int.natAbs_ne_zero.mpr hk'⟩
      (fun j _ => hdecompNat j)
  let W : ZMod p := (g : ZMod p) * U
  have hmod (j) : (if j ∈ J then u j else 0) = ((b j : ℤ) : ZMod p) * W := by
    rw [haU, hdecomp, Int.cast_mul, Int.cast_natCast, mul_assoc]
  refine ⟨b, W, ?_, ?_, hgcd, ?_, hmod⟩
  · intro hw
    apply hu
    simpa [hk, hw] using hmod k
  · intro j
    rw [ha, hdecomp, mul_ne_zero_iff]
    simp [hg]
  · intro i
    apply (mul_eq_zero.mp (show (∑ j, R i j * b j) * (g : ℤ) = 0 by
      rw [Finset.sum_mul]
      simpa only [mul_assoc, ← hdecomp] using haR i)).resolve_right
    exact_mod_cast hg

end LargePrimeCommonShift

namespace LargePrimeCommonShift

theorem primitiveKernelPair {p : ℕ} [Fact p.Prime] (R E : Fin 9 → Row)
    (J : Finset (Fin 11)) (u : Fin 11 → ZMod p)
    (hp : 2609286180043468971676 ≤ p)
    (hR : ∀ i, ShortRow (if i.val < 8 then 39 else 49) 3 (R i))
    (hRI : LinearIndependent (ZMod p) (fun i j => (R i j : ZMod p)))
    (hEI : LinearIndependent (ZMod p) (fun i j => (E i j : ZMod p)))
    (hu : ∀ j, u j ≠ 0) (hJ : J.Nonempty) (hJ' : ∃ j, j ∉ J)
    (hErel : ∀ i, ∑ j, (E i j : ZMod p) * u j = 0)
    (hEblock : ∀ i, (∀ j, j ∉ J → E i j = 0) ∨ (∀ j ∈ J, E i j = 0))
    (hEnoexpand : ∀ i, ¬ LinearIndependent (ZMod p)
      (fun j k => (((Fin.snoc R (E i) : Fin 10 → Row) j k : ℤ) : ZMod p))) :
    ∃ (a b : Row), (∀ j, (j ∈ J ↔ a j ≠ 0) ∧ (j ∉ J ↔ b j ≠ 0)) ∧
      (List.ofFn (fun j => (a j).natAbs)).foldl Nat.gcd 0 = 1 ∧
      (List.ofFn (fun j => (b j).natAbs)).foldl Nat.gcd 0 = 1 ∧
      (∀ i, (∑ j, R i j * a j) = 0 ∧ (∑ j, R i j * b j) = 0) ∧
      (∃ U₁ U₂ : ZMod p, U₁ ≠ 0 ∧ U₂ ≠ 0 ∧
        ∀ j, u j = (a j : ZMod p) * U₁ + (b j : ZMod p) * U₂) ∧
      ∃ k ∈ J, ∃ l ∉ J, augmentedDet (Matrix.of R) (Pi.single k 1) (Pi.single l 1) ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ := hJ
  obtain ⟨l, hl⟩ := hJ'
  let A : Fin 9 → Fin 11 → ZMod p := fun i j => (R i j : ZMod p)
  let B : Fin 9 → Fin 11 → ZMod p := fun i j => (E i j : ZMod p)
  have hb (i) : (∀ j, j ∉ J → B i j = 0) ∨ (∀ j ∈ J, B i j = 0) := by
    rcases hEblock i with hi | hi
    · exact Or.inl (fun j hj => by simp [B, hi j hj])
    · exact Or.inr (fun j hj => by simp [B, hi j hj])
  have hno (i) : ¬ LinearIndependent (ZMod p) (Fin.snoc A (B i)) := by
    have heq : (Fin.snoc A (B i) : Fin 10 → Fin 11 → ZMod p) =
        fun j k => (((Fin.snoc R (E i) : Fin 10 → Row) j k : ℤ) : ZMod p) := by
      funext j k
      refine Fin.lastCases ?_ (fun t => ?_) j
      · simp only [Fin.snoc_last, B]
      · simp only [Fin.snoc_castSucc, A]
    rw [heq]
    exact hEnoexpand i
  obtain ⟨h₁, h₂⟩ := splitModularKernel A B J u hRI hEI hErel hb hno
  let J' := Finset.univ.filter fun j => j ∉ J
  have hJ'mem (j : Fin 11) : j ∈ J' ↔ j ∉ J := by simp [J']
  have h₁' (i) : ∑ j, (R i j : ZMod p) * (if j ∈ J' then 0 else u j) = 0 := by
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans (h₁ i)
    by_cases hj : j ∈ J <;> simp [A, hJ'mem, hj]
  have h₂' (i) : ∑ j, (R i j : ZMod p) * (if j ∈ J' then u j else 0) = 0 := by
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans (h₂ i)
    by_cases hj : j ∈ J <;> simp [A, hJ'mem, hj]
  obtain ⟨a₀, V₁, _, ha₀, haR₀, haU₀, hdet⟩ :=
    liftSupportedKernel R u J k l hk hl hp hR hRI hu h₁ h₂
  obtain ⟨b₀, V₂, _, hb₀, hbR₀, hbU₀, _⟩ :=
    liftSupportedKernel R u J' l k ((hJ'mem l).mpr hl) (fun h => (hJ'mem k).mp h hk)
      hp hR hRI hu h₂' h₁'
  obtain ⟨a, U₁, hU₁, ha, hga, haR, haU⟩ :=
    primitiveSupportedKernel R u J k hk (hu k) a₀ V₁ ha₀ haR₀ haU₀
  obtain ⟨b, U₂, hU₂, hb, hgb, hbR, hbU⟩ :=
    primitiveSupportedKernel R u J' l ((hJ'mem l).mpr hl) (hu l) b₀ V₂ hb₀ hbR₀ hbU₀
  refine ⟨a, b, fun j => ⟨ha j, (hJ'mem j).symm.trans (hb j)⟩, hga, hgb,
    fun i => ⟨haR i, hbR i⟩, ⟨U₁, U₂, hU₁, hU₂, ?_⟩, k, hk, l, hl, hdet⟩
  intro j
  rw [← haU, ← hbU]
  by_cases hj : j ∈ J <;> simp [hj, hJ'mem]

end LargePrimeCommonShift

namespace LargePrimeCommonShift

private theorem intGcdOfNatAbs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    s.gcd f = ((s.gcd (fun i => (f i).natAbs) : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, ih, ← Int.coe_gcd]
    rfl

private theorem primitiveDualRow {n : ℕ} (a b : Fin n → ℤ)
    (ha : (List.ofFn (fun j => (a j).natAbs)).foldl Nat.gcd 0 = 1)
    (hdisj : ∀ j, a j ≠ 0 → b j = 0) :
    ∃ f : Fin n → ℤ, pairDot f a = 1 ∧ pairDot f b = 0 := by
  classical
  have ha' : (Finset.univ : Finset (Fin n)).gcd a = 1 := by
    rw [intGcdOfNatAbs, ← gcd_ofFn, ha]
    rfl
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul Finset.univ a
  let f j := if a j = 0 then 0 else g j
  refine ⟨f, ?_, ?_⟩
  · calc
      _ = ∑ j, a j * g j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : a j = 0 <;> simp [f, h, mul_comm]
      _ = 1 := hg.symm.trans ha'
  · apply Finset.sum_eq_zero
    intro j _
    by_cases h : a j = 0 <;> simp [f, h, hdisj]

theorem primitiveSignedMinors {n : ℕ} (R : Matrix (Fin n) (Fin (n + 2)) ℤ)
    (a b : Fin (n + 2) → ℤ) (k l : Fin (n + 2))
    (hak : a k ≠ 0) (hbl : b l ≠ 0)
    (hdisj : ∀ j, a j ≠ 0 → b j = 0)
    (haR : ∀ i, pairDot (R i) a = 0) (hbR : ∀ i, pairDot (R i) b = 0)
    (hga : (List.ofFn (fun j => (a j).natAbs)).foldl Nat.gcd 0 = 1)
    (hgb : (List.ofFn (fun j => (b j).natAbs)).foldl Nat.gcd 0 = 1)
    (hnz : augmentedDet R (Pi.single k 1) (Pi.single l 1) ≠ 0) :
    ∃ (γ : ℤ) (skip : Fin (n + 2) → Fin (n + 2) → (Fin n ↪ Fin (n + 2))),
      γ ≠ 0 ∧
      (∀ v w, augmentedDet R v w =
        -γ * (pairDot v a * pairDot w b - pairDot v b * pairDot w a)) ∧
      ∀ i j, i < j → StrictMono (skip i j) ∧
        (∀ r, skip i j r ≠ i ∧ skip i j r ≠ j) ∧
        (-1 : ℤ)^(i.val+j.val) * (R.submatrix id (skip i j)).det =
          γ * (a i * b j - a j * b i) := by
  classical
  have hdisj' (j) (h : b j ≠ 0) : a j = 0 := by
    by_contra hn
    exact h (hdisj j hn)
  obtain ⟨f, hfA, hfB⟩ := primitiveDualRow a b hga hdisj
  obtain ⟨g, hgB, hgA⟩ := primitiveDualRow b a hgb hdisj'
  have hdot (v : Fin (n + 2) → ℤ) (i : Fin (n + 2)) :
      pairDot (Pi.single i 1) v = v i := by
    unfold pairDot
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hfac (i j : Fin (n + 2)) :
      augmentedDet R (Pi.single i 1) (Pi.single j 1) =
        augmentedDet R f g * (a i * b j - b i * a j) := by
    simpa only [hdot] using
      detFromDualRows R a b f g k l hak hbl (hdisj' l hbl) haR hbR hfA hfB hgA hgB
        (Pi.single i 1) (Pi.single j 1)
  have hγ : augmentedDet R f g ≠ 0 := by
    intro hz
    exact hnz (by simp [hfac, hz])
  have hex (i j : Fin (n + 2)) := fun h : i < j => signedTwoColumnDeletion R i j h
  let skip (i j : Fin (n + 2)) : Fin n ↪ Fin (n + 2) :=
    if h : i < j then (hex i j h).choose else Fin.castAddEmb 2
  refine ⟨-augmentedDet R f g, skip, neg_ne_zero.mpr hγ, ?_, ?_⟩
  · intro v w
    rw [neg_neg]
    exact detFromDualRows R a b f g k l hak hbl (hdisj' l hbl) haR hbR hfA hfB hgA hgB v w
  · intro i j hij
    obtain ⟨hmono, hskip, hsign⟩ := (hex i j hij).choose_spec
    dsimp only [skip]
    rw [dite_eq_left hij]
    refine ⟨hmono, hskip, ?_⟩
    rw [hsign, hfac]
    ring

end LargePrimeCommonShift

namespace LargePrimeCommonShift

private theorem gramConsDet {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ)
    (horth : ∀ i, pairDot (R i) v = 0) :
    (consRow R v * (consRow R v)ᵀ).det = pairDot v v * (R * Rᵀ).det := by
  let B := consRow R v
  change (B * Bᵀ).det = _
  have h00 : (B * Bᵀ) 0 0 = pairDot v v := by
    simp [B, Matrix.mul_apply, consRow_zero]
  have h0 (j : Fin m) : (B * Bᵀ) 0 j.succ = 0 := by
    simpa [B, Matrix.mul_apply, consRow_zero, consRow_succ, mul_comm (v _)] using horth j
  have hm : (B * Bᵀ).submatrix Fin.succ (Fin.succAbove 0) = R * Rᵀ := by
    ext i j
    simp [B, Matrix.mul_apply, consRow_succ]
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · rw [h00, hm]
    simp
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hj
    simp [h0]
  · simp

private theorem gramKernelFactor {n : ℕ} (R : Matrix (Fin n) (Fin (n + 2)) ℤ)
    (a b : Fin (n + 2) → ℤ) (k l : Fin (n + 2))
    (hak : a k ≠ 0) (hbl : b l ≠ 0)
    (hdisj : ∀ j, a j ≠ 0 → b j = 0)
    (haR : ∀ i, pairDot (R i) a = 0) (hbR : ∀ i, pairDot (R i) b = 0)
    (γ : ℤ)
    (hF : augmentedDet R a b = γ * (pairDot a a * pairDot b b - pairDot a b * pairDot b a)) :
    γ^2 * (pairDot a a * pairDot b b) = (R * Rᵀ).det := by
  have hzero : pairDot a b = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : a j = 0 <;> simp [h, hdisj]
  have hzero' : pairDot b a = 0 := by simpa only [pairDot, mul_comm] using hzero
  have hspec : augmentedDet R a b = γ * (pairDot a a * pairDot b b) := by
    simpa [hzero, hzero'] using hF
  let M := consRow (consRow R b) a
  have ha (i : Fin (n + 1)) : pairDot (M.submatrix Fin.succ id i) a = 0 := by
    refine Fin.cases ?_ (fun t => ?_) i
    · exact hzero'
    · exact haR _
  have hblockA : (M * Mᵀ).det = pairDot a a *
      (consRow R b * (consRow R b)ᵀ).det := gramConsDet _ _ ha
  have hblockB := gramConsDet R b hbR
  have hdet : (M * Mᵀ).det = (γ * (pairDot a a * pairDot b b)) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← pow_two]
    exact congrArg (· ^ 2) hspec
  have hpos (v : Fin (n + 2) → ℤ) (j : Fin (n + 2)) (hj : v j ≠ 0) :
      0 < pairDot v v := by
    have hle : v j * v j ≤ pairDot v v :=
      Finset.single_le_sum (f := fun j => v j * v j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ _)
    exact (by simpa only [pow_two] using sq_pos_of_ne_zero hj : 0 < v j * v j).trans_le hle
  have hn : pairDot a a * pairDot b b ≠ 0 :=
    (mul_pos (hpos a k hak) (hpos b l hbl)).ne'
  apply mul_right_cancel₀ hn
  rw [hblockB, hdet] at hblockA
  linear_combination hblockA

private theorem boundPrimitiveProducts (R : Fin 9 → Row) (a b : Row) (J : Finset (Fin 11))
    (hR : ∀ i, ShortRow (if i.val < 8 then 39 else 49) 3 (R i))
    (ha : ∀ j, j ∈ J ↔ a j ≠ 0) (hb : ∀ j, j ∉ J ↔ b j ≠ 0)
    (γ : ℤ) (hγ : γ ≠ 0)
    (hGram : γ^2 * (pairDot a a * pairDot b b) = ((Matrix.of R) * (Matrix.of R)ᵀ).det) :
    ((∑ j, (a j).natAbs) * (∑ j, (b j).natAbs))^2 ≤ 30 * (3 ^ 9 * 39 ^ 16 * 49 ^ 2) := by
  classical
  let A : Matrix (Fin 9) (Fin 11) ℤ := Matrix.of R
  let H (i : Fin 9) : ℕ := 3 * (if i.val < 8 then 39 else 49)^2
  have hRow (i : Fin 9) : (∑ j, (A i j)^2) ≤ (H i : ℤ) :=
    rowSqBound (R i) (hR i)
  have hprod : (∏ i, H i) = 3 ^ 9 * 39 ^ 16 * 49 ^ 2 := by decide
  have hdet := (gramIntBound A).trans
    (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))
      (fun i _ => hRow i))
  have hprod' : (∏ i, (H i : ℤ)) = ((3 ^ 9 * 39 ^ 16 * 49 ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast hprod
  rw [hprod', ← hGram] at hdet
  have hnon (v : Row) : 0 ≤ pairDot v v := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hle : pairDot a a * pairDot b b ≤ ((3 ^ 9 * 39 ^ 16 * 49 ^ 2 : ℕ) : ℤ) := by
    have hγ' : 1 ≤ γ^2 := by have := sq_pos_of_ne_zero hγ; omega
    exact (le_mul_of_one_le_left (mul_nonneg (hnon a) (hnon b)) hγ').trans hdet
  have hsumSq (v : Row) : ((∑ j, (v j).natAbs^2 : ℕ) : ℤ) = pairDot v v := by
    simp only [Nat.cast_sum, Nat.cast_pow, Int.natAbs_pow_two]
    simp only [pairDot, pow_two]
  have hleNat : (∑ j, (a j).natAbs^2) * (∑ j, (b j).natAbs^2) ≤ 3 ^ 9 * 39 ^ 16 * 49 ^ 2 := by
    replace hle := show ((∑ j, (a j).natAbs^2 : ℕ) : ℤ) *
        ((∑ j, (b j).natAbs^2 : ℕ) : ℤ) ≤ ((3 ^ 9 * 39 ^ 16 * 49 ^ 2 : ℕ) : ℤ) by
      rw [hsumSq, hsumSq]
      exact hle
    exact_mod_cast hle
  let J' := Finset.univ.filter (fun j => j ∉ J)
  have hCS (S : Finset (Fin 11)) (v : Row) (hv : ∀ i ∉ S, v i = 0) :
      (∑ j, (v j).natAbs)^2 ≤ S.card * ∑ j, (v j).natAbs^2 := by
    have hs : ∑ j ∈ S, (v j).natAbs = ∑ j, (v j).natAbs := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      simp [hv j hj]
    have hsq : ∑ j ∈ S, (v j).natAbs^2 ≤ ∑ j, (v j).natAbs^2 :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => ((v j).natAbs : ℤ))
    have h' : (∑ j ∈ S, (v j).natAbs)^2 ≤ S.card * ∑ j ∈ S, (v j).natAbs^2 := by
      exact_mod_cast h
    rw [← hs]
    exact h'.trans (Nat.mul_le_mul_left _ hsq)
  have haCS := hCS J a (fun i hi => not_not.mp (mt (ha i).mpr hi))
  have hbCS := hCS J' b (fun i hi => not_not.mp (mt (hb i).mpr (by simpa [J'] using hi)))
  have hcards : J.card + J'.card = 11 := by
    simpa [J', Finset.filter_not] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 11))) (· ∈ J))
  have hcard : J.card * J'.card ≤ 30 := by
    have h : J.card < 12 := by omega
    interval_cases hj : J.card <;> omega
  rw [mul_pow]
  calc
    _ ≤ (J.card * ∑ j, (a j).natAbs^2) * (J'.card * ∑ j, (b j).natAbs^2) :=
      Nat.mul_le_mul haCS hbCS
    _ = (J.card * J'.card) * ((∑ j, (a j).natAbs^2) * (∑ j, (b j).natAbs^2)) := by ring
    _ ≤ _ := Nat.mul_le_mul hcard hleNat

end LargePrimeCommonShift

namespace LargePrimeCommonShift

theorem nonexpandingCofactors {p : ℕ} [Fact p.Prime] (R E : Fin 9 → Row)
    (J : Finset (Fin 11)) (u : Fin 11 → ZMod p)
    (hp : 2609286180043468971676 ≤ p)
    (hR : ∀ i, ShortRow (if i.val < 8 then 39 else 49) 3 (R i))
    (hRI : LinearIndependent (ZMod p) (fun i j => (R i j : ZMod p)))
    (hEI : LinearIndependent (ZMod p) (fun i j => (E i j : ZMod p)))
    (hu : ∀ j, u j ≠ 0) (hJ : J.Nonempty) (hJ' : ∃ j, j ∉ J)
    (hErel : ∀ i, ∑ j, (E i j : ZMod p) * u j = 0)
    (hEblock : ∀ i, (∀ j, j ∉ J → E i j = 0) ∨ (∀ j ∈ J, E i j = 0))
    (hEnoexpand : ∀ i, ¬ LinearIndependent (ZMod p)
      (fun j k => (((Fin.snoc R (E i) : Fin 10 → Row) j k : ℤ) : ZMod p))) :
    ∃ (a b : Row) (γ : ℤ) (skip : Fin 11 → Fin 11 → (Fin 9 ↪ Fin 11)),
      γ ≠ 0 ∧
      (∀ j, (j ∈ J ↔ a j ≠ 0) ∧ (j ∉ J ↔ b j ≠ 0)) ∧
      (List.ofFn (fun j => (a j).natAbs)).foldl Nat.gcd 0 = 1 ∧
      (List.ofFn (fun j => (b j).natAbs)).foldl Nat.gcd 0 = 1 ∧
      (∀ i, (∑ j, R i j * a j) = 0 ∧ (∑ j, R i j * b j) = 0) ∧
      (∀ i j, i < j →
        StrictMono (skip i j) ∧ (∀ k, skip i j k ≠ i ∧ skip i j k ≠ j) ∧
        (-1 : ℤ)^(i.val+j.val) * Matrix.det (fun r k : Fin 9 => R r (skip i j k)) =
          γ * (a i * b j - a j * b i)) ∧
      ((∑ j, (a j).natAbs) * (∑ j, (b j).natAbs))^2 ≤ 30 * (3 ^ 9 * 39 ^ 16 * 49 ^ 2) ∧
      ∃ U₁ U₂ : ZMod p, U₁ ≠ 0 ∧ U₂ ≠ 0 ∧
        ∀ j, u j = (a j : ZMod p) * U₁ + (b j : ZMod p) * U₂ := by
  obtain ⟨a, b, hab, hga, hgb, hker, hrep, k, hk, l, hl, hdet⟩ :=
    primitiveKernelPair R E J u hp hR hRI hEI hu hJ hJ' hErel hEblock hEnoexpand
  have hak : a k ≠ 0 := (hab k).1.mp hk
  have hbl : b l ≠ 0 := (hab l).2.mp hl
  have hdisj (j : Fin 11) (hj : a j ≠ 0) : b j = 0 := by
    by_contra h
    exact (hab j).2.mpr h ((hab j).1.mpr hj)
  have hal : a l = 0 := by
    by_contra h
    exact hl ((hab l).1.mpr h)
  let A : Matrix (Fin 9) (Fin 11) ℤ := Matrix.of R
  obtain ⟨γ, skip, hγ, hfac, hminor⟩ := primitiveSignedMinors A a b k l hak hbl hdisj
    (fun i => (hker i).1) (fun i => (hker i).2) hga hgb hdet
  have hGram := gramKernelFactor A a b k l hak hbl hdisj (fun i => (hker i).1)
    (fun i => (hker i).2) (-γ) (hfac a b)
  have hGram' : γ^2 * (pairDot a a * pairDot b b) = (A * Aᵀ).det := by
    simpa only [neg_sq] using hGram
  exact ⟨a, b, γ, skip, hγ, hab, hga, hgb, hker, hminor,
    boundPrimitiveProducts R a b J hR (fun j => (hab j).1) (fun j => (hab j).2)
      γ hγ hGram', hrep⟩

end LargePrimeCommonShift

namespace Conjectures.LonelyRunner
open Finset
private theorem support_forest {p : ℕ} [Fact p.Prime] (hp : 400 < p)
    (u : Fin 11 → ZMod p) (S : Finset (Fin 11)) (J : Finset (Fin 11))
    (hcover : ∀ v, ∃ s ∈ S, Relation.ReflTransGen (supportEdge u) s v)
    (hJ : ∀ v w, supportEdge u v w → (v ∈ J ↔ w ∈ J)) :
    ∃ h : Fin (11 - S.card) → Fin 11 → ℤ,
      LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
      ∀ i, (∀ j, (h i j).natAbs ≤ 378) ∧
        (Finset.univ.filter (fun j => h i j ≠ 0)).card = 2 ∧
        ((∑ j, (h i j : ZMod p) * u j) = 0) ∧
        ((∀ j, j ∉ J → h i j = 0) ∨ (∀ j ∈ J, h i j = 0)) := by
  classical
  let T : Finset (Fin 11) := Finset.univ \ S
  have hT : 11 - S.card = T.card := by
    rw [show T = Finset.univ \ S from rfl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hex (v : Fin 11) : ∃ n, boundedWalk (supportEdge u) S n v := by
    obtain ⟨s, hs, hv⟩ := hcover v
    exact walk_of_reachable hs hv
  let d (v : Fin 11) : ℕ := Nat.find (hex v)
  have hparent (v : T) : ∃ w, d w < d v ∧ supportEdge u v w := by
    have hv := Nat.find_spec (hex v.val)
    cases h : d v.val with
    | zero =>
      have hz : boundedWalk (supportEdge u) S 0 v.val := h ▸ hv
      exact False.elim ((Finset.mem_sdiff.mp v.property).2 hz)
    | succ n =>
      have hn : boundedWalk (supportEdge u) S (n+1) v.val := h ▸ hv
      obtain ⟨w, hw, he⟩ := hn
      refine ⟨w, ?_, supportEdge_symm u he⟩
      exact Nat.lt_succ_of_le (Nat.find_min' (hex w) hw)
  choose parent hlt he using hparent
  have hne (v : T) : v.val ≠ parent v := (he v).1
  choose a b ha hb hA hB hab using fun v : T => (he v).2
  let row (v : T) (j : Fin 11) : ℤ :=
    if j = v.val then a v else if j = parent v then b v else 0
  have hrow (v : T) : (∀ j, (row v j).natAbs ≤ 378) ∧
      (Finset.univ.filter (fun j => row v j ≠ 0)).card = 2 ∧
      (∑ j, (row v j : ZMod p) * u j) = 0 := by
    refine ⟨fun j => ?_, ?_, ?_⟩
    · by_cases hj : j = v.val
      · simp [row, hj, hA]
      · by_cases hk : j = parent v
        · simpa only [row, ite_eq_right hj, ite_eq_left hk] using hB v
        · simp [row, hj, hk]
    · have hh : Finset.univ.filter (fun j => row v j ≠ 0) =
          {v.val, parent v} := by
        ext j
        by_cases hj : j = v.val
        · simp [row, hj, ha]
        · by_cases hk : j = parent v
          · simp [row, hk, (hne v).symm, hb]
          · simp [row, hj, hk]
      rw [hh, Finset.card_insert_of_notMem (by simpa using hne v)]
      simp
    · have hr (j : Fin 11) : (row v j : ZMod p) * u j =
          (if j = v.val then (a v : ZMod p) * u v.val else 0) +
          (if j = parent v then (b v : ZMod p) * u (parent v) else 0) := by
        by_cases hj : j = v.val
        · subst j
          simp [row, hne]
        · by_cases hk : j = parent v
          · subst j
            simp [row, (hne v).symm]
          · simp [row, hj, hk]
      simp only [hr, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact hab v
  have hli : LinearIndependent (ZMod p) (fun v : T => fun j => (row v j : ZMod p)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc v
    by_contra hv
    let W := Finset.univ.filter (fun w : T => c w ≠ 0)
    have hw : W.Nonempty := ⟨v, by simp [W, hv]⟩
    obtain ⟨w, hwW, hmax⟩ := Finset.exists_max_image W (fun w => d w.val) hw
    have hwc : c w ≠ 0 := (Finset.mem_filter.mp hwW).2
    have hcoord := congrFun hc w.val
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single w] at hcoord
    · apply hwc
      apply (mul_eq_zero.mp hcoord).resolve_right
      simp only [row, ite_eq_left rfl]
      exact fun hz => ha w (small_cast ((hA w).trans_lt (by omega)) hz)
    · intro k _ hkw
      by_cases hk : c k = 0
      · simp [hk]
      · have hkw' : w.val ≠ k.val := fun h => hkw (Subtype.ext h.symm)
        have hwp : w.val ≠ parent k := by
          intro hh
          have hm := hmax k (by simp [W, hk])
          have hlt' := hlt k
          rw [← hh] at hlt'
          omega
        simp [row, hkw', hwp]
    · simp
  let e : Fin (11 - S.card) ≃ T :=
    (finCongr (hT.trans (Fintype.card_coe T).symm)).trans (Fintype.equivFin T).symm
  refine ⟨fun i => row (e i), hli.comp e e.injective, ?_⟩
  intro i
  let v := e i
  refine ⟨(hrow v).1, (hrow v).2.1, (hrow v).2.2, ?_⟩
  by_cases hv : v.val ∈ J
  · left
    intro j hj
    have hpJ := (hJ _ _ (he v)).mp hv
    have hj₁ : j ≠ v.val := fun h => hj (h ▸ hv)
    have hj₂ : j ≠ parent v := fun h => hj (h ▸ hpJ)
    change row v j = 0
    simp [row, hj₁, hj₂]
  · right
    intro j hj
    have hpJ : parent v ∉ J := mt (hJ _ _ (he v)).mpr hv
    have hj₁ : j ≠ v.val := fun h => hv (h ▸ hj)
    have hj₂ : j ≠ parent v := fun h => hpJ (h ▸ hj)
    change row v j = 0
    simp [row, hj₁, hj₂]

end Conjectures.LonelyRunner

namespace Conjectures.LonelyRunner

open Finset Module Submodule LargePrimeCommonShift

theorem commonShiftTrichotomy {p : ℕ} (hp : p.Prime)
    (hpT : 2609286180043468971676 ≤ p)
    (u : Fin 11 → ZMod p) (hu : ∀ i, u i ≠ 0) :
    let : NeZero p := ⟨hp.ne_zero⟩
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    (∀ (z : Fin 11 → ℝ),
      let good : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter (fun l : ZMod p =>
        ∀ i, (1 : ℝ) / 20 < ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)))
      1 / 4000 - 11 / (p : ℝ) ≤ (good.card : ℝ) / (p : ℝ)) ∨
    (∃ (U : ZMod p) (d : Fin 11 → ℤ), U ≠ 0 ∧
      (∀ i, d i ≠ 0 ∧ u i = (d i : ZMod p) * U) ∧
      (∑ i, (d i).natAbs) ^ 2 ≤ 22 * 378 ^ 2 * (3 ^ 9 * 39 ^ 16 * 49 ^ 2)) ∨
    (∃ (J : Finset (Fin 11)) (U₁ U₂ : ZMod p) (d : Fin 11 → ℤ),
      J.Nonempty ∧ (∃ i, i ∉ J) ∧ U₁ ≠ 0 ∧ U₂ ≠ 0 ∧
      (∀ i, d i ≠ 0 ∧ u i = (d i : ZMod p) * (if i ∈ J then U₁ else U₂)) ∧
      ((∑ i ∈ J, (d i).natAbs) *
        (∑ i ∈ Finset.univ.filter (fun i => i ∉ J), (d i).natAbs)) ^ 2 ≤
        30 * (3 ^ 9 * 39 ^ 16 * 49 ^ 2)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hp400 : 400 < p := by omega
  by_cases h39 : RankThree.short u 39 8
  swap
  · left
    intro z
    have h := ((ThreeSupportRelationRanks p hp hp400 u z hu).2.1 h39).2
    exact (sub_le_sub_right (by norm_num : (1 : ℝ) / 4000 ≤ 1 / 100) _).trans h
  by_cases h49 : RankThree.short u 49 9
  swap
  · left
    intro z
    have h := ((ThreeSupportRelationRanks p hp hp400 u z hu).2.2 h49).2
    exact (sub_le_sub_right (by norm_num : (1 : ℝ) / 4000 ≤ 1 / 200) _).trans h
  let reach := Relation.ReflTransGen (supportEdge u)
  by_cases htwo : ∃ s t : Fin 11, ∀ j, reach s j ∨ reach t j
  swap
  · exact Or.inl fun z => ((TwoSupportRelationComponents p hp hp400 u z hu).2 htwo).2
  obtain ⟨R, hRI, hRm⟩ := RankThree.mixed u h39 h49
  have hR (i) : ShortRow (if i.val < 8 then 39 else 49) 3 (R i) :=
    ⟨(hRm i).1, (hRm i).2.1⟩
  have hRu (i) : ∑ j, (R i j : ZMod p) * u j = 0 := (hRm i).2.2
  let r : Fin 9 → Fin 11 → ZMod p := fun i j => (R i j : ZMod p)
  let row (x : Row) : Fin 11 → ZMod p := fun j => (x j : ZMod p)
  let addsRank (x : Row) := LinearIndependent (ZMod p) (Fin.snoc r (row x))
  have hcastSnoc (x : Row) : (Fin.snoc r (row x) : Fin 10 → Fin 11 → ZMod p) =
      fun i j => (((Fin.snoc R x : Fin 10 → Row) i j : ℤ) : ZMod p) := by
    funext i j
    refine Fin.lastCases ?_ (fun t => ?_) i
    · simp only [Fin.snoc_last, row]
    · simp only [Fin.snoc_castSucc, r]
  by_cases he : ∃ e : Row, ShortRow 378 2 e ∧
      (∑ j, (e j : ZMod p) * u j) = 0 ∧ addsRank e
  · right
    left
    obtain ⟨e, hshort, heu, hExt⟩ := he
    simp only [addsRank, hcastSnoc] at hExt
    obtain ⟨_, _, _, hbd, U, hU, hd⟩ := expandCofactors R e u hR hshort hu hRu heu hExt
    refine ⟨U, _, hU, ?_, hbd⟩
    intro j
    refine ⟨?_, hd j⟩
    intro hz
    exact hu j (by simpa only [hz, Int.cast_zero, zero_mul] using hd j)
  obtain ⟨s, t, hst⟩ := htwo
  have hone (hc : ∀ j : Fin 11, reach s j) : False := by
    have hcover (j : Fin 11) :
        ∃ v ∈ ({s} : Finset (Fin 11)), reach v j := ⟨s, mem_singleton_self _, hc j⟩
    obtain ⟨E, hEI, hE⟩ := support_forest hp400 u {s} ∅ hcover (by simp)
    have hspan : span (ZMod p) (Set.range fun i => row (E i)) ≤ span (ZMod p) (Set.range r) := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_contra hi
      exact he ⟨E i, ⟨(hE i).1, (hE i).2.1.le⟩, (hE i).2.2.1, hRI.finSnoc hi⟩
    have hrank := Submodule.finrank_mono hspan
    have hr : LinearIndependent (ZMod p) r := hRI
    rw [finrank_span_eq_card hEI, finrank_span_eq_card hr] at hrank
    simp at hrank
  have hst' : ¬ reach s t := by
    intro h
    exact hone (fun j => (hst j).elim id (Relation.ReflTransGen.trans h))
  have hne : s ≠ t := fun h => hst' (h ▸ Relation.ReflTransGen.refl)
  let J := univ.filter (fun j => reach s j)
  have hJ (j : Fin 11) : j ∈ J ↔ reach s j := by simp [J]
  have hcover (j : Fin 11) : ∃ v ∈ ({s,t} : Finset (Fin 11)), reach v j := by
    rcases hst j with h | h
    · exact ⟨s, by simp, h⟩
    · exact ⟨t, by simp, h⟩
  have hclosed (v w) (h : supportEdge u v w) : v ∈ J ↔ w ∈ J := by
    rw [hJ, hJ]
    exact ⟨fun hr => hr.tail h, fun hr => hr.tail (supportEdge_symm u h)⟩
  have hcard : ({s,t} : Finset (Fin 11)).card = 2 := by simp [hne]
  have hforest := support_forest hp400 u {s,t} J hcover hclosed
  rw [hcard] at hforest
  obtain ⟨E, hEI, hE⟩ := hforest
  have hEshort (i : Fin 9) : ShortRow 378 2 (E i) := ⟨(hE i).1, (hE i).2.1.le⟩
  have hno (i : Fin 9) : ¬ LinearIndependent (ZMod p)
      (fun j k => (((Fin.snoc R (E i) : Fin 10 → Row) j k : ℤ) : ZMod p)) := by
    rw [← hcastSnoc]
    exact fun h => he ⟨E i, hEshort i, (hE i).2.2.1, h⟩
  have hJne : J.Nonempty := ⟨s, (hJ s).mpr Relation.ReflTransGen.refl⟩
  have hJ' : ∃ j, j ∉ J := ⟨t, mt (hJ t).mp hst'⟩
  obtain ⟨a, b, γ, skip, hγ, hab, hga, hgb, hker, hmin, hbd, U₁, U₂, hU₁, hU₂, hrep⟩ :=
    nonexpandingCofactors R E J u hpT hR hRI hEI hu hJne hJ'
      (fun i => (hE i).2.2.1) (fun i => (hE i).2.2.2) hno
  right
  right
  let d (i : Fin 11) : ℤ := if i ∈ J then a i else b i
  have hza (j) (hj : j ∉ J) : a j = 0 := not_not.mp (mt (hab j).1.mpr hj)
  have hzb (j) (hj : j ∈ J) : b j = 0 := not_not.mp (mt (hab j).2.mpr (not_not.mpr hj))
  refine ⟨J, U₁, U₂, d, hJne, hJ', hU₁, hU₂, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ J
    · exact ⟨by simpa [d, hj] using (hab j).1.mp hj, by simpa [d, hj, hzb j hj] using hrep j⟩
    · exact ⟨by simpa [d, hj] using (hab j).2.mp hj, by simpa [d, hj, hza j hj] using hrep j⟩
  · have haSum : (∑ j ∈ J, (d j).natAbs) = ∑ j, (a j).natAbs := by
      calc
        _ = ∑ j ∈ J, (a j).natAbs := sum_congr rfl fun j hj => by simp [d, hj]
        _ = _ := sum_subset (subset_univ _) fun j _ hj => by simp [hza j hj]
    have hbSum : (∑ j ∈ univ.filter (fun j => j ∉ J), (d j).natAbs) = ∑ j, (b j).natAbs := by
      calc
        _ = ∑ j ∈ univ.filter (fun j => j ∉ J), (b j).natAbs :=
          sum_congr rfl fun j hj => by simp [d, (mem_filter.mp hj).2]
        _ = _ := sum_subset (subset_univ _) fun j _ hj => by
          have hmem : j ∈ J := by simpa using hj
          simp [hzb j hmem]
    rwa [haSum, hbSum]

end Conjectures.LonelyRunner



namespace LargePrimeCommonShift

theorem singleUnitThreshold (K : ℕ)
    (hK : K^2 ≤ 22 * 378^2 * (3 ^ 9 * 39 ^ 16 * 49 ^ 2)) :
    40 * K ≤ 2609286180043468971676 := by
  have h := Nat.mul_le_mul_left (40^2) hK
  rw [← mul_pow] at h
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (h.trans (by decide))

theorem pairedUnitThreshold (K₁ K₂ : ℕ) (h₁ : 0 < K₁) (h₂ : 0 < K₂)
    (hK : (K₁ * K₂)^2 ≤ 30 * (3 ^ 9 * 39 ^ 16 * 49 ^ 2)) :
    60 * max K₁ K₂ < 2609286180043468971676 ∧
    40 * (120 * K₁ * K₂) ≤ 2609286180043468971676 := by
  have h := Nat.mul_le_mul_left ((40 * 120)^2) hK
  rw [← mul_pow] at h
  have hlarge : (40 * 120) * (K₁ * K₂) ≤ 2609286180043468971676 :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (h.trans (by decide))
  have hmax : max K₁ K₂ ≤ K₁ * K₂ :=
    max_le (Nat.le_mul_of_pos_right _ h₂) (Nat.le_mul_of_pos_left _ h₁)
  have hprod : 0 < K₁ * K₂ := Nat.mul_pos h₁ h₂
  have hm := (Nat.mul_le_mul_left 60 hmax).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by decide : 60 < 40 * 120) hprod)
  exact ⟨hm.trans_le hlarge, by simpa only [Nat.mul_assoc] using hlarge⟩

end LargePrimeCommonShift


namespace LargePrimeCommonShift

noncomputable def runnerDistance (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

theorem shiftedIntegerPhase {p v : ℕ} [NeZero p] (d : ℤ)
    (U l : ZMod p) (τ : ℝ) (hv : (v : ZMod p) = (d : ZMod p) * U) :
    runnerDistance ((v : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ))) =
      runnerDistance ((v : ℝ) * τ / (p : ℝ) + (d : ℝ) * ((l * U).val : ℝ) / (p : ℝ)) := by
  have hz : (((v : ℤ) * (l.val : ℤ) - d * ((l * U).val : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hv]
    ring
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hqr : (v : ℝ) * (l.val : ℝ) - (d : ℝ) * ((l * U).val : ℝ) = (p : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have he : (v : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)) =
      ((v : ℝ) * τ / (p : ℝ) + (d : ℝ) * ((l * U).val : ℝ) / (p : ℝ)) + (q : ℝ) := by
    apply (mul_right_inj' hp).mp
    field_simp
    linarith only [hqr]
  rw [he, runnerDistance, runnerDistance, Int.fract_add_intCast]

end LargePrimeCommonShift


open MeasureTheory Set Finset
open scoped ENNReal BigOperators

namespace LargePrimeCommonShift

theorem gridMeasureTransfer {p : ℕ} [NeZero p] (S : ZMod p → Set ℝ) (C A : Set ℝ)
    (hS : ∀ l, MeasurableSet (S l)) (hbox : ∀ l, S l ⊆ Set.Ioo 0 1)
    (hC : MeasurableSet C) (c : ℝ≥0∞)
    (hc : ∀ τ ∈ C, c ≤ ((@Finset.filter _ (fun l => τ ∈ S l) (Classical.decPred _) Finset.univ).card : ℝ≥0∞))
    (hA : ∀ l t, (p : ℝ) * t - (l.val : ℝ) ∈ S l → t ∈ A) :
    (ENNReal.ofReal (p : ℝ))⁻¹ * (c * volume C) ≤ volume A := by
  classical
  let L (l : ZMod p) : Set ℝ := (fun t : ℝ => (p : ℝ) * t - (l.val : ℝ)) ⁻¹' (S l)
  have hL (l) : MeasurableSet (L l) :=
    (hS l).preimage ((continuous_const.mul continuous_id).sub continuous_const).measurable
  have hpos : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hdisj : Pairwise (fun i j => Disjoint (L i) (L j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro t hti htj
    have hi := hbox i hti
    have hj := hbox j htj
    have hcast (a b : ZMod p) (h : a.val < b.val) : (a.val : ℝ) + 1 ≤ b.val := by
      exact_mod_cast h
    rcases lt_or_gt_of_ne (fun h => hij ((ZMod.val_injective p) h)) with h | h
    · linarith only [hi.2, hj.1, hcast i j h]
    · linarith only [hj.2, hi.1, hcast j i h]
  have hvol (l : ZMod p) : volume (L l) = (ENNReal.ofReal (p : ℝ))⁻¹ * volume (S l) := by
    change volume ((fun t : ℝ => (p : ℝ) * t) ⁻¹' ((fun t : ℝ => t + -(l.val : ℝ)) ⁻¹' S l)) = _
    rw [Real.volume_preimage_mul_left hpos.ne', measure_preimage_add_right]
    congr 1
    rw [abs_of_pos (inv_pos.mpr hpos), ENNReal.ofReal_inv_of_pos hpos]
  have hsum : c * volume C ≤ ∑ l, volume (S l) := by
    rw [← lintegral_indicator_const hC c]
    have hm (l : ZMod p) : Measurable (Set.indicator (S l) (fun _ : ℝ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator (hS l)
    have hsumEq : (∑ l, volume (S l)) =
        ∫⁻ τ, ∑ l, (S l).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) τ := by
      rw [lintegral_finsetSum _ (fun l _ => hm l)]
      apply Finset.sum_congr rfl
      intro l _
      rw [lintegral_indicator_const (hS l), one_mul]
    rw [hsumEq]
    apply lintegral_mono
    intro τ
    have hcnt : (∑ l : ZMod p, (S l).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) τ) =
        ((@Finset.filter _ (fun l => τ ∈ S l) (Classical.decPred _) Finset.univ).card : ℝ≥0∞) := by
      simp only [Set.indicator, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    change C.indicator (fun _ => c) τ ≤ ∑ l, (S l).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) τ
    rw [hcnt]
    by_cases hτ : τ ∈ C
    · simpa [Set.indicator_of_mem hτ] using hc τ hτ
    · simp [Set.indicator_of_notMem hτ]
  calc
    _ ≤ (ENNReal.ofReal (p : ℝ))⁻¹ * ∑ l, volume (S l) := by gcongr
    _ = volume (⋃ l, L l) := by
      rw [measure_iUnion hdisj hL, tsum_fintype, Finset.mul_sum]
      simp_rw [hvol]
    _ ≤ volume A := measure_mono (iUnion_subset fun l _ ht => hA l _ ht)

end LargePrimeCommonShift

namespace LargePrimeCommonShift

open scoped BigOperators

theorem ofTimeMeasure
    (hMeasure : ∀ (p : ℕ), p.Prime → 2609286180043468971676 ≤ p →
      ∀ (v : Fin 19 → ℕ), Function.Injective v → (∀ i, 0 < v i) →
      (Finset.univ.filter (fun i => p ∣ v i)).card = 8 →
      (17 : ℝ) / (950 * (2609286180043468971676 : ℝ)) ≤ MeasureTheory.volume.real
        {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i,
          (1 : ℝ) / 20 < min (Int.fract ((v i : ℝ) * t)) (1 - Int.fract ((v i : ℝ) * t))}) :
  (by
  classical
  exact
    let T : ℕ := 2609286180043468971676
    let Dsq : ℕ := 3 ^ 9 * 39 ^ 16 * 49 ^ 2
    ∀ (p : ℕ) (hprime : p.Prime), T ≤ p →
    letI : NeZero p := ⟨hprime.ne_zero⟩
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let Row := Fin 11 → ℤ
    let short : ℕ → ℕ → Row → Prop := fun H k r =>
      (∀ j, (r j).natAbs ≤ H) ∧ (Finset.univ.filter (fun j => r j ≠ 0)).card ≤ k
    let mix : (Fin 9 → Row) → Prop := fun R =>
      ∀ i, short (if i.val < 8 then 39 else 49) 3 (R i)
    let independent : {n : ℕ} → (Fin n → Row) → Prop := fun R =>
      LinearIndependent (ZMod p) (fun i j => (R i j : ZMod p))
    let zero : Row → (Fin 11 → ZMod p) → Prop := fun r u =>
      (∑ j, (r j : ZMod p) * u j) = 0
    (∀ (u : Fin 11 → ZMod p), (∀ i, u i ≠ 0) →
      (∀ (z : Fin 11 → ℝ),
        let good : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter (fun l : ZMod p =>
          ∀ i, (1 : ℝ) / 20 < ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)))
        1 / 4000 - 11 / (p : ℝ) ≤ (good.card : ℝ) / (p : ℝ)) ∨
      (∃ (U : ZMod p) (d : Fin 11 → ℤ), U ≠ 0 ∧
        (∀ i, d i ≠ 0 ∧ u i = (d i : ZMod p) * U) ∧
        (∑ i, (d i).natAbs) ^ 2 ≤ 22 * 378 ^ 2 * Dsq) ∨
      (∃ (J : Finset (Fin 11)) (U₁ U₂ : ZMod p) (d : Fin 11 → ℤ),
        J.Nonempty ∧ (∃ i, i ∉ J) ∧ U₁ ≠ 0 ∧ U₂ ≠ 0 ∧
        (∀ i, d i ≠ 0 ∧ u i = (d i : ZMod p) * (if i ∈ J then U₁ else U₂)) ∧
        ((∑ i ∈ J, (d i).natAbs) *
          (∑ i ∈ Finset.univ.filter (fun i => i ∉ J), (d i).natAbs)) ^ 2 ≤ 30 * Dsq)) ∧
    (∀ (v : Fin 19 → ℕ), Function.Injective v → (∀ i, 0 < v i) →
      (Finset.univ.filter (fun i => p ∣ v i)).card = 8 →
      (17 : ℝ) / (950 * (T : ℝ)) ≤ MeasureTheory.volume.real
        {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i, (1 : ℝ) / 20 < ρ ((v i : ℝ) * t)}) ∧
    (∀ (R : Fin 9 → Row) (e : Row) (u : Fin 11 → ZMod p),
      mix R → short 378 2 e → (∀ j, u j ≠ 0) →
      (∀ i, zero (R i) u) → zero e u →
      let A : Fin 10 → Row := Fin.snoc R e
      independent A →
      let d : Row := fun j => (-1 : ℤ)^j.val *
        Matrix.det (fun i k : Fin 10 => A i (j.succAbove k))
      (∀ i, (∑ j, A i j * d j) = 0) ∧
      (∑ j, (d j)^2) = Matrix.det (fun i k : Fin 10 => ∑ j, A i j * A k j) ∧
      (∑ j, ((d j).natAbs)^2) ≤ 2 * 378^2 * Dsq ∧
      (∑ j, (d j).natAbs)^2 ≤ 22 * 378^2 * Dsq ∧
      ∃ U : ZMod p, U ≠ 0 ∧ ∀ j, u j = (d j : ZMod p) * U) ∧
    (∀ (R E : Fin 9 → Row) (J : Finset (Fin 11)) (u : Fin 11 → ZMod p),
      mix R → independent R → independent E → (∀ j, u j ≠ 0) →
      J.Nonempty → (∃ j, j ∉ J) →
      (∀ i, zero (R i) u ∧ zero (E i) u ∧ short 378 2 (E i) ∧
        ((∀ j, j ∉ J → E i j = 0) ∨ (∀ j ∈ J, E i j = 0)) ∧
        ¬ independent (Fin.snoc R (E i))) →
      ∃ (a b : Row) (γ : ℤ)
        (skip : Fin 11 → Fin 11 → (Fin 9 ↪ Fin 11)),
        γ ≠ 0 ∧
        (∀ j, (j ∈ J ↔ a j ≠ 0) ∧ (j ∉ J ↔ b j ≠ 0)) ∧
        (List.ofFn (fun j => (a j).natAbs)).foldl Nat.gcd 0 = 1 ∧
        (List.ofFn (fun j => (b j).natAbs)).foldl Nat.gcd 0 = 1 ∧
        (∀ i, (∑ j, R i j * a j) = 0 ∧ (∑ j, R i j * b j) = 0) ∧
        (∀ i j, i < j →
          StrictMono (skip i j) ∧ (∀ k, skip i j k ≠ i ∧ skip i j k ≠ j) ∧
          (-1 : ℤ)^(i.val+j.val) *
            Matrix.det (fun r k : Fin 9 => R r (skip i j k)) =
            γ * (a i * b j - a j * b i)) ∧
        ((∑ j, (a j).natAbs) * (∑ j, (b j).natAbs))^2 ≤ 30 * Dsq ∧
        ∃ U₁ U₂ : ZMod p, U₁ ≠ 0 ∧ U₂ ≠ 0 ∧
          ∀ j, u j = (a j : ZMod p) * U₁ + (b j : ZMod p) * U₂) ∧
    (∀ (K₁ K₂ : ℕ) (U₁ U₂ : ZMod p) (s₁ s₂ : ℝ),
      0 < K₁ → 0 < K₂ → U₁ ≠ 0 → U₂ ≠ 0 → 60 * max K₁ K₂ < p →
      let noShort : Prop := ∀ a b : ℤ, a.natAbs < 60*K₁ → b.natAbs < 60*K₂ →
        (a : ZMod p)*U₁ + (b : ZMod p)*U₂ = 0 → a = 0 ∧ b = 0
      let hits : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter (fun l : ZMod p =>
        Int.fract (((l*U₁).val : ℝ) / (p : ℝ) - s₁) ≤ 1/(20*(K₁ : ℝ)) ∧
        Int.fract (((l*U₂).val : ℝ) / (p : ℝ) - s₂) ≤ 1/(20*(K₂ : ℝ)))
      (noShort → 1/(1200*(K₁ : ℝ)*(K₂ : ℝ)) ≤ (hits.card : ℝ)/(p : ℝ)) ∧
      (¬ noShort → ∃ (U : ZMod p) (a b : ℤ),
        U ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ U₁ = (a : ZMod p)*U ∧ U₂ = (b : ZMod p)*U ∧
        a.natAbs*K₁ + b.natAbs*K₂ < 120*K₁*K₂))) := by
  classical
  intro T Dsq p hp hpT
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  dsimp only
  refine ⟨Conjectures.LonelyRunner.commonShiftTrichotomy hp hpT, hMeasure p hp hpT, ?_, ?_, ?_⟩
  · intro R e u hm he hu hR heU hi
    exact expandCofactors R e u hm he hu hR heU hi
  · intro R E J u hm hR hE hu hJ hJ' h
    exact nonexpandingCofactors R E J u hpT hm hR hE hu hJ hJ'
      (fun i => (h i).2.1) (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.2.2)
  · intro K₁ K₂ U₁ U₂ s₁ s₂ h₁ h₂ hU₁ hU₂ hlarge
    exact ⟨windowCount h₁ h₂ U₁ U₂ s₁ s₂, mergeUnits hU₁ hU₂ hlarge⟩

end LargePrimeCommonShift
