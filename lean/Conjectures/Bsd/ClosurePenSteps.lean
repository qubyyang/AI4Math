import Conjectures.Bsd.ClosureExportRadcomC14C15a

open Conjectures.Bsd.SeedC03
open scoped Quaternion

namespace PenWalk

variable {S T : Finset ℕ} {A B : HMat ℕ}

private theorem onRows (h : A.mat.Rows S) : A.On S :=
  ⟨h, by simpa only [HMat.mat_adj] using h.adj⟩

private theorem widen (h : A.Width T) (hs : T ⊆ S) : A.Width S :=
  ⟨h.allowed, onRows (h.on.1.mono hs)⟩

private theorem widthSub (ha : A.Width S) (hb : B.Width S) : (A - B).Width S := by
  have f : A.mat.Allowed := ha.allowed
  have g : B.mat.Allowed := hb.allowed
  refine ⟨⟨?_, ?_⟩, onRows ?_⟩
  · intro i j h
    by_contra hn
    apply h
    rw [HMat.mat_sub, QMat.sub_apply, f.eq_zero hn, g.eq_zero hn, sub_self]
  · intro i j
    rw [HMat.mat_sub, QMat.sub_apply]
    exact sub_mem (f.mem i j) (g.mem i j)
  · intro i j h
    by_contra hn
    apply h
    rw [HMat.mat_sub, QMat.sub_apply, ha.on.1.eq_zero hn, hb.on.1.eq_zero hn, sub_self]

private theorem widthScale (ha : A.Width S) (r : ℚ) : ((r : ℝ) • A).Width S := by
  have f : A.mat.Allowed := ha.allowed
  refine ⟨⟨?_, ?_⟩, onRows (ha.on.1.smul _)⟩
  · intro i j h
    apply f.color (i := i) (j := j)
    intro he
    apply h
    rw [HMat.mat_smul, QMat.smul_apply, he, smul_zero]
  · intro i j
    rw [HMat.mat_smul, QMat.smul_apply, ← Quaternion.coe_mul_eq_smul,
      Quaternion.coe_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (f.mem i j)

private theorem widthAdd (ha : A.Width S) (hb : B.Width S) : (A + B).Width S := by
  simpa using widthSub ha (widthScale hb (-1))

private theorem trUnit (z : QMat Unit Unit) : z.tr = (z () ()).re := by
  simp [QMat.tr_fintype]

private theorem prodUnit {ι κ : Type} (u : QCol ι) (v : QRow κ) (i : ι) (j : κ) :
    (u * v) i j = u i () * v () j := by
  simp [QMat.mul_apply_fintype]

private theorem expandQuad (ha : A.On S) (x : QCol ℕ) :
    A.quad x = ∑ j ∈ S, ∑ i ∈ S, (star (x i ()) * A i j * x j ()).re := by
  rw [HMat.quad, trUnit, QMat.mul_apply_of_cols (ha.2.mul x.adj), QMat.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [QMat.mul_apply_of_rows _ ha.1, Finset.sum_mul, QMat.re_sum]
  simp only [QMat.adj_apply]

private theorem diagQuad (S : Finset ℕ) (x : QCol ℕ) :
    (HMat.diagId S).quad x = ∑ i ∈ S, ‖x i ()‖ ^ 2 := by
  have h : (HMat.diagId S).On S := by
    apply onRows
    intro i j hn
    by_contra hi
    exact hn (by simp [QMat.diagId_apply, hi])
  rw [expandQuad h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_eq_single_of_mem j hj]
  · rw [HMat.mat_diagId, QMat.diagId_apply, ite_eq_left ⟨hj, rfl⟩, mul_one,
      Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, sq]
  · intro i _ hij
    simp [QMat.diagId_apply, hij]

private theorem reBound (z : ℍ) : z.re ≤ ‖z‖ := by
  have e := Quaternion.normSq_eq_norm_mul_self z
  rw [Quaternion.normSq_def'] at e
  nlinarith [norm_nonneg z, sq_nonneg z.imI, sq_nonneg z.imJ, sq_nonneg z.imK]

private theorem boundDiag (ha : A.On S) :
    ∃ q : ℚ, 0 < q ∧ A ≤ q • HMat.diagId S := by
  let C := ∑ j ∈ S, ∑ i ∈ S, ‖A i j‖
  have hc : 0 ≤ C := by unfold C; positivity
  obtain ⟨q, hq⟩ := exists_rat_gt C
  refine ⟨q, by exact_mod_cast hc.trans_lt hq, ?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ, HMat.le_iff]
  intro x
  rw [expandQuad ha, HMat.smul_quad, diagQuad]
  let D := ∑ i ∈ S, ‖x i ()‖ ^ 2
  have hd : 0 ≤ D := by unfold D; positivity
  have hi : ∀ i ∈ S, ‖x i ()‖ ^ 2 ≤ D :=
    fun i h => Finset.single_le_sum (f := fun k => ‖x k ()‖ ^ 2)
      (fun _ _ => sq_nonneg _) h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq.le hd)
  unfold C
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hii => ?_
  apply (reBound _).trans
  rw [norm_mul, norm_mul, Quaternion.norm_star, mul_comm ‖x i ()‖, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith [hi i hii, hi j hj, sq_nonneg (‖x i ()‖ - ‖x j ()‖)]

private theorem unitRows (i : ℕ) : (QMat.unitCol i).Rows {i} := by
  intro k l h
  by_contra hk
  simp [QMat.unitCol, QMat.single_apply, show k ≠ i from fun he => hk (by simp [he])] at h

private theorem getCol (u : QRow ℕ) (i : ℕ) :
    (u * QMat.unitCol i) () () = u () i := by
  rw [QMat.mul_apply_of_rows _ (unitRows i)]
  simp [QMat.unitCol, QMat.single_apply]

private theorem getRow (A : HMat ℕ) (i j : ℕ) :
    ((QMat.unitCol i).adj * A.mat) () j = A i j := by
  rw [QMat.mul_apply_of_cols (unitRows i).adj]
  simp [QMat.adj_apply, QMat.unitCol, QMat.single_apply]

private theorem pivotEntry (A : HMat ℕ) (i : ℕ) :
    (QMat.unitCol i).adj * A.mat * QMat.unitCol i =
      A.diagonal i • (1 : QMat Unit Unit) := by
  apply QMat.ext
  rintro ⟨⟩ ⟨⟩
  rw [getCol, getRow, QMat.smul_apply, QMat.one_apply, ite_eq_left rfl,
    ← Quaternion.coe_mul_eq_smul, mul_one, HMat.coe_diagonal]

private theorem sqForm (u : QRow ℕ) (x : QCol ℕ) :
    u.sq.quad x = ((u * x).adj * (u * x)).tr := by
  simp only [HMat.quad, HMat.mat_sq, QMat.adj_mul, QMat.mul_assoc]

private theorem sqValue (u : QRow ℕ) (x : QCol ℕ) :
    u.sq.quad x = Quaternion.normSq ((u * x) () ()) := by
  rw [sqForm, trUnit, prodUnit, QMat.adj_apply, Quaternion.star_mul_self,
    Quaternion.re_coe]

-- Evaluate the form at x - t eᵢ (eᵢ* A x).
private theorem pivotIneq (ha : 0 ≤ A) (i : ℕ) (u : QRow ℕ)
    (hu : u = (QMat.unitCol i).adj * A.mat) (x : QCol ℕ) (t : ℝ) :
    0 ≤ A.quad x - t * u.sq.quad x -
      t * (u.sq.quad x - t * (A.diagonal i * u.sq.quad x)) := by
  let e := QMat.unitCol i
  let v := u * x
  let y : QCol ℕ := e * v
  have hy : y.adj * A.mat = v.adj * u := by
    dsimp only [y]
    rw [QMat.adj_mul, QMat.mul_assoc, hu]
  have hyx : y.adj * A.mat * x = v.adj * v := by
    rw [hy, QMat.mul_assoc]
  have hxy : x.adj * A.mat * y = v.adj * v := by
    have hh := congrArg QMat.adj hyx
    simpa only [QMat.adj_mul, QMat.adj_adj, HMat.mat_adj, QMat.mul_assoc] using hh
  have hyy : y.adj * A.mat * y = A.diagonal i • (v.adj * v) := by
    have he : u * e = A.diagonal i • (1 : QMat Unit Unit) := by
      rw [hu]
      exact pivotEntry A i
    rw [hy, QMat.mul_assoc, show u * y = A.diagonal i • v by
      change u * (e * v) = _
      rw [← QMat.mul_assoc, he, QMat.smul_mul, QMat.one_mul], QMat.mul_smul]
  have h := HMat.quad_nonneg ha (x - t • y)
  rw [HMat.quad, QMat.adj_sub, QMat.adj_smul, QMat.sub_mul, QMat.smul_mul,
    QMat.mul_sub, QMat.mul_smul, QMat.sub_mul, QMat.sub_mul,
    QMat.smul_mul, QMat.smul_mul, hyx, hxy, hyy] at h
  rw [sqForm, HMat.quad]
  simpa only [QMat.tr_sub, QMat.tr_smul, v] using h

private theorem findPivot (ha : 0 ≤ A) (hne : A ≠ 0) :
    ∃ i, 0 < A.diagonal i := by
  by_contra! hn
  apply hne
  apply HMat.ext_apply
  intro i j
  let u := (QMat.unitCol i).adj * A.mat
  have h := pivotIneq ha i u rfl (QMat.unitCol j) 1
  have hj : A.quad (QMat.unitCol j) = A.diagonal j := by
    rw [HMat.quad, trUnit, getCol, getRow]
    rfl
  rw [hj, sqValue, getCol, show u () j = A i j from getRow A i j] at h
  change A i j = 0
  apply Quaternion.normSq_le_zero.mp
  have hp : 0 ≤ Quaternion.normSq (A i j) := Quaternion.normSq_nonneg
  linarith [hn j, mul_nonpos_of_nonpos_of_nonneg (hn i) hp]

private theorem diagRat (ha : A.Allowed) (i : ℕ) :
    ∃ r : ℚ, (r : ℝ) = A.diagonal i := by
  have h := HMat.Graded.mem ha i i
  cases he : color i with
  | E =>
    rw [he, Color.coeff_E] at h
    obtain ⟨r, hr⟩ := Conjectures.Bsd.SeedC04.mem_qRat.mp h
    have hcoe : ((r : ℝ) : ℍ) = A i i := by
      rw [Quaternion.coe_ratCast]
      exact hr
    exact ⟨r, congrArg (fun z : ℍ => z.re) hcoe⟩
  | M =>
    rw [he, Color.coeff_M] at h
    have hh : A i i ∈ Conjectures.Bsd.SeedC04.qRatH := h.1
    exact hh.1

private theorem sqWidth {u : QRow ℕ} {c : Color} (hu : u.Ray c)
    (hs : u.Cols S) : u.sq.Width S := by
  have val (i j : ℕ) : u.sq i j = star (u () i) * u () j := by
    rw [HMat.mat_sq, prodUnit, QMat.adj_apply]
  refine ⟨⟨?_, ?_⟩, onRows (hs.adj.mul u)⟩
  · intro i j h
    rw [val] at h
    have hi : c = color i := hu.color (star_ne_zero.mp (left_ne_zero_of_mul h))
    exact hi.symm.trans (hu.color (right_ne_zero_of_mul h))
  · intro i j
    rw [val]
    by_cases hi : u () i = 0
    · rw [hi, star_zero, zero_mul]
      exact zero_mem _
    · have hc : c = color i := hu.color hi
      rw [← hc]
      exact mul_mem (star_mem (hu.mem () i)) (hu.mem () j)

private theorem peel (ha : A.Width S) (hp : 0 ≤ A) (hne : A ≠ 0) :
    ∃ i ∈ S, ∃ D : HMat ℕ, D.Width S ∧ D.Step ∧ 0 ≤ D ∧
      (A - D).Width (S.erase i) ∧ 0 ≤ A - D := by
  obtain ⟨i, hi⟩ := findPivot hp hne
  have his : i ∈ S := by
    apply ha.on.1 (i := i) (j := i)
    intro hz
    simp [HMat.diagonal, hz] at hi
  obtain ⟨r, hr⟩ := diagRat ha.allowed i
  have hrp : 0 < r := by exact_mod_cast (show 0 < (r : ℝ) by rw [hr]; exact hi)
  let u := (QMat.unitCol i).adj * A.mat
  have f : A.mat.Allowed := ha.allowed
  have hu : u.Ray (color i) := by
    constructor
    · rintro ⟨⟩ j h
      rw [show u () j = A i j from getRow A i j] at h
      exact f.color h
    · rintro ⟨⟩ j
      rw [show u () j = A i j from getRow A i j]
      exact f.mem i j
  let D := ((r⁻¹ : ℚ) : ℝ) • u.sq
  have hd : D.Width S := widthScale (sqWidth hu (ha.on.2.mul _)) _
  have hd' : D = (A.diagonal i)⁻¹ • u.sq := by
    unfold D
    rw [Rat.cast_inv, hr]
  refine ⟨i, his, D, hd, ⟨color i, u, r⁻¹, hu, inv_pos.mpr hrp, rfl⟩, ?_, ?_, ?_⟩
  · apply HMat.nonneg_iff.mpr
    intro x
    rw [hd', HMat.smul_quad, sqValue]
    exact mul_nonneg (inv_pos.mpr hi).le Quaternion.normSq_nonneg
  · have hw := widthSub ha hd
    refine ⟨hw.allowed, onRows ?_⟩
    intro k j hn
    refine Finset.mem_erase.mpr ⟨?_, hw.on.1 hn⟩
    rintro rfl
    apply hn
    rw [HMat.mat_sub, QMat.sub_apply, hd', HMat.mat_smul, QMat.smul_apply,
      HMat.mat_sq, prodUnit, QMat.adj_apply]
    dsimp only [u]
    rw [getRow, getRow, HMat.star_apply, ← A.coe_diagonal,
      Quaternion.coe_mul_eq_smul, inv_smul_smul₀ hi.ne', sub_self]
  · apply HMat.nonneg_iff.mpr
    intro x
    have h := pivotIneq hp i u rfl x (A.diagonal i)⁻¹
    rw [inv_mul_cancel_left₀ hi.ne', sub_self, mul_zero, sub_zero] at h
    rw [hd', HMat.sub_quad, HMat.smul_quad]
    exact h

private theorem shrink {D : HMat ℕ} (hd : D.Width S) (hs : D.Step) (hp : 0 ≤ D)
    {q : ℚ} (hq : 0 < q) :
    ∃ (n : ℕ) (E : HMat ℕ), n • E = D ∧ E.Width S ∧ E.Step ∧ 0 ≤ E ∧
      E ≤ q • HMat.diagId S := by
  obtain ⟨r, hr, hb⟩ := boundDiag hd.on
  obtain ⟨n, hn⟩ := exists_nat_gt (r / q)
  have hnq : 0 < (n : ℚ) := (div_pos hr hq).trans hn
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hnq
  let E := (n : ℝ)⁻¹ • D
  refine ⟨n, E, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ hnr.ne' D
  · simpa only [Rat.cast_inv, Rat.cast_natCast] using widthScale hd (n : ℚ)⁻¹
  · obtain ⟨c, u, t, hu, ht, he⟩ := hs
    refine ⟨c, u, (n : ℚ)⁻¹ * t, hu, mul_pos (inv_pos.mpr hnq) ht, ?_⟩
    unfold E
    rw [he, smul_smul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast]
  · exact smul_nonneg (inv_pos.mpr hnr).le hp
  · have hl : (n : ℝ)⁻¹ * (r : ℝ) ≤ (q : ℝ) := by
      apply (inv_mul_le_iff₀ hnr).mpr
      exact_mod_cast ((div_lt_iff₀ hq).mp hn).le
    rw [← Rat.cast_smul_eq_qsmul ℝ] at hb ⊢
    apply HMat.le_iff.mpr
    intro x
    have h := HMat.quad_le hb x
    rw [HMat.smul_quad] at h
    unfold E
    rw [HMat.smul_quad, HMat.smul_quad]
    refine (mul_le_mul_of_nonneg_left h (inv_pos.mpr hnr).le).trans ?_
    rw [← mul_assoc, diagQuad]
    exact mul_le_mul_of_nonneg_right hl (by positivity)

end PenWalk

open PenWalk

theorem Conjectures.Bsd.ClosurePenSteps : (Conjectures.Bsd.RadcomC14C15A.PenSteps) := by
  constructor
  · intro S a b ha hb hab q hq P base step
    have advance (u D : HMat ℕ) (hu : u.Width S) (hd : D.Width S)
        (hs : D.Step) (hp : 0 ≤ D) (hau : a ≤ u) (hub : u + D ≤ b) (pu : P u) :
        P (u + D) := by
      obtain ⟨n, E, he, hw, hstep, hpos, hsmall⟩ := shrink hd hs hp hq
      have go (k : ℕ) (hk : u + k • E ≤ b) :
          P (u + k • E) ∧ (u + k • E).Width S ∧ a ≤ u + k • E := by
        induction k with
        | zero => simpa using And.intro pu (And.intro hu hau)
        | succ k ih =>
          rw [succ_nsmul, ← add_assoc] at hk ⊢
          have hle : u + k • E ≤ u + k • E + E := le_add_of_nonneg_right hpos
          obtain ⟨pk, wk, ak⟩ := ih (hle.trans hk)
          exact ⟨step _ _ wk hw.on hstep hsmall ak hk pk, widthAdd wk hw, ak.trans hle⟩
      rw [← he] at hub ⊢
      exact (go n hub).1
    have walk (T : Finset ℕ) (ht : T ⊆ S) (d : HMat ℕ) (hd : d.Width T)
        (hp : 0 ≤ d) (hle : a + d ≤ b) : P (a + d) := by
      induction T using Finset.strongInductionOn generalizing d with
      | _ T ih =>
        by_cases hz : d = 0
        · simpa [hz] using base
        obtain ⟨i, hi, D, hw, hs, hn, hr, hpr⟩ := peel hd hp hz
        have ht' := (Finset.erase_subset i T).trans ht
        have he : a + (d - D) + D = a + d := by rw [add_assoc, sub_add_cancel]
        have htop : a + (d - D) + D ≤ b := he.symm ▸ hle
        have hmid : a + (d - D) ≤ b := (le_add_of_nonneg_right hn).trans htop
        have pm := ih (T.erase i) (Finset.erase_ssubset hi) ht' (d - D) hr hpr hmid
        rw [← he]
        exact advance _ _ (widthAdd ha (widen hr ht')) (widen hw ht) hs hn
          (le_add_of_nonneg_right hpr) htop pm
    have he : a + (b - a) = b := by abel
    have p := walk S (Finset.Subset.refl S) (b - a) (widthSub hb ha)
      (sub_nonneg.mpr hab) he.le
    rwa [he] at p
  · intro S a ha
    exact boundDiag ha
