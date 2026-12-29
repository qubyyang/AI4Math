import Mathlib

open Matrix

private theorem gradedDet {k X N : Type} [Field k] [CharP k 2]
    [Fintype N] [DecidableEq N] (L : ℤ → Set (X → k))
    (hz : ∀ a, (0 : X → k) ∈ L a) (ho : (1 : X → k) ∈ L 0)
    (ha : ∀ a f g, f ∈ L a → g ∈ L a → f + g ∈ L a)
    (hm : ∀ a b f g, f ∈ L a → g ∈ L b → f * g ∈ L (a+b))
    (M : X → Matrix N N k) (p q : N → ℤ) (a : ℤ)
    (deg : ∑ i, (p i - q i) = a)
    (he : ∀ i j, (fun x => (M x i j)^2) ∈ L (p i - q j)) :
    (fun x => (M x).det ^ 2) ∈ L a := by
  classical
  have sums (f : Equiv.Perm N → X → k) (hf : ∀ i, f i ∈ L a)
      (s : Finset (Equiv.Perm N)) : (fun x => ∑ i ∈ s, f i x) ∈ L a := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hz a
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ha a (f i) (fun x => ∑ j ∈ s, f j x) (hf i) ih
  have prods (σ : Equiv.Perm N) (s : Finset N) :
      (fun x => ∏ i ∈ s, (M x (σ i) i)^2) ∈ L (∑ i ∈ s, (p (σ i) - q i)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact ho
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hm _ _ _ _ (he (σ i) i) ih
  have expand (x : X) : (M x).det ^ 2 =
      ∑ σ : Equiv.Perm N, ∏ i, (M x (σ i) i)^2 := by
    change frobenius k 2 (M x).det = _
    rw [Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [frobenius_def, Finset.prod_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
    · rw [e, one_smul]
    · rw [e, Units.neg_smul, one_smul, neg_sq]
  simp only [expand]
  refine sums (fun σ x => ∏ i, (M x (σ i) i)^2) (fun σ => ?_) Finset.univ
  have h := prods σ Finset.univ
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ p, ← Finset.sum_sub_distrib, deg] at h
  exact h

private def borderM {k I J : Type} (H : Matrix I I k) (row col : J → I)
    (i : I) (v : I → k) : Matrix (J ⊕ Unit) (J ⊕ Unit) k :=
  Matrix.fromBlocks (H.submatrix row col)
    (Matrix.of fun j _ => v (row j)) (Matrix.of fun _ j => H i (col j))
    (Matrix.of fun _ _ => v i)

private theorem borderFacts {k I J : Type} [Field k] [Fintype I] [Fintype J]
    [DecidableEq J] (H : Matrix I I k) (row col : J → I)
    (hr : H.rank = Fintype.card J) (hd : (H.submatrix row col).det ≠ 0) :
    (∀ i v y, (borderM H row col i (v + H.mulVec y)).det =
      (borderM H row col i v).det) ∧
    (∀ v, (∀ i, (borderM H row col i v).det = 0) → ∃ y, v = H.mulVec y) := by
  classical
  let A := H.submatrix row col
  let P := H.submatrix id col
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd)
  have hp : P.rank = Fintype.card J :=
    le_antisymm P.rank_le_card_width
      ((Matrix.rank_of_isUnit A hu).symm.le.trans (P.rank_submatrix_le row id))
  have ranges : LinearMap.range P.mulVecLin = LinearMap.range H.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq _ (show P.rank = H.rank from hp.trans hr.symm)
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨col j, rfl⟩
  letI : Invertible A := hu.nonempty_invertible.some
  have formula (i : I) (v : I → k) :
      (borderM H row col i v).det =
        A.det * (v i - P.mulVec (A⁻¹.mulVec (v ∘ row)) i) := by
    unfold borderM
    change (Matrix.fromBlocks A (Matrix.of fun j (_ : Unit) => v (row j))
      (Matrix.of fun (_ : Unit) j => H i (col j)) (Matrix.of fun _ _ => v i)).det = _
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.det_unique (n := Unit),
      Matrix.mul_assoc]
    rfl
  constructor
  · intro i v y
    have hy : H.mulVec y ∈ LinearMap.range P.mulVecLin := by
      rw [ranges]
      exact ⟨y, rfl⟩
    obtain ⟨w, hw⟩ := hy
    change P.mulVec w = H.mulVec y at hw
    rw [← hw, formula, formula]
    have e : (v + P.mulVec w) ∘ row = v ∘ row + A.mulVec w := rfl
    rw [e, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec,
      Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
  · intro v hv
    have h : P.mulVec (A⁻¹.mulVec (v ∘ row)) = v := by
      funext i
      have e := hv i
      rw [formula] at e
      exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hd)).symm
    have hv' : v ∈ LinearMap.range H.mulVecLin := by
      rw [← ranges]
      exact ⟨_, h⟩
    obtain ⟨y, hy⟩ := hv'
    exact ⟨y, hy.symm⟩

theorem Conjectures.LanglandsBridges.PureGraphRadicalSlopeExclusion : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (X C : Type) (n r d : ℕ) (sites pureSites : Finset X),
      0 < n → pureSites ⊆ sites → 60 * n < pureSites.card →
      let I := Fin r
      let J := Fin d
      let V := I → k
      ∀ (U : C → Set X) (L : C → ℤ → Set (X → k)),
        (∀ c a, (0 : X → k) ∈ L c a) →
        (∀ c, (1 : X → k) ∈ L c 0) →
        (∀ c a f g, (f ∈ L c a → g ∈ L c a → f+g ∈ L c a)) →
        (∀ c a b f g, (f ∈ L c a → g ∈ L c b → f*g ∈ L c (a+b))) →
        (∀ c a f g, (f ∈ L c a → Set.EqOn f g (U c) → g ∈ L c a)) →
        (∀ (a : ℤ) (f : X → k), (0 ≤ a → a * (n : ℤ) < (pureSites.card : ℤ) →
          (∀ c, f ∈ L c a) → (∀ x ∈ pureSites, f x = 0) → ∀ x, f x = 0)) →
        ∀ (h : I → ℤ) (H : X → Matrix I I k) (b : X → V)
          (B : C → X → V) (row col : J → I),
          (∀ i, 1 ≤ h i ∧ h i ≤ 29) →
          (∀ i, h (row i) + h (col i) = 30) →
          (∀ x, (H x).rank = d ∧ ((H x).submatrix row col).det ≠ 0) →
          (∀ c i j, (fun x => (H x i j)^2) ∈ L c (2*(30-h i-h j))) →
          (∀ c i, (fun x => (B c x i)^2) ∈ L c (2*(30-h i))) →
          (∀ c, ∀ x ∈ U c, ∃ y : V, B c x = b x + (H x).mulVec y) →
          ∀ (T W : X → Type)
            [∀ x, AddCommGroup (T x)] [∀ x, Module k (T x)]
            [∀ x, AddCommGroup (W x)] [∀ x, Module k (W x)]
            (D : ∀ x, T x →ₗ[k] W x) (df : ∀ x, T x →ₗ[k] k)
            (lift : ∀ x, V →ₗ[k] T x) (z : X → V),
            (∀ x ∈ pureSites, ∀ y,
              D x (lift x y) = 0 ∧
              df x (lift x y) = ∑ i, ((H x).mulVec (z x) i + b x i)*y i) →
            (∀ x ∈ pureSites, ∀ t, (D x t = 0 → df x t = 0)) →
            ∀ x ∈ sites,
              (∃ a : V, b x = (H x).mulVec a) ∧
              ∀ y : V, (Matrix.vecMul y (H x) = 0 →
                let slope := ∑ i, b x i * y i
                slope = 0 ∧
                ∀ c : k, (∃! u : k, u^2 + slope*u + c = 0) ∧
                  ∀ M : Type, Function.Bijective
                    (fun m : M => fun _ : {u : k // u^2 + slope*u + c = 0} => m))) := by
  classical
  intro k _ _ _ X C n r d sites pureSites hn hsub hc I J V U L hz ho ha hm he vanish
  intro h H b B row col bounds pair rank hH hB localB T W _ _ _ _ D df lift z legs kill
  have facts (x : X) := borderFacts (H x) row col
    (by simpa [J] using (rank x).1) (rank x).2
  have pure (x : X) (hx : x ∈ pureSites) : b x + (H x).mulVec (z x) = 0 := by
    rw [add_comm]
    funext i
    let y : V := fun j => if j = i then 1 else 0
    obtain ⟨e, f⟩ := legs x hx y
    rw [kill x hx _ e] at f
    change (H x).mulVec (z x) i + b x i = (0 : k)
    simpa [y] using f.symm
  have allzero (i : I) (x : X) : (borderM (H x) row col i (b x)).det = 0 := by
    let a := 2 * (30 - h i)
    have hi := bounds i
    have small : a * (n : ℤ) < (pureSites.card : ℤ) := by
      have hc' : (60 : ℤ) * n < pureSites.card := by exact_mod_cast hc
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show a ≤ 60 by unfold a; omega)
        (Int.natCast_nonneg n)) hc'
    apply sq_eq_zero_iff.mp
    refine vanish a (fun t => (borderM (H t) row col i (b t)).det ^ 2)
      (by unfold a; omega) small ?_ ?_ x
    · intro c
      refine he c a (fun t => (borderM (H t) row col i (B c t)).det ^ 2) _ ?_ ?_
      · let p : J ⊕ Unit → ℤ := Sum.elim (fun j => 2*(30-h (row j))) (fun _ => a)
        let q : J ⊕ Unit → ℤ := Sum.elim (fun j => 2*h (col j)) (fun _ => 0)
        refine gradedDet (L c) (hz c) (ho c) (ha c) (hm c)
          (fun t => borderM (H t) row col i (B c t)) p q a ?_ ?_
        · have e (j : J) : p (.inl j) - q (.inl j) = 0 := by
            change 2*(30-h (row j)) - 2*h (col j) = 0
            have := pair j
            omega
          rw [Fintype.sum_sum_type]
          simp [e, show ∀ u : Unit, p (.inr u) - q (.inr u) = a from fun _ => sub_zero a]
        · rintro (j | u) (l | w)
          · change _ ∈ L c (2*(30-h (row j)) - 2*h (col l))
            rw [← mul_sub]
            exact hH c (row j) (col l)
          · change _ ∈ L c (2*(30-h (row j)) - 0)
            rw [sub_zero]
            exact hB c (row j)
          · change _ ∈ L c (2*(30-h i) - 2*h (col l))
            rw [← mul_sub]
            exact hH c i (col l)
          · change _ ∈ L c (a - 0)
            rw [sub_zero]
            exact hB c i
      · intro t ht
        obtain ⟨y, hy⟩ := localB c t ht
        dsimp only
        rw [hy, (facts t).1]
    · intro t ht
      have e := (facts t).1 i (b t) (z t)
      rw [pure t ht] at e
      rw [← e]
      have zeroCol : (borderM (H t) row col i (0 : V)).det = 0 := by
        apply Matrix.det_eq_zero_of_column_eq_zero (Sum.inr ())
        intro j
        cases j <;> rfl
      rw [zeroCol, zero_pow (by decide : 2 ≠ 0)]
  intro x _
  obtain ⟨v, hv⟩ := (facts x).2 (b x) (fun i => allzero i x)
  refine ⟨⟨v, hv⟩, ?_⟩
  intro y hy
  have hs : ∑ i, b x i * y i = 0 := by
    change dotProduct (b x) y = 0
    rw [hv, dotProduct_comm, Matrix.dotProduct_mulVec, hy, zero_dotProduct]
  dsimp only
  rw [hs]
  refine ⟨rfl, fun c => ?_⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-c) (n := 2) (by decide)
  have root : u^2 + 0*u + c = 0 := by simp [hu]
  have uniq (w : k) (hw : w^2 + 0*w + c = 0) : w = u := by
    apply frobenius_inj k 2
    rw [frobenius_def, frobenius_def, hu]
    exact eq_neg_of_add_eq_zero_left (by simpa using hw)
  refine ⟨⟨u, root, uniq⟩, fun M => ⟨?_, ?_⟩⟩
  · intro m m' e
    exact congrFun e ⟨u, root⟩
  · intro f
    refine ⟨f ⟨u, root⟩, ?_⟩
    funext w
    exact congrArg f (Subtype.ext (uniq w.val w.property).symm)
