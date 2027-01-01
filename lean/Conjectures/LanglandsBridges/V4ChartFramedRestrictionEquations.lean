import Mathlib

theorem Conjectures.LanglandsBridges.V4ChartFramedRestrictionEquations : (by
  classical
  exact
    ∀ (k Γ I S T : Type) [Field k] [CharZero k] [Group Γ]
      [Fintype I] [Fintype S] [Fintype T] (n : ℕ)
      (π : FreeGroup I →* Γ) (rels : S → FreeGroup I) (words : T → FreeGroup I),
    Function.Surjective π →
    π.ker = Subgroup.normalClosure (Set.range rels) →
    Subgroup.closure (Set.range (π ∘ words)) = ⊤ →
    let N := Fin n
    let J := I × N × N
    let D := (S ⊕ T) × N × N
    let R := MvPowerSeries J k
    let w : S ⊕ T → FreeGroup I := Sum.elim rels words
    ∀ ρ : Γ →* (Matrix N N k)ˣ,
    ∃ U : I → (Matrix N N R)ˣ,
      (∀ (i : I) (a b : N), (U i).val a b =
        (MvPowerSeries.C ((ρ (π (FreeGroup.of i))).val a b) : R) +
          (MvPowerSeries.X (i, a, b) : R)) ∧
      let err := fun z : D =>
        ((FreeGroup.lift U) (w z.1)).val z.2.1 z.2.2 -
          (MvPowerSeries.C ((ρ (π (w z.1))).val z.2.1 z.2.2) : R)
      Ideal.span (Set.range err) = Ideal.span (Set.range (MvPowerSeries.X : J → R)) ∧
      ∃ (e : J ↪ D) (B : Matrix D D R), IsUnit B ∧
        ∀ z : D, B.mulVec err z =
          ∑ i : J, if e i = z then (MvPowerSeries.X i : R) else 0) := by
  classical
  intro k Γ I S T _ _ _ _ _ _ n π rels words hπ hker hwords
  dsimp only
  intro ρ
  let N := Fin n
  let J := I × N × N
  let D := (S ⊕ T) × N × N
  let R := MvPowerSeries J k
  let w : S ⊕ T → FreeGroup I := Sum.elim rels words
  let X : J → R := MvPowerSeries.X
  let C : k →+* R := MvPowerSeries.C
  let cc : R →+* k := MvPowerSeries.constantCoeff
  have liftUnit {d : Type} [Fintype d] [DecidableEq d] (M : Matrix d d R)
      (h : IsUnit (cc.mapMatrix M)) : IsUnit M := by
    apply (Matrix.isUnit_iff_isUnit_det _).2
    apply MvPowerSeries.isUnit_iff_constantCoeff.2
    change IsUnit (cc M.det)
    rw [RingHom.map_det]
    exact (Matrix.isUnit_iff_isUnit_det _).1 h
  let P (i : I) : Matrix N N R :=
    fun a b => C ((ρ (π (FreeGroup.of i))).val a b) + X (i, a, b)
  have hp (i : I) : cc.mapMatrix (P i) = (ρ (π (FreeGroup.of i))).val := by
    ext a b
    change cc (C _ + X (i, a, b)) = _
    rw [map_add]
    change MvPowerSeries.constantCoeff (MvPowerSeries.C _) +
      MvPowerSeries.constantCoeff (MvPowerSeries.X (i, a, b)) = _
    rw [MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X, add_zero]
  let U (i : I) : (Matrix N N R)ˣ :=
    (liftUnit (P i) (by rw [hp]; exact Units.isUnit _)).unit
  have hu (i : I) (a b : N) : (U i).val a b = P i a b := rfl
  refine ⟨U, fun i a b => hu i a b, ?_⟩
  let L := FreeGroup.lift U
  let err (z : D) : R :=
    (L (w z.1)).val z.2.1 z.2.2 - C ((ρ (π (w z.1))).val z.2.1 z.2.2)
  let K := Ideal.span (Set.range err)
  let H := Ideal.span (Set.range X)
  change K = H ∧ ∃ (e : J ↪ D) (B : Matrix D D R), IsUnit B ∧
    ∀ z : D, B.mulVec err z = ∑ i : J, if e i = z then X i else 0
  have err_eq {Q : Type} [CommRing Q] (f : R →+* Q) (s : S ⊕ T) (a b : N) :
      f (err (s, a, b)) =
        (Units.map f.mapMatrix.toMonoidHom (L (w s))).val a b -
        (Units.map (f.comp C).mapMatrix.toMonoidHom (ρ (π (w s)))).val a b := by
    exact map_sub f _ _
  have agree {Q : Type} [CommRing Q] (f : R →+* Q) (hf : ∀ j, f (X j) = 0) :
      ∀ z, f (err z) = 0 := by
    let F : FreeGroup I →* (Matrix N N Q)ˣ :=
      (Units.map f.mapMatrix.toMonoidHom).comp L
    let G : Γ →* (Matrix N N Q)ˣ :=
      (Units.map (f.comp C).mapMatrix.toMonoidHom).comp ρ
    have hfg : F = G.comp π := by
      apply FreeGroup.ext_hom
      intro i
      apply Units.ext
      ext a b
      change f ((L (FreeGroup.of i)).val a b) = f (C _)
      rw [show L (FreeGroup.of i) = U i from FreeGroup.lift_apply_of, hu]
      simp [P, hf]
    rintro ⟨s, a, b⟩
    rw [err_eq]
    change (F (w s)).val a b - (G (π (w s))).val a b = 0
    rw [hfg]
    exact sub_self _
  have hKH : K ≤ H := by
    apply Ideal.span_le.2
    rintro _ ⟨z, rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.1
    exact agree (Ideal.Quotient.mk H)
      (fun j => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩)) z
  have hk (z : D) : err z ∈ K := Ideal.subset_span ⟨z, rfl⟩
  have hx : ∀ j, X j ∈ K := by
    let f := Ideal.Quotient.mk K
    let F : FreeGroup I →* (Matrix N N (R ⧸ K))ˣ :=
      (Units.map f.mapMatrix.toMonoidHom).comp L
    let G : Γ →* (Matrix N N (R ⧸ K))ˣ :=
      (Units.map (f.comp C).mapMatrix.toMonoidHom).comp ρ
    have he (s : S ⊕ T) : F (w s) = G (π (w s)) := by
      apply Units.ext
      ext a b
      apply sub_eq_zero.mp
      change f ((L (w s)).val a b) - f (C _) = 0
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hk (s, a, b))
    have hle : π.ker ≤ F.ker := by
      rw [hker]
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨s, rfl⟩
      have hs : π (rels s) = 1 :=
        MonoidHom.mem_ker.1 (hker.symm ▸ Subgroup.subset_normalClosure ⟨s, rfl⟩)
      exact MonoidHom.mem_ker.2 ((he (Sum.inl s)).trans (by change G (π (rels s)) = 1; simp [hs]))
    let g : Γ →* (Matrix N N (R ⧸ K))ˣ := π.liftOfSurjective hπ ⟨F, hle⟩
    have hg (x : FreeGroup I) : g (π x) = F x :=
      π.liftOfRightInverse_comp_apply _ _ _ x
    have hgg : g = G := by
      apply MonoidHom.eq_of_eqOn_dense hwords
      rintro _ ⟨t, rfl⟩
      exact (hg (words t)).trans (he (Sum.inr t))
    rintro ⟨i, a, b⟩
    apply Ideal.Quotient.eq_zero_iff_mem.1
    have hh := congrArg (fun u : (Matrix N N (R ⧸ K))ˣ => u.val a b)
      ((hg (FreeGroup.of i)).symm.trans (congrArg (fun v => v (π (FreeGroup.of i))) hgg))
    change f ((L (FreeGroup.of i)).val a b) = f (C _) at hh
    rw [show L (FreeGroup.of i) = U i from FreeGroup.lift_apply_of, hu] at hh
    simp only [P, map_add] at hh
    exact add_left_cancel (hh.trans (add_zero _).symm)
  refine ⟨le_antisymm hKH (Ideal.span_le.2 (Set.range_subset_iff.mpr hx)), ?_⟩
  have hcc : ∀ z, cc (err z) = 0 :=
    agree cc (fun j => MvPowerSeries.constantCoeff_X j)
  choose A hA using fun z => Ideal.mem_span_range_iff_exists_fun.1 (hKH (hk z))
  choose Q hQ using fun j => Ideal.mem_span_range_iff_exists_fun.1 (hx j)
  let c (j : J) := MvPowerSeries.coeff (R := k) (Finsupp.single j 1)
  have hc (j : J) (u v : R) (hv : cc v = 0) : c j (u * v) = cc u * c j v := by
    change MvPowerSeries.coeff (Finsupp.single j 1) (u * v) = _
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    have hanti : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by
      ext ⟨a, b⟩
      simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hanti]
    simp [c, cc, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, show
      MvPowerSeries.constantCoeff v = 0 from hv]
  let A₀ : Matrix D J k := fun z j => cc (A z j)
  let Q₀ : Matrix J D k := fun j z => cc (Q j z)
  have hcoeff (z : D) (j : J) : c j (err z) = A₀ z j := by
    rw [← hA z, map_sum]
    simp_rw [fun i => hc j (A z i) (X i) (MvPowerSeries.constantCoeff_X i)]
    simp [X, MvPowerSeries.coeff_index_single_X, c, A₀]
  have hleft : Q₀ * A₀ = 1 := by
    ext i j
    have h := congrArg (c j) (hQ i)
    simp only [map_sum, fun z => hc j (Q i z) (err z) (hcc z), hcoeff] at h
    change (∑ z : D, cc (Q i z) * A₀ z j) = (1 : Matrix J J k) i j
    simpa [Matrix.one_apply, c, X, MvPowerSeries.coeff_index_single_X, eq_comm]
      using h
  have hli : LinearIndependent k (fun j : J => fun z : D => A₀ z j) := by
    apply Fintype.linearIndependent_iff.2
    intro v hv
    have hz : A₀.mulVec v = 0 := by
      funext z
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm] using
        congrFun hv z
    have ht : Q₀.mulVec (A₀.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
    rw [hz, Matrix.mulVec_zero] at ht
    exact fun i => congrFun ht.symm i
  let V (j : J) : D → k := fun z => A₀ z j
  let hs := hli.linearIndepOn_id
  let E := hs.extend (Set.subset_univ (Set.range V))
  let b : Module.Basis E k (D → k) := Module.Basis.extend hs
  letI : Finite E := Module.Finite.finite_basis b
  letI : Fintype E := Fintype.ofFinite E
  let d := Pi.basisFun k D
  let τ : E ≃ D := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis b, ← Module.finrank_eq_card_basis d])
  let inc (j : J) : E := ⟨V j, hs.subset_extend _ ⟨j, rfl⟩⟩
  let e : J ↪ D := ⟨fun j => τ (inc j), fun i j hij =>
    hli.injective (congrArg Subtype.val (τ.injective hij))⟩
  let b' := b.reindex τ
  let M₀ : Matrix D D k := d.toMatrix b'
  have hm₀ (z : D) (j : J) : M₀ z (e j) = A₀ z j := by
    change (Pi.basisFun k D).toMatrix (b.reindex τ) z (τ (inc j)) = _
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply]
    exact congrFun (Module.Basis.extend_apply_self hs (inc j)) z
  let M : Matrix D D R := fun z y =>
    if h : ∃ j, e j = y then A z h.choose else C (M₀ z y)
  have hm (z : D) (j : J) : M z (e j) = A z j := by
    have h : ∃ i, e i = e j := ⟨j, rfl⟩
    change (if h : ∃ i, e i = e j then A z h.choose else C (M₀ z (e j))) = _
    rw [dif_pos h, e.injective h.choose_spec]
  have hmap : cc.mapMatrix M = M₀ := by
    ext z y
    change cc (M z y) = _
    by_cases h : ∃ j, e j = y
    · obtain ⟨j, rfl⟩ := h
      rw [hm, hm₀]
    · change cc (if h : ∃ j, e j = y then A z h.choose else C (M₀ z y)) = _
      rw [dif_neg h]
      exact MvPowerSeries.constantCoeff_C _
  letI : Invertible M₀ := Module.Basis.invertibleToMatrix d b'
  let u := (liftUnit M (by rw [hmap]; exact isUnit_of_invertible M₀)).unit
  let v (z : D) : R := ∑ i : J, if e i = z then X i else 0
  have hMv : M.mulVec v = err := by
    funext z
    simp only [Matrix.mulVec, dotProduct, v, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl ?_) (hA z)
    intro j _
    simp_rw [mul_ite, mul_zero]
    calc
      (∑ y : D, if e j = y then M z y * X j else 0) = M z (e j) * X j := by
        rw [Finset.sum_eq_single (e j)]
        · simp
        · intro y _ hy
          simp [Ne.symm hy]
        · simp
      _ = A z j * X j := by rw [hm]
  refine ⟨e, (u⁻¹).val, Units.isUnit _, fun z => ?_⟩
  change ((u⁻¹).val.mulVec err) z = v z
  rw [← hMv, Matrix.mulVec_mulVec]
  have hh : (u⁻¹).val * M = 1 := u.inv_val
  rw [hh, Matrix.one_mulVec]
