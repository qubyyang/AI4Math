import Mathlib

theorem Conjectures.LanglandsBridges.RelativeCriticalFunctionObstruction : (by
  classical
  exact
    ∀ (k R A B I J L U : Type) [Field k] [CharP k 2]
      [CommRing R] [CommRing A] [CommRing B] [Algebra k R] [Algebra k A] [Algebra k B]
      [Fintype I] [Fintype J] [Fintype L] [Fintype U] [DecidableEq J]
      (a : R →ₐ[k] A) (b : R →ₐ[k] B)
      (D : I ⊕ J → Derivation k A A) (E : L ⊕ U → Derivation k B B),
      (∀ i x, D i (a x) = 0) → (∀ i x, E i (b x) = 0) →
      (∀ d : Derivation k A A, (∀ x, d (a x) = 0) →
        ∃ c : I ⊕ J → A, ∀ y, d y = ∑ i, c i * D i y) →
      (∀ d : Derivation k B B, (∀ x, d (b x) = 0) →
        ∃ c : L ⊕ U → B, ∀ y, d y = ∑ i, c i * E i y) →
      ∀ (f : A) (g h : B) (z : J → A) (M : Matrix J J k),
        IsUnit (M + M.transpose) →
        (∀ j : J, D (Sum.inr j) f = 0) →
        (∀ (i : I) (j : J), D (Sum.inl i) (z j) = 0) →
        (∀ i j : J, D (Sum.inr i) (z j) = if i = j then 1 else 0) →
        (∀ i : U, E (Sum.inr i) g = 0) → (∀ i : L, E (Sum.inl i) h = 0) →
        let Q := ∑ i, ∑ j, algebraMap k A (M i j) * z i * z j
        let N := Ideal.span (Set.range (fun i : I => D (Sum.inl i) f) ∪ Set.range z)
        let O := Ideal.span (Set.range (fun i : L => E (Sum.inl i) g) ∪
          Set.range (fun i : U => E (Sum.inr i) h))
        let critA := fun x : A => Ideal.span (Set.range (fun i => D i x))
        let critB := fun x : B => Ideal.span (Set.range (fun i => E i x))
        critA (f + Q) = N ∧ critB (g + h) = O ∧
        (¬ Nonempty ((A ⧸ N) ≃ₐ[k] (B ⧸ O)) →
          ¬ ∃ φ : A ≃ₐ[k] B, (∀ t, φ (a t) = b t) ∧ φ (f + Q) = g + h)) := by
  classical
  intro k R A B I J L U _ _ _ _ _ _ _ _ _ _ _ _ _ a b D E
    hD hE genD genE f g h z M hM hf hz hd hg hh Q N O critA critB
  let P : Matrix J J A := (algebraMap k A).mapMatrix (M + M.transpose)
  have leftD (i : I) : D (.inl i) (f + Q) = D (.inl i) f := by
    simp [Q, map_sum, Derivation.leibniz, hz]
  have rightD (r : J) : D (.inr r) (f + Q) = P.mulVec z r := by
    rw [map_add, hf, zero_add]
    have term (i j : J) :
        D (.inr r) (algebraMap k A (M i j) * z i * z j) =
          (if r = j then algebraMap k A (M i j) * z i else 0) +
          (if r = i then algebraMap k A (M i j) * z j else 0) := by
      simp only [Derivation.leibniz, Derivation.map_algebraMap, hd, smul_eq_mul,
        mul_zero, add_zero, mul_ite, mul_one]
      simp [mul_comm]
    unfold Q
    simp only [map_sum, term, Finset.sum_add_distrib]
    conv_lhs =>
      rhs
      rw [Finset.sum_comm]
    simp [P, Matrix.mulVec, dotProduct, Matrix.map_apply, add_mul,
      Finset.sum_add_distrib, add_comm]
  have memD (i : I ⊕ J) : D i (f + Q) ∈ critA (f + Q) :=
    Ideal.subset_span (Set.mem_range_self i)
  have eqA : critA (f + Q) = N := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change D i (f + Q) ∈ N
      cases i with
      | inl i =>
        rw [leftD]
        exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
      | inr r =>
        rw [rightD]
        change (∑ j, P r j * z j) ∈ N
        apply Submodule.sum_mem
        intro j _
        exact N.mul_mem_left _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
    · apply Ideal.span_le.mpr
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · change D (.inl i) f ∈ critA (f + Q)
        rw [← leftD i]
        exact memD _
      · change z j ∈ critA (f + Q)
        have unitP : IsUnit P := hM.map (algebraMap k A).mapMatrix
        obtain ⟨W, hW⟩ := unitP
        let V : Matrix J J A := ↑(W⁻¹)
        have hV : V * P = 1 := by
          rw [← hW]
          exact W.inv_val
        have recover : V.mulVec (P.mulVec z) = z := by
          rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
        rw [← congrFun recover j]
        change (∑ r, V j r * P.mulVec z r) ∈ critA (f + Q)
        apply Submodule.sum_mem
        intro r _
        rw [← rightD r]
        exact Ideal.mul_mem_left _ _ (memD _)
  have leftE (i : L) : E (.inl i) (g + h) = E (.inl i) g := by simp [hh]
  have rightE (i : U) : E (.inr i) (g + h) = E (.inr i) h := by simp [hg]
  have eqB : critB (g + h) = O := by
    unfold critB O
    apply congrArg (Ideal.span : Set B → Ideal B)
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i, (leftE i).symm⟩
      | inr i => exact Or.inr ⟨i, (rightE i).symm⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, leftE i⟩
      · exact ⟨Sum.inr i, rightE i⟩
  refine ⟨eqA, eqB, ?_⟩
  rintro noIso ⟨φ, base, value⟩
  have transport {X Y T : Type} [CommRing X] [CommRing Y] [Algebra k X] [Algebra k Y]
      [Fintype T] (e : X ≃ₐ[k] Y) (u : R →ₐ[k] X) (v : R →ₐ[k] Y)
      (he : ∀ t, e (u t) = v t) (F : T → Derivation k Y Y)
      (gen : ∀ d : Derivation k Y Y, (∀ t, d (v t) = 0) →
        ∃ c : T → Y, ∀ y, d y = ∑ i, c i * F i y)
      (d : Derivation k X X) (rel : ∀ t, d (u t) = 0)
      (x : X) (y : Y) (hxy : e x = y) :
      e (d x) ∈ Ideal.span (Set.range fun i => F i y) := by
    let δ : Derivation k Y Y := Derivation.mk'
      (e.toLinearMap.comp (d.toLinearMap.comp e.symm.toLinearMap)) (by
        intro s t
        change e (d (e.symm (s * t))) = s • e (d (e.symm t)) + t • e (d (e.symm s))
        simp [Derivation.leibniz, smul_eq_mul])
    have hδ (w : Y) : δ w = e (d (e.symm w)) := rfl
    obtain ⟨c, hc⟩ := gen δ (by
      intro t
      rw [hδ, ← he, e.symm_apply_apply, rel, map_zero])
    have hy := hc y
    rw [hδ, show e.symm y = x by rw [← hxy, e.symm_apply_apply]] at hy
    rw [hy]
    apply Submodule.sum_mem
    intro i _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  apply noIso
  refine ⟨Ideal.quotientEquivAlg N O φ ?_⟩
  rw [← eqA, ← eqB]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have back := transport φ.symm b a (fun t => by rw [← base, φ.symm_apply_apply])
      D genD (E i) (hE i) (g + h) (f + Q) (by rw [← value, φ.symm_apply_apply])
    have mapped := Ideal.mem_map_of_mem (φ : A →+* B) back
    change φ (φ.symm (E i (g + h))) ∈ Ideal.map (φ : A →+* B) (critA (f + Q)) at mapped
    rw [φ.apply_symm_apply] at mapped
    exact mapped
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact transport φ a b base E genE (D i) (hD i) (f + Q) (g + h) value
