import Mathlib

theorem Conjectures.EdgePublic.HcCompoundMinorUltrametricBound : ((∀ (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    (n m : ℕ), m ≤ n →
    ∀ (P Q : Matrix (Fin n) (Fin n) F) (S T : Fin m → Fin n),
    ∃ g : Fin m → Fin n, Function.Injective g ∧
      ‖((P * Q).submatrix S T).det‖ ≤
        ‖(P.submatrix S g).det‖ * ∏ i, ‖Q (g i) (T i)‖)) := by
  intro F _ _ n m hmn P Q S T
  classical
  have hprod (f : Fin m → Fin n → F) :
      (∏ i, ∑ j, f i j) = ∑ g : Fin m → Fin n, ∏ i, f i (g i) := by
    first
    | exact Fintype.prod_sum f
    | rw [Fintype.prod_sum]
    | exact?
  let term (g : Fin m → Fin n) : F :=
    (P.submatrix S g).det * ∏ i, Q (g i) (T i)
  have hexpand : ((P * Q).submatrix S T).det = ∑ g, term g := by
    simp only [term, Matrix.det_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    simp_rw [hprod, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.prod_mul_distrib, smul_mul_assoc]
  have hnorm (g : Fin m → Fin n) :
      ‖term g‖ = ‖(P.submatrix S g).det‖ * ∏ i, ‖Q (g i) (T i)‖ := by
    dsimp [term]
    rw [norm_mul]
    congr 1
    first
    | rw [norm_prod]
    | exact?
    | have hp (s : Finset (Fin m)) :
          ‖∏ i ∈ s, Q (g i) (T i)‖ = ∏ i ∈ s, ‖Q (g i) (T i)‖ := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih => simp [Finset.prod_insert hi, norm_mul, ih]
      exact hp Finset.univ
  have hadd (a b : F) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
    first
    | exact IsUltrametricDist.norm_add_le_max a b
    | exact norm_add_le_max a b
    | simpa [dist_eq_norm] using
        (IsUltrametricDist.dist_triangle_max (a + b) b (0 : F))
  by_contra h
  let L : ℝ := ‖((P * Q).submatrix S T).det‖
  have hlt (g : Fin m → Fin n) (hg : Function.Injective g) :
      ‖term g‖ < L := by
    apply lt_of_not_ge
    intro hle
    apply h
    exact ⟨g, hg, (hnorm g) ▸ hle⟩
  have hpos : 0 < L := by
    apply lt_of_le_of_lt (norm_nonneg (term (Fin.castLE hmn)))
    apply hlt
    intro i j hij
    apply Fin.ext
    exact congrArg (fun k : Fin n => k.val) hij
  have hall (g : Fin m → Fin n) : ‖term g‖ < L := by
    by_cases hg : Function.Injective g
    · exact hlt g hg
    · have hpair : ∃ i j, g i = g j ∧ i ≠ j := by
        by_contra hpair
        apply hg
        intro i j hij
        by_contra hne
        exact hpair ⟨i, j, hij, hne⟩
      obtain ⟨i, j, hij, hne⟩ := hpair
      have hz : (P.submatrix S g).det = 0 := by
        have he : ∀ k, (P.submatrix S g) k i = (P.submatrix S g) k j := by
          intro k
          simp [Matrix.submatrix_apply, hij]
        first
        | exact Matrix.det_zero_of_column_eq hne he
        | exact Matrix.det_zero_of_column_eq hne (funext he)
        | exact Matrix.det_zero_of_column_eq _ hne he
        | exact Matrix.det_zero_of_column_eq _ hne (funext he)
        | exact?
      simpa [term, hz] using hpos
  have hsum (s : Finset (Fin m → Fin n)) : ‖∑ g ∈ s, term g‖ < L := by
    induction s using Finset.induction_on with
    | empty => simpa using hpos
    | @insert g s hg ih =>
        rw [Finset.sum_insert hg]
        exact lt_of_le_of_lt (hadd _ _) (max_lt (hall g) ih)
  have hfinal := hsum Finset.univ
  rw [← hexpand] at hfinal
  exact (lt_irrefl L) hfinal
