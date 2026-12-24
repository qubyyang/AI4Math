import Mathlib

theorem Conjectures.CenterManuscripts.CubicProjectiveCandidates : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let C := fun l => one l ∧ (poly l).totalDegree = 3 ∧ ∀ u, ¬ bad l u; let D := fun l : List (ℤ × ℕ × ℕ) => {v : Option ℚ | let x : ℚ := if v.isSome then 1 else 0; let y : ℚ := v.getD 1; ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => (t.1 : ℚ) * x^t.2.1 * y^t.2.2)).sum = 0}; (∃ f : List (ℤ × ℕ × ℕ) →. List (Option ℚ), Partrec f ∧ ∀ l, C l → ∃ w ∈ f l, w.Nodup ∧ w.length ≤ 3 ∧ ∀ v, (v ∈ w ↔ v ∈ D l)) → (∃ f : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec f ∧ ∀ l, one l → ∃ v ∈ f l, v.Nodup ∧ v.length ≤ 16 ∧ (∀ u ∈ v, u ∈ Z l ∧ ¬ bad l u) ∧ ((Z l).Finite → ∀ u ∈ Z l, ¬ bad l u → u ∈ v)) → (∀ l, C l → (Z l).Finite → (D l).Finite → (Z l).ncard + (D l).ncard ≤ 16) → (∃ f : List (ℤ × ℕ × ℕ) →. (List (ℚ × ℚ) × List (Option ℚ)), Partrec f ∧ ∀ l, C l → ∃ v ∈ f l, v.1.Nodup ∧ v.2.Nodup ∧ v.1.length + v.2.length ≤ 16 ∧ (∀ u ∈ v.1, u ∈ Z l) ∧ (∀ t, t ∈ v.2 ↔ t ∈ D l) ∧ ((Z l).Finite → ∀ u ∈ Z l, u ∈ v.1))) := by
  classical
  intro poly Z absq high K par one bad C D
  rintro ⟨boundary, hb, hboundary⟩ ⟨affine, ha, haffine⟩ hbound
  let pack := fun (w : List (Option ℚ)) (v : List (ℚ × ℚ)) =>
    (v.take (16 - w.length), w)
  have hp : Primrec₂ pack := by
    unfold Primrec₂ pack
    exact Primrec.pair
      (Primrec.list_take.comp
        (Primrec.nat_sub.comp (Primrec.const 16) (Primrec.list_length.comp Primrec.fst))
        Primrec.snd)
      Primrec.fst
  refine ⟨fun l => (boundary l).bind (fun w => (affine l).map (pack w)), ?_, ?_⟩
  · refine Partrec.bind (g := fun l w => (affine l).map (pack w)) hb ?_
    unfold Partrec₂
    refine Partrec.map (g := fun (p : List (ℤ × ℕ × ℕ) × List (Option ℚ)) v =>
      pack p.2 v) (ha.comp Computable.fst) ?_
    unfold Computable₂
    exact hp.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd
  intro l hl
  obtain ⟨w, hw, hwd, hwlen, hwmem⟩ := hboundary l hl
  obtain ⟨v, hv, hvd, _, hsound, hfull⟩ := haffine l hl.1
  refine ⟨pack w v, Part.mem_bind hw (Part.mem_map (pack w) hv), ?_⟩
  dsimp only [pack]
  have hsub := List.take_sublist (16 - w.length) v
  refine ⟨hsub.nodup hvd, hwd, ?_, fun u hu => (hsound u (hsub.subset hu)).1, hwmem, ?_⟩
  · rw [List.length_take]
    omega
  intro hfin u hu
  have hD : (↑w.toFinset : Set (Option ℚ)) = D l := by
    ext t
    exact List.mem_toFinset.trans (hwmem t)
  have hdfin : (D l).Finite := hD ▸ w.toFinset.finite_toSet
  have hsize := hbound l hl hfin hdfin
  rw [← hD, Set.ncard_coe_finset, List.toFinset_card_of_nodup hwd] at hsize
  have hinc : (↑v.toFinset : Set (ℚ × ℚ)) ⊆ Z l := by
    intro a ha'
    exact (hsound a (List.mem_toFinset.mp ha')).1
  have hvlen := Set.ncard_le_ncard hinc hfin
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hvd] at hvlen
  have hfit : v.length ≤ 16 - w.length := by omega
  rw [List.take_of_length_le hfit]
  exact hfull hfin u hu (hl.2.2 u)
