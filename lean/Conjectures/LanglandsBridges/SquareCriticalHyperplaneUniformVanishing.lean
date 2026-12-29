import Mathlib

theorem Conjectures.LanglandsBridges.SquareCriticalHyperplaneUniformVanishing : (by
  classical
  exact
    ∀ (k D : Type) [Field k] [CharP k 2] [CategoryTheory.Category.{0} D]
      [CategoryTheory.Preadditive D] (d n t h B : ℕ),
      let H := fun X Y : D => Quiver.Hom X Y
      let c : {X Y Z : D} → H X Y → H Y Z → H X Z :=
        fun {X Y Z} f g => CategoryTheory.CategoryStruct.comp f g
      let ge := fun m : ℕ => 2 * (2*d-1) * n < m
      (d = 9 ∨ d = 15) → 0 < n →
      ∀ (A P Q : ℕ → D) (S : CategoryTheory.Functor D D)
        (e : ∀ m, CategoryTheory.Iso (A m) (P m))
        (r : ∀ m, H (P m) (Q m))
        (hp : ∀ m, H (P m) (S.obj (P m)))
        (hq : ∀ m, H (Q m) (S.obj (Q m)))
        (cone : ∀ X Y : D, H X Y → D)
        (X : ℕ → Type) (bet : ∀ m, X m → D → ℤ → ℕ)
        (sq : ∀ m, X m → ℤ → ℕ)
        (U : ∀ m, X m → Bool → ℤ → ℕ)
        (Y : ∀ m, X m → Bool → Type)
        (row : ∀ m x a, Y m x a → ℤ → ℕ)
        (tau : ∀ m x a, Y m x a → Fin m → k)
        (base : ∀ m x a, Y m x a → ℕ → ℤ → ℕ),
        (∀ m, ge m →
          hp m = 0 ∧ c (r m) (hq m) = c (hp m) (S.map (r m))) →
        (∀ m, ge m → ∀ x : X m, ∀ j : ℤ,
          bet m x (cone _ _ (c (e m).hom (r m))) j = U m x true (j+1) ∧
          sq m x j = U m x false (j+2*(h : ℤ)+1)) →
        (∀ m, ge m → ∀ (x : X m) (a : Bool) (j : ℤ),
          U m x a j ≠ 0 → ∃ (y : Y m x a) (i : ℤ), i ≤ j ∧ row m x a y i ≠ 0) →
        (∀ m, ge m → ∀ (x : X m) (a : Bool) (y : Y m x a),
          let z := (Finset.univ.filter (fun l => tau m x a y l = 0)).card
          let f := base m x a y
          (z = m → a = true ∧ ∀ i, row m x a y i ≠ 0 → sq m x i ≠ 0) ∧
          (z ≠ m → z ≤ d*n ∧
            (∀ i, f 0 i ≠ 0 → -(B : ℤ) ≤ i) ∧
            (∀ j, j < m-z → ∀ i, f (j+1) i = f j (i+4-2*4)) ∧
            (∀ i, row m x a y i = f (m-z) (i+2*(t : ℤ))))) →
        ∃ C : ℕ, ∀ m, ge m →
          ∃ f : H (A m) (Q m), f = c (e m).hom (r m) ∧ c f (hq m) = 0 ∧
            ∀ (x : X m) (i : ℤ), i < 4*(m : ℤ) - C →
              bet m x (cone _ _ f) i = 0 ∧ sq m x i = 0) := by
  classical
  intro k D _ _ _ _ d n t h B H c ge _ _ A P Q S e r hp hq cone X bet sq U Y row tau base
  intro compat compare detect fibers
  refine ⟨4 * (d*n) + B + 2*t + 2*h + 2, ?_⟩
  intro m hm
  refine ⟨c (e m).hom (r m), rfl, ?_, ?_⟩
  · obtain ⟨hz, hc⟩ := compat m hm
    unfold c at hc ⊢
    rw [CategoryTheory.Category.assoc, hc, hz]
    simp
  intro x i hi
  have support (a : Bool) (j : ℤ) (hu : U m x a j ≠ 0) :
      4 * (m : ℤ) ≤ j + 4 * (↑(d*n) : ℤ) + B + 2*(t : ℤ) ∨
        (a = true ∧ ∃ q, q ≤ j ∧ sq m x q ≠ 0) := by
    obtain ⟨y, q, hqj, hr⟩ := detect m hm x a j hu
    let z := (Finset.univ.filter (fun l => tau m x a y l = 0)).card
    let F := base m x a y
    obtain ⟨hall, hreg⟩ := fibers m hm x a y
    by_cases hz : z = m
    · exact Or.inr ⟨(hall hz).1, q, hqj, (hall hz).2 q hr⟩
    left
    obtain ⟨hsize, hzero, hstep, hrow⟩ := hreg hz
    change z ≤ d*n at hsize
    have bound (s : ℕ) (hs : s ≤ m-z) :
        ∀ v : ℤ, F s v ≠ 0 → 4 * (s : ℤ) - B ≤ v := by
      induction s with
      | zero =>
        intro v hv
        have := hzero v hv
        omega
      | succ s ih =>
        intro v hv
        have heq : F (s+1) v = F s (v+4-2*4) := hstep s hs v
        rw [heq] at hv
        have := ih (by omega) _ hv
        omega
    rw [hrow q] at hr
    have := bound (m-z) le_rfl (q+2*(t : ℤ)) hr
    omega
  have square (q : ℤ) (hn : sq m x q ≠ 0) :
      4 * (m : ℤ) ≤ q + 2*(h : ℤ) + 1 + 4 * (↑(d*n) : ℤ) + B + 2*(t : ℤ) := by
    rw [(compare m hm x q).2] at hn
    exact (support false _ hn).resolve_right (fun hbad => Bool.false_ne_true hbad.1)
  constructor
  · rw [(compare m hm x i).1]
    by_contra hn
    rcases support true _ hn with hb | ⟨_, q, hq', hnq⟩
    · omega
    · have := square q hnq
      omega
  · by_contra hn
    have := square i hn
    omega
