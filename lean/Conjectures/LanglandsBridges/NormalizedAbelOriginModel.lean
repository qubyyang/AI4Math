import Mathlib

theorem Conjectures.LanglandsBridges.NormalizedAbelOriginModel : (by
  classical
  exact
    ∀ (a : ℕ), 0 < a →
      let J := Fin a
      let coord := fun (R : Type) [CommRing R] (j : J) (x : J → R) => x j = 1
      let vec := fun (R : Type) [CommRing R] (u : Rˣ) (x : J → R) =>
        fun j => (u : R) * x j
      let trans := fun (R : Type) [CommRing R] (B : Matrix J J R)
          (x : J → R) (v : Rˣ) => vec R v⁻¹ (B.mulVec x)
      (∀ (R : Type) [CommRing R],
        (∀ j : J, ∀ y : J → R, (IsUnit (y j) ↔
          ∃! p : (J → R) × Rˣ, coord R j p.1 ∧ vec R p.2 p.1 = y)) ∧
        (∀ (j l : J) (B : Matrix J J R) (x : J → R) (u v : Rˣ),
          (coord R j x → (v : R) = B.mulVec x l →
            coord R l (trans R B x v) ∧
            (∀ c : Rˣ, vec R (c*v*u) (trans R B x v) = B.mulVec (vec R (c*u) x)) ∧
            (∀ (C : Matrix J J R) (w : Rˣ),
              trans R C (trans R B x v) w = trans R (C*B) x (w*v)) ∧
            (∀ (A : Type) [CommRing A] (f : R →+* A),
              (fun i => f (vec R u x i)) = vec A (Units.map f.toMonoidHom u) (f ∘ x) ∧
              (fun i => f (trans R B x v i)) =
                trans A (B.map f) (f ∘ x) (Units.map f.toMonoidHom v))))) ∧
      (∀ (C D : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D]
        (T : CategoryTheory.Functor C D) (S : CategoryTheory.Functor D D)
        (X Y : C) (O Z : D)
        (d₀ : Quiver.Hom O (S.obj O)) (d₁ : Quiver.Hom (T.obj X) (S.obj (T.obj X)))
        (d₂ : Quiver.Hom (T.obj Y) (S.obj (T.obj Y))) (d₃ : Quiver.Hom Z (S.obj Z))
        (e : CategoryTheory.Iso O (T.obj X))
        (f : CategoryTheory.Iso X Y)
        (g : CategoryTheory.Iso (T.obj Y) Z),
        let c := fun {A B C' : D} (u : Quiver.Hom A B) (v : Quiver.Hom B C') =>
          CategoryTheory.CategoryStruct.comp u v
        c e.hom d₁ = c d₀ (S.map e.hom) →
        c (T.map f.hom) d₂ = c d₁ (S.map (T.map f.hom)) →
        c g.hom d₃ = c d₂ (S.map g.hom) →
        ∃! h : CategoryTheory.Iso O Z,
          h.hom = c e.hom (c (T.map f.hom) g.hom) ∧
          c h.hom d₃ = c d₀ (S.map h.hom)) ∧
      ∀ (E : Type) [Field E] (I : Type) (o : I)
        (A Q : I → ℤ → Type)
        [∀ x i, AddCommGroup (A x i)] [∀ x i, Module E (A x i)]
        [∀ x i, AddCommGroup (Q x i)] [∀ x i, Module E (Q x i)]
        (l : ∀ x i, A x (i-2) →ₗ[E] A x i)
        (p : ∀ x i, A x i →ₗ[E] Q x i),
        (∀ x, ∃ d : ℤ, ∀ i, (i < d → Subsingleton (A x i))) →
        (∀ x i, LinearMap.range (l x i) = LinearMap.ker (p x i)) →
        (∀ x i, Subsingleton (Q x i)) →
        (∀ x i, Subsingleton (A x i)) ∧
        ∀ (U V : Type) [AddCommGroup U] [Module E U] [AddCommGroup V] [Module E V]
          (i : ℤ) (j : U →ₗ[E] A o i) (r : A o i →ₗ[E] V), r.comp j = 0) := by
  classical
  intro a ha J coord vec trans
  refine ⟨?_, ?_, ?_⟩
  · intro R _
    constructor
    · intro j y
      have slot (x : J → R) (u : Rˣ) (hx : coord R j x) (hy : vec R u x = y) :
          (u : R) = y j := by
        change x j = 1 at hx
        simpa only [vec, hx, mul_one] using congrFun hy j
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨(vec R u⁻¹ y, u), ⟨Units.inv_mul_of_eq hu, ?_⟩, ?_⟩
        · funext i
          exact Units.mul_inv_cancel_left u (y i)
        · rintro ⟨x, v⟩ ⟨hx, hy⟩
          have hv : v = u := Units.ext ((slot x v hx hy).trans hu.symm)
          subst v
          have hvec : x = vec R u⁻¹ y := by
            funext i
            change x i = (↑u⁻¹ : R) * y i
            rw [← congrFun hy i]
            exact (Units.inv_mul_cancel_left u (x i)).symm
          exact congrArg (fun z : J → R => (z, u)) hvec
      · rintro ⟨⟨x, u⟩, ⟨hx, hy⟩, _⟩
        exact ⟨u, slot x u hx hy⟩
    · intro j l B x u v _ hv
      refine ⟨Units.inv_mul_of_eq hv, ?_, ?_, ?_⟩
      · intro c
        change (↑(c * v * u) : R) • ((↑v⁻¹ : R) • B.mulVec x) =
          B.mulVec ((↑(c * u) : R) • x)
        rw [Matrix.mulVec_smul, smul_smul, mul_right_comm c v u, Units.val_mul,
          mul_assoc, Units.mul_inv, mul_one]
      · intro C w
        change (↑w⁻¹ : R) • C.mulVec ((↑v⁻¹ : R) • B.mulVec x) =
          (↑(w * v)⁻¹ : R) • (C * B).mulVec x
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_smul, mul_inv_rev,
          Units.val_mul, mul_comm (↑w⁻¹ : R)]
      · intro A _ f
        constructor
        · funext i
          exact map_mul f (u : R) (x i)
        · funext i
          change f ((↑v⁻¹ : R) * B.mulVec x i) =
            (↑((Units.map f.toMonoidHom v)⁻¹) : A) * (B.map f).mulVec (f ∘ x) i
          rw [map_mul, RingHom.map_mulVec, ← map_inv]
          rfl
  · intro C D _ _ T S X Y O Z d₀ d₁ d₂ d₃ e f g c he hf hg
    refine ⟨e.trans ((T.mapIso f).trans g), ⟨rfl, ?_⟩, fun h hh =>
      CategoryTheory.Iso.ext hh.1⟩
    change c (c e.hom (c (T.map f.hom) g.hom)) d₃ =
      c d₀ (S.map (c e.hom (c (T.map f.hom) g.hom)))
    dsimp only [c] at he hf hg ⊢
    rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc, hg,
      ← CategoryTheory.Category.assoc (T.map f.hom) d₂, hf,
      CategoryTheory.Category.assoc d₁, ← CategoryTheory.Category.assoc e.hom d₁, he,
      CategoryTheory.Category.assoc d₀, S.map_comp, S.map_comp]
  · intro E _ I o A Q _ _ _ _ l p lower exactness vanish
    have zeroA : ∀ x i, Subsingleton (A x i) := by
      intro x
      obtain ⟨d, hd⟩ := lower x
      have step (n : ℕ) : ∀ i : ℤ, i < d + n → Subsingleton (A x i) := by
        induction n with
        | zero =>
          intro i hi
          exact hd i (by omega)
        | succ n ih =>
          intro i hi
          letI := ih (i - 2) (by omega)
          letI := vanish x i
          have hz (y : A x i) : y = 0 := by
            have hy : y ∈ LinearMap.range (l x i) := by
              rw [exactness, LinearMap.mem_ker]
              exact Subsingleton.elim _ _
            obtain ⟨z, rfl⟩ := hy
            rw [Subsingleton.elim z 0, map_zero]
          exact ⟨fun y z => (hz y).trans (hz z).symm⟩
      intro i
      exact step (i - d + 1).toNat i (by omega)
    refine ⟨zeroA, ?_⟩
    intro U V _ _ _ _ i j r
    letI := zeroA o i
    apply LinearMap.ext
    intro u
    change r (j u) = 0
    rw [Subsingleton.elim (j u) 0, map_zero]
