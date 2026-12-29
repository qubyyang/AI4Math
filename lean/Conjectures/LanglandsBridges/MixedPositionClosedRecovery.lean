import Mathlib

open CategoryTheory AlgebraicGeometry

theorem Conjectures.LanglandsBridges.MixedPositionClosedRecovery : (by
  classical
  exact
    let S := AlgebraicGeometry.Scheme.{0}
    let H : S → S → Type := fun X Y => Quiver.Hom X Y
    let c : {X Y Z : S} → H X Y → H Y Z → H X Z :=
      fun {X Y Z} f g => CategoryTheory.CategoryStruct.comp f g
    ∀ (B D X Y : S) (i : H D B) (a : H X D) (b : H Y B) (p : H X Y),
      AlgebraicGeometry.IsClosedImmersion i →
      AlgebraicGeometry.IsProper a → AlgebraicGeometry.IsSeparated b →
      c a i = c p b →
      ∀ (G P : S → Type) [∀ U, Group (G U)]
        (act : ∀ U, G U →* Equiv.Perm (P U))
        (cover : ∀ T : S, H T D → S)
        (e : ∀ T d, H (cover T d) T)
        (left : ∀ T d, G (cover T d))
        (raw : ∀ T d, H (cover T d) X → P (cover T d))
        (total : ∀ T d, H (cover T d) Y → P (cover T d)),
        (∀ T d, CategoryTheory.Epi (e T d)) →
        (∀ T d x y, c x a = c (e T d) d → c y a = c (e T d) d →
          raw T d x = raw T d y → x = y) →
        (∀ T d x, c x a = c (e T d) d →
          total T d (c x p) = act (cover T d) (left T d) (raw T d x)) →
        AlgebraicGeometry.IsClosedImmersion p ∧
        (∀ T : S, ∀ y : H T Y, y ∈ Set.range (fun x : H T X => c x p) →
          ∃! d : H T D, c d i = c y b ∧
            ∃! x : H T X, c x p = y ∧ c x a = d ∧
              raw T d (c (e T d) x) =
                act (cover T d) ((left T d)⁻¹) (total T d (c (e T d) y))) ∧
        (∀ (T : S) (d : H T D) (x : H T X), c x a = d →
          ∀ Z : Set (P (cover T d)),
            (raw T d (c (e T d) x) ∈ Z ↔
              total T d (c (e T d) (c x p)) ∈ act (cover T d) (left T d) '' Z)) ∧
        ∀ (X' Y' : S) (j : H X' X) (p' : H X' Y') (g : H Y' Y),
          CategoryTheory.IsPullback p' j g p → AlgebraicGeometry.IsClosedImmersion p') := by
  classical
  dsimp only
  intro B D X Y i a b p hi ha hb hcomm G P inst act cover e left raw total he hraw htotal
  have base (T : Scheme.{0}) (x : T ⟶ X) : (x ≫ a) ≫ i = (x ≫ p) ≫ b := by
    rw [Category.assoc, hcomm, Category.assoc]
  have frame (T : Scheme.{0}) (d : T ⟶ D) (x : T ⟶ X) (hx : x ≫ a = d) :
      total T d (e T d ≫ (x ≫ p)) =
        act (cover T d) (left T d) (raw T d (e T d ≫ x)) := by
    rw [← Category.assoc]
    exact htotal T d _ (by rw [Category.assoc, hx])
  haveI hp : Mono p := by
    constructor
    intro T x y hxy
    have hy : y ≫ a = x ≫ a := by
      apply (cancel_mono i).mp
      rw [base T y, base T x, hxy]
    let d := x ≫ a
    haveI : Epi (e T d) := he T d
    apply (cancel_epi (e T d)).mp
    apply hraw T d
    · exact Category.assoc _ _ _
    · rw [Category.assoc, hy]
    · apply (act (cover T d) (left T d)).injective
      rw [← frame T d x rfl, ← frame T d y hy, hxy]
  haveI hpb : IsProper (p ≫ b) := by
    rw [← hcomm]
    infer_instance
  have closed : IsClosedImmersion p :=
    (IsClosedImmersion.iff_isProper_and_mono p).mpr ⟨IsProper.of_comp p b, hp⟩
  refine ⟨closed, ?_, ?_, ?_⟩
  · rintro T _ ⟨x, rfl⟩
    refine ⟨x ≫ a, ⟨base T x, ?_⟩, ?_⟩
    · refine ⟨x, ⟨rfl, rfl, ?_⟩, fun z hz => (cancel_mono p).mp hz.1⟩
      rw [frame T (x ≫ a) x rfl, map_inv]
      exact ((act _ _).symm_apply_apply _).symm
    · exact fun d hd => (cancel_mono i).mp (hd.1.trans (base T x).symm)
  · intro T d x hx Z
    rw [frame T d x hx]
    constructor
    · exact fun hz => ⟨_, hz, rfl⟩
    · rintro ⟨z, hz, heq⟩
      exact (act (cover T d) (left T d)).injective heq ▸ hz
  · intro X' Y' j p' g sq
    exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip closed
