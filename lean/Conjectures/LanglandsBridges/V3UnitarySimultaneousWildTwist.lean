import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Algebra.Group.Quotient

open scoped BigOperators

private theorem v3ExtendSubgroupCharacter {G : Type} [CommGroup G] [Finite G]
    (H : Subgroup G) (φ : H →* ℂˣ) :
    ∃ ψ : G →* ℂˣ, ∀ h : H, ψ h = φ h := by
  obtain ⟨ψ, hψ⟩ := MonoidHom.domRestrict_surjective (M := ℂ) H φ
  exact ⟨ψ, fun h => DFunLike.congr_fun hψ h⟩

private theorem v3ExtendCyclicCharacter {G : Type} [CommGroup G] [Finite G]
    (x : G) (w : ℂˣ) (hw : orderOf w = orderOf x) :
    ∃ η : G →* ℂˣ, η x = w := by
  let g : Subgroup.zpowers x := ⟨x, Subgroup.mem_zpowers x⟩
  have hgen : ∀ y : Subgroup.zpowers x, y ∈ Subgroup.zpowers g := by
    intro y
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp y.property
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext ?_⟩
    simpa only [Subgroup.coe_zpow, g] using hk
  have hg : orderOf g = orderOf x := Subgroup.orderOf_mk _ _
  have hd : orderOf w ∣ orderOf g := (hw.trans hg.symm).dvd
  let φ := monoidHomOfForallMemZpowers hgen hd
  obtain ⟨η, hη⟩ := v3ExtendSubgroupCharacter (Subgroup.zpowers x) φ
  exact ⟨η, (hη g).trans (monoidHomOfForallMemZpowers_apply_gen hgen hd)⟩

theorem Conjectures.LanglandsBridges.V3UnitarySimultaneousWildTwist : (by
  classical
  exact
    ∀ (A P R I : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
      [CommGroup P] [Finite P] [CommGroup R] [Finite R] [Fintype I]
      (U : I → Type) [∀ i, CommGroup (U i)] [∀ i, Finite (U i)]
      (j : P × (∀ i, U i) →* A) (J : Subgroup A) (χ : P →* ℂˣ)
      (v : I) (res : U v →* R) (x : ∀ i, U i) (a : I → ℕ),
    let unit := fun (i : I) (z : U i) => ((1 : P), Pi.mulSingle i z)
    let red := fun y : P × (∀ i, U i) => res (y.2 v)
    let n := Nat.card (A ⧸ J)
    IsOpen (J : Set A) → Finite (A ⧸ J) →
    (∀ y, j y ∈ J → red y = 1 → y = 1) → res (x v) = 1 →
    (∀ i, 0 < a i ∧ x i ^ a i ≠ 1) →
    ∃ (θ : A →* ℂˣ) (corr : R →* ℂˣ) (η : ∀ i, U i →* ℂˣ),
      Continuous θ ∧ J ≤ θ.ker ∧ (∀ z, θ z ^ n = 1) ∧
      (∀ i, orderOf (η i (x i)) = orderOf (x i)) ∧
      (∀ y, θ (j y) = χ y.1 * (∏ i, η i (y.2 i)) * corr (red y)) ∧
      (∀ p, θ (j (p, 1)) = χ p) ∧
      (∀ i, orderOf (θ (j (unit i (x i)))) = orderOf (x i) ∧
        θ (j (unit i (x i))) ^ a i ≠ 1) ∧
      ∀ i k, orderOf (x i) = orderOf (x k) →
        θ (j (unit i (x i))) = θ (j (unit k (x k))) ∧
        (a i = 2 → θ (j (unit i (x i) * unit k (x k))) ≠ 1)) := by
  classical
  intro A P R I _ _ _ _ _ _ _ _ U _ _ j J χ v res x a
  dsimp only
  intro hOpen hFinite hRel hxv ha
  letI : Finite (A ⧸ J) := hFinite
  let unit (i : I) (z : U i) : P × (∀ k, U k) := (1, Pi.mulSingle i z)
  have hRoots (d : ℕ) : ∃ w : ℂˣ, 0 < d → orderOf w = d := by
    by_cases hd : 0 < d
    · letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
      obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ d
      let hu : IsUnit z := hz.isUnit (Nat.ne_of_gt hd)
      refine ⟨hu.unit, fun _ => ?_⟩
      rw [← orderOf_units, hu.unit_spec]
      exact hz.eq_orderOf.symm
    · exact ⟨1, fun hp => (hd hp).elim⟩
  choose root hroot using hRoots
  have hLocal (i : I) : ∃ η : U i →* ℂˣ, η (x i) = root (orderOf (x i)) :=
    v3ExtendCyclicCharacter (x i) _ (hroot _ (orderOf_pos (x i)))
  choose η hη using hLocal
  let φ : P × (∀ i, U i) →* ℂˣ :=
    { toFun := fun y => χ y.1 * (∏ i, η i (y.2 i))
      map_one' := by
        change χ 1 * (∏ i : I, η i (1 : U i)) = 1
        simp only [map_one, Finset.prod_const_one, mul_one]
      map_mul' := by
        intro y z
        change χ (y.1 * z.1) * (∏ i, η i (y.2 i * z.2 i)) =
          (χ y.1 * (∏ i, η i (y.2 i))) * (χ z.1 * (∏ i, η i (z.2 i)))
        simp only [map_mul, Finset.prod_mul_distrib]
        ac_rfl }
  let q : A →* A ⧸ J := QuotientGroup.mk' J
  let ρ : P × (∀ i, U i) →* R :=
    res.comp ((Pi.evalMonoidHom U v).comp (MonoidHom.snd P (∀ i, U i)))
  let f : P × (∀ i, U i) →* (A ⧸ J) × R := (q.comp j).prod ρ
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_one f).2
    intro y hy
    have hj : q (j y) = 1 := congrArg Prod.fst hy
    have hr : res (y.2 v) = 1 := congrArg Prod.snd hy
    exact hRel y ((QuotientGroup.eq_one_iff (j y)).mp hj) hr
  let e : (P × (∀ i, U i)) ≃* f.range := MonoidHom.ofInjective hf
  obtain ⟨ψ, hψ⟩ := v3ExtendSubgroupCharacter f.range (φ.comp e.symm.toMonoidHom)
  have hψf (y : P × (∀ i, U i)) : ψ (f y) = φ y := by
    have hy := hψ (e y)
    change ψ (f y) = φ (e.symm (e y)) at hy
    rw [e.symm_apply_apply] at hy
    exact hy
  let θQ : (A ⧸ J) →* ℂˣ := ψ.comp (MonoidHom.inl (A ⧸ J) R)
  let θ : A →* ℂˣ := θQ.comp q
  let corr : R →* ℂˣ := (ψ.comp (MonoidHom.inr (A ⧸ J) R))⁻¹
  have hfactor (y : P × (∀ i, U i)) :
      θ (j y) = χ y.1 * (∏ i, η i (y.2 i)) * corr (ρ y) := by
    have hsplit : ψ (q (j y), 1) * ψ (1, ρ y) = φ y := calc
      _ = ψ ((q (j y), 1) * (1, ρ y)) := (map_mul ψ _ _).symm
      _ = ψ (f y) := by
        change ψ ((q (j y), 1) * (1, ρ y)) = ψ (q (j y), ρ y)
        rw [Prod.mk_mul_mk, mul_one, one_mul]
      _ = φ y := hψf y
    change ψ (q (j y), 1) = φ y * (ψ (1, ρ y))⁻¹
    rw [← hsplit, mul_inv_cancel_right]
  have hprescribed (p : P) : θ (j (p, 1)) = χ p := by
    have hp := hfactor (p, 1)
    change θ (j (p, 1)) = χ p * (∏ i : I, η i (1 : U i)) * corr (res 1) at hp
    simpa only [map_one, Finset.prod_const_one, mul_one] using hp
  have hmarked (i : I) : θ (j (unit i (x i))) = root (orderOf (x i)) := by
    have hred : ρ (unit i (x i)) = 1 := by
      change res (Pi.mulSingle i (x i) v) = 1
      by_cases h : v = i
      · subst i
        rw [Pi.mulSingle_eq_same, hxv]
      · rw [Pi.mulSingle_eq_of_ne h, map_one]
    have hprod : (∏ k, η k (Pi.mulSingle i (x i) k)) = η i (x i) := by
      rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [Pi.mulSingle_eq_same]
      · intro k _ hk
        rw [Pi.mulSingle_eq_of_ne hk, map_one]
    have hi := hfactor (unit i (x i))
    change θ (j (unit i (x i))) =
      χ 1 * (∏ k, η k (Pi.mulSingle i (x i) k)) * corr (ρ (unit i (x i))) at hi
    simpa only [hred, hprod, hη i, map_one, one_mul, mul_one] using hi
  have hmarkedOrder (i : I) : orderOf (θ (j (unit i (x i)))) = orderOf (x i) := by
    rw [hmarked i]
    exact hroot _ (orderOf_pos (x i))
  have hmarkedPow (i : I) : θ (j (unit i (x i))) ^ a i ≠ 1 := by
    intro h
    have hd := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [hmarkedOrder i] at hd
    exact (ha i).2 (orderOf_dvd_iff_pow_eq_one.mp hd)
  letI : DiscreteTopology (A ⧸ J) := QuotientGroup.discreteTopology hOpen
  have hθQ : Continuous θQ := continuous_of_discreteTopology
  have hθ : Continuous θ := hθQ.comp (QuotientGroup.continuous_mk (N := J))
  have hker : J ≤ θ.ker := by
    intro z hz
    have hq : q z = 1 := (QuotientGroup.eq_one_iff z).2 hz
    change θQ (q z) = 1
    rw [hq, map_one]
  have hpow (z : A) : θ z ^ Nat.card (A ⧸ J) = 1 := by
    change θQ (q z) ^ Nat.card (A ⧸ J) = 1
    rw [← map_pow, pow_card_eq_one', map_one]
  refine ⟨θ, corr, η, hθ, hker, hpow, ?_, hfactor, hprescribed,
    fun i => ⟨hmarkedOrder i, hmarkedPow i⟩, ?_⟩
  · intro i
    rw [hη i]
    exact hroot _ (orderOf_pos (x i))
  · intro i k hik
    have heq : θ (j (unit i (x i))) = θ (j (unit k (x k))) := by
      rw [hmarked i, hmarked k, hik]
    refine ⟨heq, ?_⟩
    intro hai
    rw [map_mul j, map_mul θ, ← heq, ← pow_two, ← hai]
    exact hmarkedPow i
