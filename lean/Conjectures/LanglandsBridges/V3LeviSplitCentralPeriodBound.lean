import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.OpenSubgroup

theorem Conjectures.LanglandsBridges.V3LeviSplitCentralPeriodBound : (by
  classical
  exact
    ∀ (Z Γ H Δ k I : Type) [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
      [Group Γ] [TopologicalSpace Γ] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [T2Space H] [Group Δ] [Fintype Δ] [Field k]
      (K Ξ : Subgroup Z) (p : H →* Δ) (σ : Γ →* H) (f : Z → k)
      (r : ℕ) (χ : Fin r → p.ker →* kˣ) (F : I → Γ) (t : I → Fin r → Z),
    let L := K ⊔ Ξ
    let e := L.index
    IsOpen (K : Set Z) →
    (∃ C : Set Z, IsCompact C ∧ ∀ z : Z, ∃ c ∈ C, z * c⁻¹ ∈ Ξ) →
    f ≠ 0 → (∀ x, ∀ u ∈ K, f (x*u) = f x) → (∀ x, ∀ u ∈ Ξ, f (x*u) = f x) →
    Continuous σ → Function.Injective (fun y : p.ker => fun j => χ j y) →
    (∀ g : Γ, p (σ g) = 1 → g ∈ closure {x : Γ | ∃ i : I, ∃ a : Γ, x = a * F i * a⁻¹}) →
    (∀ i : I, ∃ h : σ (F i) ∈ p.ker, ∀ j x,
      f (x * t i j) = ((χ j ⟨σ (F i), h⟩ : kˣ) : k) * f x) →
    0 < e ∧ (∀ g, p (σ g) = 1 → σ g ^ e = 1) ∧
    (Set.range σ).Finite ∧ (Set.range σ).ncard ≤ Fintype.card Δ * e ^ r) := by
  classical
  intro Z Γ H Δ k I _ _ _ _ _ _ _ _ _ _ _ _ K Ξ p σ f r χ F t L e
  intro hK hcompact hf hKperiod hΞperiod hσ hχ hdense hmatch
  obtain ⟨C, hC, hcover⟩ := hcompact
  have hLopen : IsOpen (L : Set Z) :=
    Subgroup.isOpen_mono (show K ≤ L from le_sup_left) hK
  letI : DiscreteTopology (Z ⧸ L) := QuotientGroup.discreteTopology hLopen
  let q : Z → Z ⧸ L := QuotientGroup.mk
  have hqC : q '' C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨z, hz⟩ : ∃ z, q z = y := QuotientGroup.mk_surjective y
    obtain ⟨c, hc, hzc⟩ := hcover z
    have hqzc : q z = q c := by
      change (z : Z ⧸ L) = (c : Z ⧸ L)
      apply QuotientGroup.eq_iff_div_mem.mpr
      change z / c ∈ K ⊔ Ξ
      exact Subgroup.mem_sup_right (by simpa only [div_eq_mul_inv] using hzc)
    exact ⟨c, hc, hqzc.symm.trans hz⟩
  letI : Finite (Z ⧸ L) := by
    apply Set.finite_univ_iff.mp
    rw [← hqC]
    exact (hC.image (QuotientGroup.continuous_mk : Continuous q)).finite_of_discrete
  have he : 0 < e := Nat.pos_of_ne_zero L.index_ne_zero_of_finite
  letI : NeZero e := ⟨Nat.ne_of_gt he⟩
  have hperiod (x u : Z) (hu : u ∈ L) : f (x * u) = f x := by
    obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup.mp (show u ∈ K ⊔ Ξ from hu)
    rw [← hab, ← mul_assoc, hΞperiod _ _ hb, hKperiod _ _ ha]
  obtain ⟨x₀, hx₀⟩ : ∃ x : Z, f x ≠ 0 := by
    apply Classical.byContradiction
    intro h
    apply hf
    funext x
    exact Classical.byContradiction (fun hx => h ⟨x, hx⟩)
  have hsample (i : I) : σ (F i) ^ e = 1 := by
    obtain ⟨hi, htranslate⟩ := hmatch i
    let y : p.ker := ⟨σ (F i), hi⟩
    have hy : y ^ e = 1 := by
      apply hχ
      funext j
      change χ j (y ^ e) = χ j 1
      let a : k := (χ j y : k)
      have hiter (n : ℕ) : f (x₀ * (t i j) ^ n) = a ^ n * f x₀ := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ (t i j), ← mul_assoc, htranslate j, ih, pow_succ' a, mul_assoc]
      have hcancel : a ^ e * f x₀ = 1 * f x₀ := by
        rw [← hiter e, hperiod x₀ _ (L.pow_index_mem (t i j)), one_mul]
      have ha : a ^ e = 1 := mul_right_cancel₀ hx₀ hcancel
      rw [map_pow, map_one]
      exact (mem_rootsOfUnity e (χ j y)).mp ((mem_rootsOfUnity' e (χ j y)).mpr ha)
    exact congrArg (fun v : p.ker => (v : H)) hy
  have hclosed : IsClosed {g : Γ | σ g ^ e = 1} :=
    isClosed_eq ((continuous_pow e).comp hσ) continuous_const
  have hsubset :
      {x : Γ | ∃ i : I, ∃ a : Γ, x = a * F i * a⁻¹} ⊆ {g : Γ | σ g ^ e = 1} := by
    rintro x ⟨i, a, rfl⟩
    change σ (a * F i * a⁻¹) ^ e = 1
    simp only [map_mul, map_inv, conj_pow, hsample i, mul_one, mul_inv_cancel]
  have hsplit (g : Γ) (hg : p (σ g) = 1) : σ g ^ e = 1 :=
    closure_minimal hsubset hclosed (hdense g hg)
  let P : σ.range →* Δ := p.domRestrict σ.range
  let inclusion (y : P.ker) : p.ker := ⟨((y : σ.range) : H), y.property⟩
  have hkerPow (y : P.ker) : inclusion y ^ e = 1 := by
    apply Subtype.ext
    change ((y : σ.range) : H) ^ e = 1
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp (y : σ.range).property
    have hp : p ((y : σ.range) : H) = 1 := y.property
    rw [← hg] at hp ⊢
    exact hsplit g hp
  let encode (y : P.ker) (j : Fin r) : rootsOfUnity e k :=
    ⟨χ j (inclusion y), (mem_rootsOfUnity e _).mpr (by
      rw [← map_pow, hkerPow y, map_one])⟩
  have hencode : Function.Injective encode := by
    intro a b hab
    have h : inclusion a = inclusion b := hχ (funext fun j =>
      congrArg (fun u : Fin r → rootsOfUnity e k => (u j : kˣ)) hab)
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun v : p.ker => (v : H)) h
  let projection : P.range → Δ := fun z => z
  have hprojection : Function.Injective projection := Subtype.coe_injective
  letI : Finite σ.range := P.finite_iff_finite_ker_range.mpr
    ⟨Finite.of_injective encode hencode, Finite.of_injective projection hprojection⟩
  have hkerCard : Nat.card P.ker ≤ e ^ r := calc
    Nat.card P.ker ≤ Nat.card (Fin r → rootsOfUnity e k) :=
      Nat.card_le_card_of_injective encode hencode
    _ = Nat.card (rootsOfUnity e k) ^ r := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin]
    _ ≤ e ^ r := Nat.pow_le_pow_left (card_rootsOfUnity k e) r
  have hprojectionCard : Nat.card P.range ≤ Fintype.card Δ := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective projection hprojection
  refine ⟨he, hsplit, ?_, ?_⟩
  · apply Set.finite_coe_iff.mp
    change Finite σ.range
    infer_instance
  · change Nat.card σ.range ≤ Fintype.card Δ * e ^ r
    rw [← Subgroup.card_ker_mul_card_range P, mul_comm (Nat.card P.ker)]
    exact Nat.mul_le_mul hprojectionCard hkerCard
