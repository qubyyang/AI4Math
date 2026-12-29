import Mathlib

theorem Conjectures.LanglandsBridges.HorizontalNilpotentComponentExclusion : (by
  classical
  exact
    ∀ (k X Z G I V R : Type*) [Field k] [CharZero k]
      [TopologicalSpace X] [TopologicalSpace Z] [Group G]
      [AddCommGroup V] [Module k V] (n : ℕ)
      (M : V →ₗ[k] Matrix (Fin n) (Fin n) k)
      (act : G → X → X) (ad : G →* Module.End k V)
      (h : X → I → Module.End k V)
      (p : Z → X) (rep : Z → V) (o : X)
      (θ : Module.End k V) (S : Finset V) (height : V →ₗ[k] k)
      (diag : Submodule k V) (space : R → Submodule k V)
      (supp : R → Finset V),
      let fixed := fun x v => ∀ i, h x i v = v
      let cone := fun x => {v : V | fixed x v ∧ IsNilpotent (M v)}
      Function.Injective M → Function.Injective θ →
      (∀ v, (fixed o v → θ v = v → v = 0)) →
      (∀ v, (v ∈ S → fixed o v ∧ θ v ∈ S ∧ height v = 1)) →
      (∀ r, (supp r).Nonempty ∧ supp r ⊆ S) →
      (∀ v, (fixed o v → v ∈ diag ⊔ ⨆ r, space r)) →
      (∀ v, (v ∈ diag → ∀ i j, (i ≠ j → M v i j = 0))) →
      (∀ g v, (IsNilpotent (M v) → IsNilpotent (M (ad g v)))) →
      (∀ g x i v, h (act g x) i (ad g v) = ad g (h x i v)) →
      IsClosedMap p →
      (∀ z, rep z ≠ 0 ∧ IsNilpotent (M (rep z))) →
      (∀ x v, (v ≠ 0 → IsNilpotent (M v) →
        ∃ (z : Z) (c : k), p z = x ∧ c ≠ 0 ∧ rep z = c • v)) →
      (∀ i, IsClosed {z : Z | h (p z) i (rep z) = rep z}) →
      S = ∅ ∧ (∀ v, (fixed o v → v ∈ diag)) ∧
      (∀ x, (o ∈ closure (Set.range fun g => act g x) → cone x = {0}))) := by
  classical
  intro k X Z G I V R _ _ _ _ _ _ _ n M act ad h p rep o θ S height diag space supp
  intro fixed cone hM hθ hzero hS hsupp hspan hoff hnil hequiv hp hrep hlift hclosed
  have himage : S.image θ = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact (hS v hv).2.1
    · exact (Finset.card_image_of_injective S hθ).ge
  have hsum : (∑ v ∈ S, v) = 0 := by
    apply hzero
    · intro i
      rw [map_sum]
      exact Finset.sum_congr rfl fun v hv => (hS v hv).1 i
    · rw [map_sum]
      calc
        _ = ∑ w ∈ S.image θ, w := (Finset.sum_image hθ.injOn).symm
        _ = _ := by rw [himage]
  have hempty : S = ∅ := by
    have hc : (S.card : k) = 0 := by
      calc
        _ = ∑ _v ∈ S, (1 : k) := by simp
        _ = ∑ v ∈ S, height v := Finset.sum_congr rfl fun v hv => (hS v hv).2.2.symm
        _ = 0 := by rw [← map_sum, hsum, map_zero]
    exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hc)
  have hd : ∀ v, fixed o v → v ∈ diag := by
    intro v hv
    suffices diag ⊔ (⨆ r, space r) ≤ diag from this (hspan v hv)
    refine sup_le le_rfl (iSup_le fun r => ?_)
    obtain ⟨w, hw⟩ := (hsupp r).1
    have hwS := (hsupp r).2 hw
    simp [hempty] at hwS
  have vanish : ∀ v, fixed o v → IsNilpotent (M v) → v = 0 := by
    intro v hv hn
    let d : Fin n → k := fun i => M v i i
    have he : M v = Matrix.diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [d]
      · simp [Matrix.diagonal_apply_ne _ hij, hoff v (hd v hv) i j hij]
    obtain ⟨m, hm⟩ := hn
    rw [he, Matrix.diagonal_pow] at hm
    have dz : d = fun _ => (0 : k) := by
      funext i
      have hi : d i ^ m = 0 := by
        simpa using congrArg (fun A : Matrix (Fin n) (Fin n) k => A i i) hm
      exact (pow_eq_zero_iff'.mp hi).1
    apply hM
    rw [he, dz, Matrix.diagonal_zero, map_zero]
  refine ⟨hempty, hd, ?_⟩
  intro x hx
  let F : Set Z := ⋂ i : I, {z : Z | h (p z) i (rep z) = rep z}
  have hc : IsClosed (p '' F) := hp F (isClosed_iInter hclosed)
  ext v
  constructor
  · rintro ⟨hv, hn⟩
    change v = 0
    by_contra hne
    have horbit : Set.range (fun g => act g x) ⊆ p '' F := by
      rintro _ ⟨g, rfl⟩
      have hg : ad g v ≠ 0 := by
        intro he
        apply hne
        calc
          v = (ad (g⁻¹) * ad g) v := by rw [← map_mul, inv_mul_cancel, map_one]; rfl
          _ = 0 := by
            change ad (g⁻¹) (ad g v) = 0
            rw [he, map_zero]
      obtain ⟨z, c, hz, _, hr⟩ := hlift (act g x) (ad g v) hg (hnil g v hn)
      refine ⟨z, Set.mem_iInter.mpr fun i => ?_, hz⟩
      change h (p z) i (rep z) = rep z
      rw [hz, hr, map_smul, hequiv, hv i]
    obtain ⟨z, hz, hzo⟩ := closure_minimal horbit hc hx
    apply (hrep z).1
    refine vanish _ ?_ (hrep z).2
    intro i
    rw [← hzo]
    exact Set.mem_iInter.mp hz i
  · intro hv
    change v = 0 at hv
    subst v
    refine ⟨fun i => map_zero (h x i), 1, ?_⟩
    rw [map_zero, pow_one]
