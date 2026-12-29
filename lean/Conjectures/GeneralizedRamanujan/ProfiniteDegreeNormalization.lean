import Mathlib

open CategoryTheory ProfiniteGrp.ProfiniteCompletion

theorem Conjectures.GeneralizedRamanujan.ProfiniteDegreeNormalization : (by
  classical
  exact let A := GrpCat.of (Multiplicative ℤ)
        let D := ProfiniteGrp.ProfiniteCompletion.completion A
        let e : D := ProfiniteGrp.ProfiniteCompletion.etaFn A (Multiplicative.ofAdd (1 : ℤ))
        ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
          [CompactSpace G] [TotallyDisconnectedSpace G] (d : G →ₜ* D) (t : G), d t = e →
          ∀ (ℓ : ℕ) [Fact ℓ.Prime] (χ : G →ₜ* (PadicAlgCl ℓ)ˣ) (r : ℕ), 0 < r →
          ∃ u : D →ₜ* (PadicAlgCl ℓ)ˣ, (u e)^r = χ t ∧
            Set.range (fun g => χ g / (u (d g))^r) = χ '' {g | d g = 1}) := by
  classical
  intro A D e G _ _ _ _ _ d t ht ℓ _ χ r hr
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (χ t).val hr
  have hn : a ≠ 0 := by
    rintro rfl
    exact (χ t).ne_zero (ha.symm.trans (zero_pow hr.ne'))
  let b := Units.mk0 a hn
  have hb : b ^ r = χ t := Units.ext ha
  letI : TotallyDisconnectedSpace (PadicAlgCl ℓ)ˣ := by
    rw [totallyDisconnectedSpace_iff]
    exact isTotallyDisconnected_of_image Units.continuous_val.continuousOn
      Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let H := (Subgroup.zpowers b).topologicalClosure
  let F : Fin r × G → (PadicAlgCl ℓ)ˣ := fun p => b ^ p.1.val * χ p.2
  have hc : IsCompact (Set.range F) :=
    isCompact_range (((continuous_of_discreteTopology :
      Continuous (fun i : Fin r => b ^ i.val)).comp continuous_fst).mul
        (χ.continuous.comp continuous_snd))
  have hi : (H : Set (PadicAlgCl ℓ)ˣ) ⊆ Set.range F := by
    apply closure_minimal _ hc.isClosed
    rintro _ ⟨n, rfl⟩
    have hp : (0 : ℤ) < r := by exact_mod_cast hr
    have hlt := Int.emod_lt_of_pos n hp
    let i : Fin r := ⟨(n % r).toNat, by omega⟩
    refine ⟨(i, t ^ (n / (r : ℤ))), ?_⟩
    change b ^ i.val * χ (t ^ (n / (r : ℤ))) = b ^ n
    rw [map_zpow, ← hb, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    exact (congrArg (fun x : ℤ => x + r * (n / (r : ℤ)))
      (Int.toNat_of_nonneg (Int.emod_nonneg n hp.ne'))).trans (Int.emod_add_mul_ediv n r)
  letI : CompactSpace H := isCompact_iff_compactSpace.mp
    (hc.of_isClosed_subset (Subgroup.isClosed_topologicalClosure _) hi)
  let c : H := ⟨b, subset_closure (Subgroup.mem_zpowers b)⟩
  let P := ProfiniteGrp.of H
  let f : A ⟶ (CategoryTheory.forget₂ ProfiniteGrp GrpCat).obj P :=
    GrpCat.ofHom (zpowersHom H c)
  let v := (lift (P := P) f).hom
  let u : D →ₜ* (PadicAlgCl ℓ)ˣ :=
    { toMonoidHom := H.subtype.comp v.toMonoidHom
      continuous_toFun := continuous_subtype_val.comp v.continuous }
  have hu : u e = b := by
    have he : v e = c := by
      have h := DFunLike.congr_fun (congrArg (fun q => GrpCat.Hom.hom q)
        (lift_eta (P := P) f)) (Multiplicative.ofAdd (1 : ℤ))
      change v e = c ^ (1 : ℤ) at h
      exact h.trans (zpow_one c)
    exact congrArg Subtype.val he
  refine ⟨u, by rw [hu, hb], Set.Subset.antisymm ?_ ?_⟩
  · have hclosed := (isCompact_range (d.continuous.prodMk χ.continuous)).isClosed
    have hall : ∀ x : D, (x, u x ^ r) ∈ Set.range (fun g => (d g, χ g)) := by
      intro x
      refine closure_minimal (s := Set.range (etaFn A))
        (t := (fun y : D => (y, u y ^ r)) ⁻¹' Set.range (fun g => (d g, χ g)))
        ?_ (hclosed.preimage (continuous_id.prodMk (u.continuous.pow r)))
        (denseRange (G := A) x)
      rintro _ ⟨z, rfl⟩
      let n := Multiplicative.toAdd (show Multiplicative ℤ from z)
      have hz : etaFn A z = e ^ n := by
        have h : (Multiplicative.ofAdd (1 : ℤ)) ^ n = z := by
          apply Multiplicative.toAdd.injective
          simp [n]
        exact (congrArg (eta A).hom h.symm).trans (map_zpow (eta A).hom _ n)
      refine ⟨t ^ n, Prod.ext ?_ ?_⟩
      · change d (t ^ n) = etaFn A z
        rw [map_zpow, ht, hz]
      · change χ (t ^ n) = u (etaFn A z) ^ r
        rw [map_zpow, hz, map_zpow, hu, ← hb]
        simp only [← zpow_natCast, ← zpow_mul, mul_comm (r : ℤ) n]
    rintro _ ⟨g, rfl⟩
    obtain ⟨y, hy⟩ := hall (d g)
    obtain ⟨hd, hχ⟩ := Prod.mk.inj hy
    exact ⟨g / y, by simp [hd], by simp [hχ]⟩
  · rintro _ ⟨g, hg, rfl⟩
    change d g = 1 at hg
    exact ⟨g, by simp [hg]⟩
