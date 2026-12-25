import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaA

namespace Conjectures.Bsd.ErUpperMegaA

open NumberField Filter

private theorem vf_norm_lower {K : Type} [Field K] [NumberField K] {x : K}
    (hx : x ≠ 0) (hf : ∀ e : FinPlace K, (Place.fin e).abs x ≤ 1) :
    1 ≤ |(Algebra.norm ℚ x : ℝ)| := by
  classical
  let r := Algebra.norm ℚ x
  have hd : r.den = 1 := by
    by_contra h
    obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd h
    letI : Fact p.Prime := ⟨hp⟩
    have hb : ‖(r : ℚ_[p])‖ ≤ 1 := by
      rw [← PadicComplex.norm_extends' p, PadicComplex.coe_eq p,
        map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p)), map_ratCast]
      change ‖(↑(Algebra.norm ℚ x) : PadicComplex p)‖ ≤ 1
      rw [← eq_ratCast (algebraMap ℚ (PadicComplex p)),
        Algebra.norm_eq_prod_embeddings, norm_prod]
      apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      intro σ _
      exact hf ⟨⟨p, hp⟩, σ.toRingHom⟩
    exact Rat.padicValuation_le_one_iff.mp
      ((Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp hb) hdiv
  have he : (r.num : ℚ) = r := (Rat.den_eq_one_iff r).mp hd
  have hn : r.num ≠ 0 := by
    intro hz
    have hr : r ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
    exact hr (he.symm.trans (by rw [hz, Int.cast_zero]))
  change 1 ≤ |(r : ℝ)|
  rw [← he, Rat.cast_intCast]
  exact_mod_cast Int.one_le_abs hn

private theorem vf_conjugate_bounds [PlaceAPI] (K : Type) [Field K] [NumberField K]
    [IsTotallyComplex K] : False := by
  classical
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let A : Place K := .arch φ.toRingHom
  let B : Place K := .arch (ComplexEmbedding.conjugate φ.toRingHom)
  have hba : B ≠ A := by
    intro h
    exact IsTotallyComplex.complexEmbedding_not_isReal φ.toRingHom
      (ComplexEmbedding.isReal_iff.mpr (Place.arch.inj h))
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  let f : Place K → ℝ := fun v =>
    if v = A then -1 else if v = B then adelicCost K * d + 1 else 0
  have hA : f A = -1 := by simp [f]
  have hB : f B = adelicCost K * d + 1 := by simp [f, hba]
  have hoff (v : Place K) (ha : v ≠ A) (hb : v ≠ B) : f v = 0 := by
    simp [f, ha, hb]
  let a : Divisor K := {
    val := f
    cofinite := ((eventually_cofinite_ne A).and (eventually_cofinite_ne B)).mono
      fun v hv => hoff v hv.1 hv.2
  }
  have hdeg : adelicCost K ≤ a.deg := by
    have hs : Function.support f ⊆ (↑({A, B} : Finset (Place K)) : Set (Place K)) := by
      intro v hv
      by_contra h
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact hv (hoff v h.1 h.2)
    change adelicCost K ≤ (∑ᶠ v, f v) / d
    rw [finsum_eq_sum_of_support_subset f hs, Finset.sum_insert (by simp [hba.symm]),
      Finset.sum_singleton, le_div_iff₀ hd, hA, hB]
    linarith
  obtain ⟨x, hx, h⟩ := PlaceAPI.approx a hdeg (fun _ => 0)
    (Eventually.of_forall fun _ => rfl) (fun _ => rfl)
  have bound (v : Place K) : v.abs x ≤ Real.exp (f v) := by
    simpa only [sub_zero] using h v
  have lower := vf_norm_lower hx (fun e => by
    have hv := bound (.fin e)
    rw [hoff _ (by unfold A; exact fun h' => nomatch h')
      (by unfold B; exact fun h' => nomatch h'), Real.exp_zero] at hv
    exact hv)
  have hφ : ‖φ x‖ < 1 := by
    have hv := bound A
    rw [hA] at hv
    exact hv.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have upper (σ : K →ₐ[ℚ] ℂ) : ‖σ x‖ ≤ 1 := by
    change (Place.arch σ.toRingHom).abs x ≤ 1
    by_cases ha : Place.arch σ.toRingHom = A
    · rw [ha]
      exact hφ.le
    by_cases hb : Place.arch σ.toRingHom = B
    · rw [hb]
      change ‖ComplexEmbedding.conjugate φ.toRingHom x‖ ≤ 1
      rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]
      exact hφ.le
    have hv := bound (.arch σ.toRingHom)
    rw [hoff _ ha hb, Real.exp_zero] at hv
    exact hv
  apply lower.not_gt
  rw [← Complex.norm_ratCast, ← eq_ratCast (algebraMap ℚ ℂ),
    Algebra.norm_eq_prod_embeddings, norm_prod]
  calc
    _ < ∏ _σ : K →ₐ[ℚ] ℂ, (1 : ℝ) :=
      Finset.prod_lt_prod₀ (fun σ _ => norm_pos_iff.mpr (fun hz =>
        hx (σ.injective (hz.trans (map_zero σ).symm)))) (fun σ _ => upper σ)
        ⟨φ, Finset.mem_univ _, hφ⟩
    _ = 1 := by simp

end Conjectures.Bsd.ErUpperMegaA

theorem Conjectures.Bsd.ClosureErVfProducerRun : (Conjectures.Bsd.ErUpperMegaA.Targets.VfProducerRun) := by
  intro _ _
  letI : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  obtain ⟨ζ, hζ⟩ := (CyclotomicField.isCyclotomicExtension 3 ℚ).exists_isPrimitiveRoot
    (Set.mem_singleton 3) (by decide)
  letI : NumberField.IsTotallyComplex (CyclotomicField 3 ℚ) :=
    NumberField.nrRealPlaces_eq_zero_iff.mp
      (NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
        (by decide : 2 < (3 : ℕ)) hζ)
  exact (Conjectures.Bsd.ErUpperMegaA.vf_conjugate_bounds (CyclotomicField 3 ℚ)).elim
