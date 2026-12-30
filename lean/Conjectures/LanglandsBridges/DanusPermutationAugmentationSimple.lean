import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Pi

theorem Conjectures.LanglandsBridges.DanusPermutationAugmentationSimple : (by
  classical
  exact
    ∀ (I k : Type) [Fintype I] [Field k] [CharZero k] (D : Submodule k (I → k)),
      (∀ f ∈ D, ∑ i, f i = 0) →
      (∀ f ∈ D, ∀ σ : Equiv.Perm I, f ∘ σ ∈ D) →
      D ≠ ⊥ → ∀ f : I → k, (f ∈ D ↔ ∑ i, f i = 0)) := by
  classical
  intro I k _ _ _ D hsum hperm hD
  obtain ⟨g, hg, hg₀⟩ : ∃ g : I → k, g ∈ D ∧ g ≠ 0 := by
    by_contra h
    apply hD
    apply D.eq_bot_iff.mpr
    intro g hg
    by_contra hg₀
    exact h ⟨g, hg, hg₀⟩
  obtain ⟨a, b, habg⟩ : ∃ a b : I, g a ≠ g b := by
    by_contra h
    apply hg₀
    funext i
    have hconst (j : I) : g j = g i := by
      by_contra hj
      exact h ⟨j, i, hj⟩
    have hprod : (Fintype.card I : k) * g i = 0 := by
      calc
        (Fintype.card I : k) * g i = ∑ _j : I, g i := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ j : I, g j := Finset.sum_congr rfl (fun j _ => (hconst j).symm)
        _ = 0 := hsum g hg
    have hcard : (Fintype.card I : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩))
    change g i = 0
    exact (mul_eq_zero.mp hprod).resolve_left hcard
  have hab : a ≠ b := fun h => habg (congrArg g h)
  have hdiff : g a - g b ≠ 0 := sub_ne_zero.mpr habg
  let e : I → I → k := fun i => Pi.single i 1
  have hswap : (g a - g b)⁻¹ • (g - (g ∘ (Equiv.swap a b : I → I))) =
      e a - e b := by
    funext x
    change (g a - g b)⁻¹ * (g x - g (Equiv.swap a b x)) = e a x - e b x
    by_cases hxa : x = a
    · subst x
      simp [e, hab, inv_mul_cancel₀ hdiff]
    by_cases hxb : x = b
    · subst x
      rw [Equiv.swap_apply_right, ← neg_sub (g a) (g b), mul_neg, inv_mul_cancel₀ hdiff]
      simp [e, hab.symm]
    · simp [e, hxa, hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hbase : e a - e b ∈ D := by
    rw [← hswap]
    exact D.smul_mem _ (D.sub_mem hg (hperm g hg (Equiv.swap a b)))
  have hmove (i : I) : e i - e b ∈ D := by
    by_cases hib : i = b
    · subst i
      rw [sub_self]
      exact D.zero_mem
    · let σ : Equiv.Perm I := Equiv.swap i a
      have hσi : σ i = a := Equiv.swap_apply_left i a
      have hσb : σ b = b :=
        Equiv.swap_apply_of_ne_of_ne (fun h : b = i => hib h.symm) hab.symm
      have hcomp : (e a - e b) ∘ (σ : I → I) = e i - e b := by
        funext x
        have hi : σ x = a ↔ x = i := by
          simpa only [hσi] using (σ.injective.eq_iff : σ x = σ i ↔ x = i)
        have hb : σ x = b ↔ x = b := by
          simpa only [hσb] using (σ.injective.eq_iff : σ x = σ b ↔ x = b)
        change e a (σ x) - e b (σ x) = e i x - e b x
        simp only [e, Pi.single_apply, hi, hb]
      rw [← hcomp]
      exact hperm _ hbase σ
  intro f
  refine ⟨hsum f, ?_⟩
  intro hf
  have hmem : (∑ i : I, f i • (e i - e b)) ∈ D :=
    D.sum_mem fun i _ => D.smul_mem (f i) (hmove i)
  have hscale (i : I) : f i • e i = (Pi.single i (f i) : I → k) := by
    simpa only [e, smul_eq_mul, mul_one] using
      (Pi.single_smul' i (f i) (1 : k)).symm
  have htotal : (∑ i : I, f i • (e i - e b)) = f := by
    calc
      (∑ i : I, f i • (e i - e b)) =
          (∑ i : I, (Pi.single i (f i) : I → k)) - (∑ i : I, f i) • e b := by
        simp only [smul_sub, Finset.sum_sub_distrib, hscale, Finset.sum_smul]
      _ = f := by rw [LinearMap.sum_single_apply, hf, zero_smul, sub_zero]
  simpa only [htotal] using hmem
