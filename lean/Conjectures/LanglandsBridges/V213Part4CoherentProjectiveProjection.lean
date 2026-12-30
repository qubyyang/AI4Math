import Mathlib

theorem Conjectures.LanglandsBridges.V213Part4CoherentProjectiveProjection : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [Algebra ℂ R] [IsNoetherianRing R]
      (P : Type) (fiber : (R →ₐ[ℂ] ℂ) → P → ℕ) (K : Set R)
      (V : Type) [AddCommGroup V] [Module R V]
      (d : V →ₗ[R] V) (l : ℕ) (F : ℕ → Submodule R V)
      (E : Type) [AddCommGroup E] [Module R E] [Module.Finite R E]
      (read : V → E),
      (∀ p : R →ₐ[ℂ] ℂ, ((∀ s ∈ K, p s = 0) ↔ ∃ t : P, 0 < fiber p t)) →
      (∀ x, d (d x) = 0) → F 0 = ⊤ → F l = ⊥ →
      (∀ i, F (i+1) ≤ F i) →
      (∀ i x, x ∈ F i → d x ∈ F i) →
      (∀ y, ∃ x, d x = 0 ∧ read x = y) →
      (∀ x, d x = 0 → ∀ y, read (x + d y) = read x) →
      (∀ (a : R) x, d x = 0 → read (a • x) = a • read x) →
      read 0 = 0 →
      (∀ s ∈ K, ∀ i : ℕ, i < l →
        ∃ (m : ℕ) (c ξ h : Fin m → Module.End R V),
          (∀ j x, x ∈ F i → h j x ∈ F i ∧
            ξ j x - d (h j x) - h j (d x) ∈ F (i+1) ∧
            d (c j x) - c j (d x) ∈ F (i+1)) ∧
          (∀ j x, x ∈ F (i+1) → c j x ∈ F (i+1)) ∧
          ∀ x, x ∈ F i → s • x - ∑ j, c j (ξ j x) ∈ F (i+1)) →
      (∀ s ∈ K, ∀ y : E, s ^ l • y = 0) ∧
      ∀ (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module R N]
        (red : M →+ E) (q : M →+ N) (shift : M →+ M),
        Function.Surjective q →
        (∀ x, red x = 0 → ∃ y, shift y = x) →
        (∀ y, q (shift y) = 0) →
        (∀ a : R, ∀ x : M, ∃ y, red y = a • red x ∧ q y = a • q x) →
        Module.Finite R N ∧
        (∀ s ∈ K, ∀ y : N, s ^ l • y = 0) ∧
        ∀ p : R →ₐ[ℂ] ℂ,
          (∀ a : R, p a ≠ 0 → ∃ y : N, a • y ≠ 0) →
          ∃ t : P, 0 < fiber p t) := by
  classical
  intro R _ _ _ P fiber K V _ _ d l F E _ _ _ read
    hfiber dd htop hbot _ _ hrep hbound hscalar hzero hlayer
  have kill : ∀ s ∈ K, ∀ y : E, s ^ l • y = 0 := by
    intro s hs y
    have step : ∀ i ≤ l, ∃ x ∈ F i, d x = 0 ∧ read x = s ^ i • y := by
      intro i
      induction i with
      | zero =>
        intro _
        obtain ⟨x, hx, hr⟩ := hrep y
        exact ⟨x, by simp [htop], hx, by simpa using hr⟩
      | succ i ih =>
        intro hi
        obtain ⟨x, hx, dx, rx⟩ := ih (Nat.le_of_succ_le hi)
        obtain ⟨m, c, ξ, h, hc, stable, approx⟩ := hlayer s hs i hi
        let z := ∑ j, c j (h j x)
        have hz : s • x - d z ∈ F (i+1) := by
          have herr : (∑ j, (c j (ξ j x) - d (c j (h j x)))) ∈ F (i+1) := by
            refine Submodule.sum_mem _ fun j _ => ?_
            obtain ⟨hh, he, _⟩ := hc j x hx
            rw [dx, map_zero, sub_zero] at he
            have h₁ := stable j _ he
            rw [map_sub] at h₁
            have h₂ := (hc j _ hh).2.2
            have diff := (F (i+1)).sub_mem h₁ h₂
            rw [sub_sub_sub_cancel_right] at diff
            exact diff
          rw [Finset.sum_sub_distrib] at herr
          have hsum := (F (i+1)).sub_mem (approx x hx) ((F (i+1)).neg_mem herr)
          rw [sub_neg_eq_add, sub_add_sub_cancel] at hsum
          unfold z
          rw [map_sum]
          exact hsum
        refine ⟨s • x - d z, hz, by rw [map_sub, map_smul, dx, dd, smul_zero, sub_zero], ?_⟩
        have ds : d (s • x) = 0 := by rw [map_smul, dx, smul_zero]
        rw [sub_eq_add_neg, ← map_neg, hbound _ ds, hscalar s x dx, rx,
          pow_succ', mul_smul]
    obtain ⟨x, hx, _, hr⟩ := step l le_rfl
    rw [hbot, Submodule.mem_bot] at hx
    rw [← hr, hx, hzero]
  refine ⟨kill, ?_⟩
  intro M N _ _ _ red q shift surj lift vanish scale
  have descent (x : M) (hx : red x = 0) : q x = 0 := by
    obtain ⟨y, rfl⟩ := lift x hx
    exact vanish y
  let G : Submodule R (E × N) := Submodule.ofLinearComb
    {u : E × N | ∃ x, red x = u.1 ∧ q x = u.2}
    ⟨(red 0, q 0), 0, rfl, rfl⟩ (by
      intro u hu v hv a b
      obtain ⟨x, hx, hq⟩ := hu
      obtain ⟨y, hy, hr⟩ := hv
      obtain ⟨w, hw, hwq⟩ := scale a x
      obtain ⟨z, hz, hzq⟩ := scale b y
      refine ⟨w + z, ?_, ?_⟩
      · change red (w + z) = a • u.1 + b • v.1
        rw [map_add, hw, hz, hx, hy]
      · change q (w + z) = a • u.2 + b • v.2
        rw [map_add, hwq, hzq, hq, hr])
  haveI : Module.Finite R G := by
    apply Module.Finite.of_injective ((LinearMap.fst R E N).comp G.subtype)
    intro u v huv
    change u.val.1 = v.val.1 at huv
    obtain ⟨x, hx, hq⟩ := u.property
    obtain ⟨y, hy, hr⟩ := v.property
    have he := descent (x - y) (by rw [map_sub, hx, hy, huv, sub_self])
    rw [map_sub, hq, hr, sub_eq_zero] at he
    exact Subtype.ext (Prod.ext huv he)
  have killN : ∀ s ∈ K, ∀ y : N, s ^ l • y = 0 := by
    intro s hs y
    obtain ⟨x, rfl⟩ := surj y
    obtain ⟨z, hz, hq⟩ := scale (s ^ l) x
    exact hq.symm.trans (descent z (hz.trans (kill s hs _)))
  refine ⟨Module.Finite.of_surjective ((LinearMap.snd R E N).comp G.subtype) ?_, killN, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := surj y
    exact ⟨⟨(red x, q x), x, rfl, rfl⟩, hx⟩
  · intro p hp
    apply (hfiber p).mp
    intro s hs
    by_contra hn
    obtain ⟨y, hy⟩ := hp (s ^ l) (by rw [map_pow]; exact pow_ne_zero _ hn)
    exact hy (killN s hs y)
