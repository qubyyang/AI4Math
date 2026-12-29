import Mathlib

theorem Conjectures.LanglandsBridges.WildTrialityImmersionObstruction : (by
  classical
  exact
    ∀ (R B k G : Type) [CommRing R] [IsDomain R] [CommRing B]
      [Algebra R B] [Field k] [CharP k 3] [Group G] [Fintype G]
      (s : G) (ρ : G →* (B ≃ₐ[R] B)) (φ : B →+* k)
      (D : Subalgebra R B) (tr : B →ₗ[R] D) (lD : D →ₗ[R] R)
      (σ : G →* Equiv.Perm (Fin 28)) (j : Fin 28),
      s ^ 3 = 1 → s ≠ 1 → (∀ x : B, φ (ρ s x) = φ x) →
      (∀ x : B, (x ∈ D ↔ (∀ g : G, ρ g x = x))) →
      (∀ x : B, (tr x : B) = ∑ g : G, ρ g x) →
      (∀ ψ : B →ₗ[R] R, ∃ x : B, ∀ y : B, ψ y = lD (tr (x * y))) →
      (∀ x : D, (∀ y : D, lD (x * y) = 0) → x = 0) →
      (∀ g : G, σ g j = j) →
      ∀ (S T : Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
        (f : S →ₐ[R] T) (e : T →ₐ[R] R)
        (δ : (Fin 28 → B) →ₗ[R] (S →ₗ[R] R)),
        Function.Surjective f → Function.Injective δ →
        (∀ u : S →ₗ[R] R,
          (u ∈ LinearMap.range δ ↔
            (∀ x y : S, u (x * y) = e (f x) * u y + e (f y) * u x))) →
        (∀ v : Fin 28 → B,
          ((∀ x : S, (f x = 0 → δ v x = 0)) ↔
           (∀ (g : G) (i : Fin 28), v (σ g i) = ρ g (v i)))) →
        ¬ Algebra.Smooth R T) := by
  classical
  intro R B k G _ _ _ _ _ _ _ _ s ρ φ D tr lD σ j hs hn hφ hD ht hd hl hj
    S T _ _ _ _ f e δ hf hi hr he hsm
  let I := RingHom.ker f.toRingHom
  let q := Ideal.Quotient.mkₐ R (I ^ 2)
  have sur : Function.Surjective f.kerSquareLift := by
    intro t
    obtain ⟨x, rfl⟩ := hf t
    exact ⟨q x, rfl⟩
  have nil : IsNilpotent (RingHom.ker f.kerSquareLift.toRingHom) := by
    refine ⟨2, ?_⟩
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
    rfl
  let a := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R T) f.kerSquareLift sur nil
  choose p hp using fun x : S => (show Function.Surjective q from
    Ideal.Quotient.mkₐ_surjective _ _) (a (f x))
  have fp (x : S) : f (p x) = f x := by
    change f.kerSquareLift (q (p x)) = f x
    rw [hp]
    exact Algebra.FormallySmooth.liftOfSurjective_apply _ _ sur nil _
  let c : B →ₗ[R] (Fin 28 → B) :=
    { toFun := fun b _ => b
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let d := δ.comp c
  have prod (b : B) := (hr (d b)).mp ⟨c b, rfl⟩
  have eq (b : B) (x y : S) (h : q x = q y) : d b x = d b y := by
    have hm : x - y ∈ I ^ 2 := Ideal.Quotient.eq_zero_iff_mem.mp
      (show q (x - y) = 0 by rw [map_sub, h, sub_self])
    rw [pow_two] at hm
    rw [← sub_eq_zero, ← map_sub]
    refine Submodule.mul_induction_on (C := fun z => d b z = 0) hm ?_ ?_
    · intro u hu v hv
      change f u = 0 at hu
      change f v = 0 at hv
      rw [prod, hu, hv, map_zero, zero_mul, zero_mul, add_zero]
    · intro u v hu hv
      rw [map_add, hu, hv, add_zero]
  let U (b : B) : S →ₗ[R] R :=
    { toFun := fun x => d b (p x)
      map_add' := by
        intro x y
        rw [← map_add]
        apply eq
        rw [map_add, hp, hp, hp, map_add, map_add]
      map_smul' := by
        intro r x
        simp only [RingHom.id_apply, ← map_smul]
        apply eq
        simp only [hp, map_smul] }
  have hu (b : B) : U b ∈ LinearMap.range δ := by
    apply (hr _).mpr
    intro x y
    change d b (p (x * y)) = e (f x) * d b (p y) + e (f y) * d b (p x)
    rw [eq b _ (p x * p y) (by simp only [map_mul, hp]), prod, fp, fp]
  choose w hw using hu
  have inv (b : B) : w b j ∈ D := by
    apply (hD _).mpr
    intro g
    have hz : ∀ x, f x = 0 → δ (w b) x = 0 := by
      intro x hx
      rw [hw]
      change d b (p x) = 0
      rw [eq b _ 0 (by rw [hp, hx, map_zero, map_zero]), map_zero]
    simpa only [hj] using ((he _).mp hz g j).symm
  let P : B →ₗ[R] D :=
    { toFun := fun b => ⟨w b j, inv b⟩
      map_add' := by
        intro b b'
        have H : w (b + b') = w b + w b' := by
          apply hi
          rw [map_add, hw, hw, hw]
          ext x
          change d (b + b') (p x) = d b (p x) + d b' (p x)
          rw [map_add, LinearMap.add_apply]
        exact Subtype.ext (congrFun H j)
      map_smul' := by
        intro r b
        have H : w (r • b) = r • w b := by
          apply hi
          rw [map_smul, hw, hw]
          ext x
          change d (r • b) (p x) = r • d b (p x)
          rw [map_smul, LinearMap.smul_apply]
        exact Subtype.ext (congrFun H j) }
  have fixP (y : D) : P y = y := by
    have H : w y = c y := by
      apply hi
      rw [hw]
      ext x
      have hz := (he (c y)).mpr (fun g _ => ((hD _).mp y.property g).symm)
        (p x - x) (by rw [map_sub, fp, sub_self])
      rw [map_sub, sub_eq_zero] at hz
      exact hz
    exact Subtype.ext (congrFun H j)
  obtain ⟨z, hz⟩ := hd (lD.comp P)
  have one : tr z = 1 := by
    apply sub_eq_zero.mp
    apply hl
    intro y
    have tm : tr (z * (y : B)) = tr z * y := by
      apply Subtype.ext
      change (tr (z * (y : B)) : B) = (tr z : B) * (y : B)
      rw [ht, ht, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by rw [map_mul, (hD _).mp y.property g]
    have H := hz y
    rw [LinearMap.comp_apply, fixP, tm] at H
    rw [sub_mul, one_mul, map_sub, ← H, sub_self]
  let F (g : G) := φ (ρ g z)
  have step (g : G) : F (s * g) = F g := by
    unfold F
    rw [map_mul]
    exact hφ _
  have cyc (g : G) : s * (s * (s * g)) = g := by
    rw [← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, hs, one_mul]
  have free (g : G) : s * g ≠ g := fun h => hn (mul_right_cancel (h.trans (one_mul g).symm))
  have van (A : Finset G) : (∀ g ∈ A, s * g ∈ A) → ∑ g ∈ A, F g = 0 := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      intro hA
      rcases A.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
      · simp
      let C : Finset G := {g, s * g, s * (s * g)}
      have sub : C ⊆ A := by
        simp only [C, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hg, hA _ hg, hA _ (hA _ hg)⟩
      have rest : ∑ x ∈ A \ C, F x = 0 := by
        apply ih _ (Finset.sdiff_ssubset sub ⟨g, by simp [C]⟩)
        intro x hx
        obtain ⟨ha, hc⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hA _ ha, fun h => hc ?_⟩
        have closed (y : G) (hy : y ∈ C) : s * y ∈ C := by
          simp only [C, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (cyc _)
        simpa only [cyc] using closed _ (closed _ h)
      have ne : g ≠ s * (s * g) := by
        intro h
        exact free g ((congrArg (s * ·) h).trans (cyc g))
      rw [← Finset.sum_sdiff sub, rest, zero_add]
      have h3 : (3 : k) = 0 := by simpa using (CharP.cast_eq_zero k 3)
      simp only [C, Finset.sum_insert (show g ∉ ({s * g, s * (s * g)} : Finset G)
        by simp [ne, (free g).symm]), Finset.sum_insert (show s * g ∉ ({s * (s * g)} : Finset G)
        by simp [(free (s * g)).symm]), Finset.sum_singleton, step]
      linear_combination F g * h3
  have H := congrArg φ (ht z)
  rw [one, Subalgebra.coe_one, map_one, map_sum] at H
  exact one_ne_zero (H.trans (van Finset.univ (by simp)))
