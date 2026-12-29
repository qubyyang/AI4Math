import Mathlib

private theorem factorDual {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (f : A →ₗ[ℂ] B) (g : Module.Dual ℂ A)
    (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ T : Module.Dual ℂ B, ∀ x, T (f x) = g x := by
  let p := LinearMap.ker f
  obtain ⟨u, hu⟩ := (p.liftQ f le_rfl).exists_leftInverse_of_injective
    (p.ker_liftQ_eq_bot f le_rfl le_rfl)
  refine ⟨(p.liftQ g h).comp u, fun x => ?_⟩
  have hx : u (f x) = p.mkQ x := LinearMap.congr_fun hu (p.mkQ x)
  rw [LinearMap.comp_apply, hx]
  rfl

theorem Conjectures.EdgePublic.HcNilpotentFourierTransposeStabilization : (by
  classical
  exact (∀ (E V : Type*) [AddCommGroup E] [Module ℂ E]
      [AddCommGroup V] [Module ℂ V]
      (layer : ∀ n : ℕ, (Fin n → ℂ) →ₗ[ℂ] E),
    (∀ n, LinearMap.range (layer n) ≤ LinearMap.range (layer (n + 1))) →
    (∀ x : E, ∃ n y, layer n y = x) →
    letI : TopologicalSpace E := TopologicalSpace.coinduced
      (fun y : (Σ n : ℕ, Fin n → ℂ) => layer y.1 y.2) inferInstance
    ∀ (C : ℤ → Submodule ℂ E) (q : ℤ → V →ₗ[ℂ] E)
      (d : ℤ → E ≃ₗ[ℂ] E),
    Antitone C →
    (∀ a : ℤ, q a = (d a).toLinearMap.comp (q 0)) →
    (∀ a k : ℤ, (C (k - a)).map (d a).toLinearMap = C k) →
    let N : Submodule ℂ E := ⨆ j : ℕ, C (-(j : ℤ))
    let R : Submodule ℂ (Module.Dual ℂ V) :=
      (C 0).dualAnnihilator.map (q 0).dualMap
    FiniteDimensional ℂ R →
    ((∀ T : Module.Dual ℂ E, Continuous T) ∧
      ∀ (I : Type*) (x : I → E) (b : I → ℂ),
      (∀ J : Finset I, ∃ T : Module.Dual ℂ E, ∀ i ∈ J, T (x i) = b i) →
      ∃ T : Module.Dual ℂ E, Continuous T ∧ ∀ i, T (x i) = b i) ∧
    ((⨅ j : ℕ, (C (-(j : ℤ))).dualAnnihilator.map (q 0).dualMap) =
      N.dualAnnihilator.map (q 0).dualMap) ∧
    ((∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      (C (-(j : ℤ))).dualAnnihilator.map (q 0).dualMap =
        N.dualAnnihilator.map (q 0).dualMap) ∧
      ∀ k : ℤ, ∃ a : ℕ,
      (C k).dualAnnihilator.map (q (a : ℤ)).dualMap =
        N.dualAnnihilator.map (q (a : ℤ)).dualMap))) := by
  classical
  intro E V _ _ _ _ layer _ _ C q d hc hq hd N R hR
  letI : TopologicalSpace E := TopologicalSpace.coinduced
    (fun y : (Σ n : ℕ, Fin n → ℂ) => layer y.1 y.2) inferInstance
  letI : FiniteDimensional ℂ R := hR
  have cont (T : Module.Dual ℂ E) : Continuous T := by
    apply continuous_coinduced_dom.mpr
    apply continuous_sigma_iff.mpr
    intro n
    exact (T.comp (layer n)).continuous_of_finiteDimensional
  refine ⟨⟨cont, ?_⟩, ?_⟩
  · intro I x b hf
    have hk : LinearMap.ker (Finsupp.linearCombination ℂ x) ≤
        LinearMap.ker (Finsupp.linearCombination ℂ b) := by
      intro l hl
      obtain ⟨T, ht⟩ := hf l.support
      rw [LinearMap.mem_ker] at hl ⊢
      rw [← map_zero T, ← hl]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
      exact Finset.sum_congr rfl fun i hi => by rw [ht i hi]
    obtain ⟨T, ht⟩ := factorDual _ _ hk
    exact ⟨T, cont T, fun i => by simpa using ht (Finsupp.single i 1)⟩
  let D := fun j : ℕ => C (-(j : ℤ))
  have hm : Monotone D := fun i j hij => hc (show -(j : ℤ) ≤ -(i : ℤ) by omega)
  have memN (z : E) : z ∈ N ↔ ∃ j, z ∈ D j :=
    Submodule.mem_iSup_of_directed D hm.directed_le
  let A := fun j => (D j).dualAnnihilator.map (q 0).dualMap
  let B := N.dualAnnihilator.map (q 0).dualMap
  have char (P : Submodule ℂ E) (f : V →ₗ[ℂ] E) (t : Module.Dual ℂ V) :
      t ∈ P.dualAnnihilator.map f.dualMap ↔ ∀ v, f v ∈ P → t v = 0 := by
    constructor
    · rintro ⟨T, hT, rfl⟩ v hv
      exact (P.mem_dualAnnihilator T).mp hT _ hv
    · intro h
      have hk : LinearMap.ker (P.mkQ.comp f) ≤ LinearMap.ker t := by
        intro v hv
        apply h
        change f v ∈ LinearMap.ker P.mkQ at hv
        rwa [P.ker_mkQ] at hv
      obtain ⟨T, ht⟩ := factorDual _ _ hk
      refine ⟨T.comp P.mkQ, (P.mem_dualAnnihilator _).mpr ?_, LinearMap.ext ht⟩
      intro z hz
      have hz' : P.mkQ z = 0 := by
        rw [← LinearMap.mem_ker, P.ker_mkQ]
        exact hz
      rw [LinearMap.comp_apply, hz', map_zero]
  have ha : Antitone A := by
    intro i j hij t ht
    exact (char _ _ _).mpr fun v hv => (char _ _ _).mp ht v (hm hij hv)
  have he : (⨅ j, A j) = B := by
    ext t
    rw [Submodule.mem_iInf]
    constructor
    · intro ht
      apply (char N _ _).mpr
      intro v hv
      obtain ⟨j, hj⟩ := (memN _).mp hv
      exact (char _ _ _).mp (ht j) v hj
    · intro ht j
      exact (char _ _ _).mpr fun v hv =>
        (char N _ _).mp ht v ((memN _).mpr ⟨j, hv⟩)
  refine ⟨he, ?_⟩
  letI fin (j : ℕ) : FiniteDimensional ℂ (A j) := by
    have hle : A j ≤ R := by simpa [A, D, R] using ha (Nat.zero_le j)
    exact FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)
  let rank := fun j => Module.finrank ℂ (A j)
  have hex : ∃ n, ∃ j, rank j = n := ⟨_, 0, rfl⟩
  obtain ⟨J, hJ⟩ := Nat.find_spec hex
  have stable (j : ℕ) (hj : J ≤ j) : A j = A J := by
    apply Submodule.eq_of_le_of_finrank_le (ha hj)
    change rank J ≤ rank j
    rw [hJ]
    exact Nat.find_min' hex ⟨j, rfl⟩
  have eqB : A J = B := by
    rw [← he]
    refine le_antisymm (le_iInf fun j => ?_) (iInf_le A J)
    exact (stable (max J j) (le_max_left _ _)).ge.trans (ha (le_max_right _ _))
  refine ⟨⟨J, fun j hj => (stable j hj).trans eqB⟩, ?_⟩
  intro k
  let a := k.toNat + J
  let j := ((a : ℤ) - k).toNat
  have hj : J ≤ j := by dsimp [j, a]; omega
  have hk : k - (a : ℤ) = -(j : ℤ) := by dsimp [j, a]; omega
  have shift (m : ℤ) (v : V) : q a v ∈ C m ↔ q 0 v ∈ C (m - a) := by
    rw [hq a, ← hd a m]
    constructor
    · rintro ⟨z, hz, heq⟩
      exact (d a).injective (show d a z = d a (q 0 v) from heq) ▸ hz
    · exact fun hv => ⟨_, hv, rfl⟩
  refine ⟨a, ?_⟩
  ext t
  rw [char, char]
  constructor
  · intro ht v hv
    have ht' : t ∈ A j := by
      apply (char (D j) (q 0) t).mpr
      intro w hw
      apply ht
      rw [shift, hk]
      exact hw
    rw [stable j hj, eqB] at ht'
    obtain ⟨i, hi⟩ := (memN _).mp hv
    apply (char N (q 0) t).mp ht' v
    apply (memN _).mpr
    refine ⟨i + a, ?_⟩
    change q 0 v ∈ C (-((i + a : ℕ) : ℤ))
    rw [show -((i + a : ℕ) : ℤ) = -(i : ℤ) - a by omega]
    exact (shift (-(i : ℤ)) v).mp hi
  · intro ht v hv
    exact ht v ((memN _).mpr ⟨(-k).toNat, hc (show -(((-k).toNat : ℕ) : ℤ) ≤ k by omega) hv⟩)
