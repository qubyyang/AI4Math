import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.Field

open scoped Matrix

theorem Conjectures.LanglandsBridges.CommonMinorSpecialization : (by
  classical
  exact
    ∀ (R K L : Type) [CommRing R] [IsDomain R] [Field K] [Field L]
      [Algebra R L] [IsFractionRing R L] (I X : Type) (m : ℕ)
      (A : I → Fin m → R) (b : I → R) (ev : X → R →+* K) (x₀ : X),
      let solves : {F : Type} → [Field F] → (R →+* F) → (Fin m → F) → Prop :=
        fun {_} [_] φ u => ∀ i : I, (∑ j : Fin m, φ (A i j) * u j) = φ (b i)
      (∀ r : R, (∀ x : X, ev x r = 0) → r = 0) →
      (∀ x : X, ∃ u : Fin m → K, solves (ev x) u) →
      (∃! u : Fin m → K, solves (ev x₀) u) →
      ∃ (ρ : Fin m → I) (p : R) (y : Fin m → R),
        p = (Matrix.of (fun i j : Fin m => A (ρ i) j)).det ∧
        ev x₀ p ≠ 0 ∧
        (∀ i : I, (∑ j : Fin m, A i j * y j) = p * b i) ∧
        (∀ (φ : R →+* K) (u : Fin m → K), solves φ u →
          ∀ j : Fin m, φ (y j) = φ p * u j) ∧
        (∀ v : Fin m → L, (solves (algebraMap R L) v ↔
          v = fun j => algebraMap R L (y j) / algebraMap R L p))) := by
  classical
  intro R K L _ _ _ _ _ _ I X m A b ev x₀ solves hd hs hu
  let V := Fin m → K
  let row (i : I) : Module.Dual K V :=
    { toFun := fun w => ∑ j : Fin m, ev x₀ (A i j) * w j
      map_add' := by
        intro v w
        change (∑ j : Fin m, ev x₀ (A i j) * (v j + w j)) =
          (∑ j : Fin m, ev x₀ (A i j) * v j) + ∑ j : Fin m, ev x₀ (A i j) * w j
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c w
        change (∑ j : Fin m, ev x₀ (A i j) * (c * w j)) =
          c * ∑ j : Fin m, ev x₀ (A i j) * w j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _ }
  obtain ⟨u₀, hu₀, hunique⟩ := hu
  have hkernel (w : V) (hw : ∀ i, row i w = 0) : w = 0 := by
    have hadd : solves (ev x₀) (u₀ + w) := by
      intro i
      change (∑ j : Fin m, ev x₀ (A i j) * (u₀ j + w j)) = ev x₀ (b i)
      have hi : (∑ j : Fin m, ev x₀ (A i j) * w j) = 0 := hw i
      have hui : (∑ j : Fin m, ev x₀ (A i j) * u₀ j) = ev x₀ (b i) := hu₀ i
      simp only [mul_add, Finset.sum_add_distrib, hi, hui, add_zero]
    have heq : u₀ + w = u₀ := hunique _ hadd
    funext j
    have hj : u₀ j + w j = u₀ j := congrFun heq j
    exact add_left_cancel (hj.trans (add_zero (u₀ j)).symm)
  have vanish {J : Type} (f : J → Module.Dual K V) (w : V)
      (hw : ∀ j, f j w = 0) :
      w ∈ (Submodule.span K (Set.range f)).dualCoannihilator := by
    have hle : Submodule.span K (Set.range f) ≤
        LinearMap.ker (Module.Dual.eval K V w) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact LinearMap.mem_ker.mpr (hw j)
    exact (Submodule.mem_dualCoannihilator w).mpr fun g hg =>
      LinearMap.mem_ker.mp (hle hg)
  let W := Submodule.span K (Set.range row)
  have hbot : W.dualCoannihilator = ⊥ := by
    apply le_antisymm _ bot_le
    intro w hw
    apply (Submodule.mem_bot (R := K) (x := w)).mpr
    exact hkernel w fun i =>
      (Submodule.mem_dualCoannihilator w).mp hw (row i)
        (Submodule.subset_span (Set.mem_range_self i))
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [hbot, finrank_bot, add_zero] at hdim
  have hcard : Module.finrank K W = m := by
    rw [hdim]
    simp [V]
  have hrows := Submodule.exists_fun_fin_finrank_span_eq K (Set.range row)
  change ∃ f : Fin (Module.finrank K W) → Module.Dual K V,
    (∀ i, f i ∈ Set.range row) ∧
      Submodule.span K (Set.range f) = W ∧ LinearIndependent K f at hrows
  rw [hcard] at hrows
  obtain ⟨f, hf, hspan, _⟩ := hrows
  choose ρ hρ using hf
  let M : Matrix (Fin m) (Fin m) R := Matrix.of (fun i j => A (ρ i) j)
  let c : Fin m → R := fun i => b (ρ i)
  let p := M.det
  let y := M.adjugate *ᵥ c
  have hp : ev x₀ p ≠ 0 := by
    change ev x₀ M.det ≠ 0
    rw [RingHom.map_det]
    intro hz
    obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    apply hw
    have hw' := vanish f w (fun i => by
      rw [← hρ i]
      exact congrFun hMw i)
    rw [hspan, hbot] at hw'
    exact (Submodule.mem_bot (R := K) (x := w)).mp hw'
  have cleared {F : Type} [Field F] (φ : R →+* F) (u : Fin m → F)
      (hu' : solves φ u) (j : Fin m) : φ (y j) = φ p * u j := by
    have hMu : φ.mapMatrix M *ᵥ u = φ ∘ c := by
      funext i
      exact hu' (ρ i)
    change φ ((M.adjugate *ᵥ c) j) = φ M.det * u j
    rw [RingHom.map_mulVec]
    change (φ.mapMatrix M.adjugate *ᵥ (φ ∘ c)) j = φ M.det * u j
    rw [RingHom.map_adjugate, ← hMu, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec, RingHom.map_det] <;> rfl
  have hall (i : I) : (∑ j : Fin m, A i j * y j) = p * b i := by
    apply sub_eq_zero.mp
    apply hd
    intro x
    obtain ⟨u, hu'⟩ := hs x
    rw [map_sub, map_mul, sub_eq_zero]
    simp only [map_sum, map_mul, cleared (ev x) u hu']
    have heq : (∑ j : Fin m, ev x (A i j) * u j) = ev x (b i) := hu' i
    rw [← heq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  have hpL : algebraMap R L p ≠ 0 := by
    intro h
    exact hp (by rw [IsFractionRing.to_map_eq_zero_iff.mp h, map_zero])
  refine ⟨ρ, p, y, rfl, hp, hall, fun φ u hu' j => cleared φ u hu' j, ?_⟩
  intro v
  constructor
  · intro hv
    funext j
    apply (eq_div_iff hpL).mpr
    rw [mul_comm]
    exact (cleared (algebraMap R L) v hv j).symm
  · rintro rfl i
    change (∑ j : Fin m, algebraMap R L (A i j) *
      (algebraMap R L (y j) / algebraMap R L p)) = algebraMap R L (b i)
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    apply (div_eq_iff hpL).mpr
    have h := congrArg (algebraMap R L) (hall i)
    simpa only [map_sum, map_mul, mul_comm (algebraMap R L p)] using h
