import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

theorem Conjectures.LanglandsBridges.UniformCyclicCharacterTest : (by
  classical
  exact
    ∀ (k B E : Type) [Field k] [CommRing B] [Algebra k B]
      [AddCommGroup E] [Module k E] [FiniteDimensional k E]
      (T : B →ₐ[k] Module.End k E) (χ : B →ₐ[k] k),
      ∃ p : B, χ p = 1 ∧
        ∀ v : E,
          (T p v ≠ 0 ↔ (∀ b : B, T b v = 0 → χ b = 0)) ∧
          (T p v ≠ 0 ↔
            ∃ c : B, T c v ≠ 0 ∧ ∀ b : B, T b (T c v) = χ b • T c v)) := by
  classical
  intro k B E hk hB hAlg hE hMod hFin T χ
  have selectMin (P : B → Prop) (d : B → ℕ) (h : ∃ b, P b) :
      ∃ p, P p ∧ ∀ b, P b → d p ≤ d b := by
    obtain ⟨b, hb⟩ := h
    have hex : ∃ n : ℕ, ∃ a : B, P a ∧ d a = n :=
      ⟨d b, b, hb, rfl⟩
    obtain ⟨p, hp, heq⟩ := Nat.find_spec hex
    refine ⟨p, hp, fun a ha => ?_⟩
    rw [heq]
    exact Nat.find_min' hex ⟨a, ha, rfl⟩
  have actMul (a b : B) (x : E) : T (a * b) x = T a (T b x) := by
    rw [map_mul, Module.End.mul_apply]
  have actComm (a b : B) (x : E) : T a (T b x) = T b (T a x) := by
    rw [← actMul, mul_comm a b, actMul]
  have actOne (x : E) : T 1 x = x := by
    rw [map_one, Module.End.one_apply]
  obtain ⟨p, hp, hpmin⟩ :=
    selectMin (fun b => χ b = 1) (fun b => Module.finrank k (LinearMap.range (T b)))
      ⟨1, map_one χ⟩
  let W : Submodule k E := LinearMap.range (T p)
  have stable (a : B) (x : E) (hx : x ∈ W) : T a x ∈ W := by
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr ⟨T a y, actComm p a y⟩
  have nonzero (a : B) (ha : χ a = 1) (x : E) (hx : x ∈ W) (hx0 : x ≠ 0) :
      T a x ≠ 0 := by
    have heq : LinearMap.range (T (a * p)) = W := by
      apply Submodule.eq_of_le_of_finrank_le
      · intro y hy
        obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
        rw [actMul]
        exact stable a _ (LinearMap.mem_range_self (T p) z)
      · exact hpmin (a * p) (by simp [map_mul, ha, hp])
    have hsurj : Set.SurjOn (T a) (W : Set E) (W : Set E) := by
      intro y hy
      have hy' : y ∈ LinearMap.range (T (a * p)) := by rwa [heq]
      obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hy'
      exact ⟨T p z, LinearMap.mem_range_self (T p) z, (actMul a p z).symm.trans hz⟩
    have hinj := (LinearMap.injOn_iff_surjOn (stable a)).mpr hsurj
    intro hz
    exact hx0 (hinj hx W.zero_mem (hz.trans (map_zero (T a)).symm))
  refine ⟨p, hp, fun v => ⟨?_, ?_⟩⟩
  · constructor
    · intro hv b hb
      by_contra hχ
      let a : B := algebraMap k B (χ b)⁻¹ * b
      have ha : χ a = 1 := by
        change χ (algebraMap k B (χ b)⁻¹ * b) = 1
        rw [map_mul, χ.commutes, Algebra.algebraMap_self_apply, inv_mul_cancel₀ hχ]
      apply nonzero a ha (T p v) (LinearMap.mem_range_self (T p) v) hv
      rw [actComm a p, show T a v = 0 by rw [actMul, hb, map_zero], map_zero]
    · intro h hz
      exact one_ne_zero (hp.symm.trans (h p hz))
  · constructor
    · intro hv
      let w : E := T p v
      let orbitMap (x : E) : B →ₗ[k] E := (LinearMap.applyₗ (R := k) x).comp T.toLinearMap
      let orbit (x : E) : Submodule k E := LinearMap.range (orbitMap x)
      have memOrbit (x y : E) : y ∈ orbit x ↔ ∃ a : B, T a x = y :=
        LinearMap.mem_range
      obtain ⟨c, hc, hcmin⟩ :=
        selectMin (fun d => T d w ≠ 0) (fun d => Module.finrank k (orbit (T d w)))
          ⟨1, by rw [actOne]; exact hv⟩
      have hxW : T c w ∈ W := stable c w (LinearMap.mem_range_self (T p) v)
      refine ⟨c * p, ?_, ?_⟩
      · rw [actMul]
        exact hc
      · intro b
        rw [actMul]
        let x : E := T c w
        change T b x = χ b • x
        let a : B := b - algebraMap k B (χ b)
        have ha : χ a = 0 := by
          change χ (b - algebraMap k B (χ b)) = 0
          rw [map_sub, χ.commutes, Algebra.algebraMap_self_apply, sub_self]
        have haz : T a x = 0 := by
          by_contra hne
          have horbit : orbit (T a x) = orbit x := by
            apply Submodule.eq_of_le_of_finrank_le
            · intro y hy
              obtain ⟨d, hd⟩ := (memOrbit _ _).mp hy
              exact (memOrbit _ _).mpr ⟨d * a, (actMul d a x).trans hd⟩
            · have hprod : T (a * c) w ≠ 0 := by
                rw [actMul]
                exact hne
              have hdim := hcmin (a * c) hprod
              rw [actMul] at hdim
              exact hdim
          have hmem : x ∈ orbit x := (memOrbit _ _).mpr ⟨1, actOne x⟩
          rw [← horbit] at hmem
          obtain ⟨d, hd⟩ := (memOrbit _ _).mp hmem
          have htest : χ (1 - d * a) = 1 := by simp [map_sub, map_mul, ha]
          apply nonzero (1 - d * a) htest x hxW hc
          rw [map_sub, LinearMap.sub_apply, actOne, actMul, hd, sub_self]
        change T (b - algebraMap k B (χ b)) x = 0 at haz
        rw [map_sub, LinearMap.sub_apply, T.commutes, Module.algebraMap_end_apply] at haz
        exact sub_eq_zero.mp haz
    · rintro ⟨c, hc, heig⟩ hz
      apply hc
      calc
        T c v = T p (T c v) := by rw [heig p, hp, one_smul]
        _ = T c (T p v) := actComm p c v
        _ = 0 := by rw [hz, map_zero]
