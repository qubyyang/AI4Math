import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open scoped Quaternion
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.MegaC14C15

theorem Conjectures.Bsd.WavebMixHmatOnsetInnerInv : (∀ {ι κ : Type} [Finite ι] (A B : Conjectures.Bsd.SeedEcTower.HMat ι) (C : Conjectures.Bsd.SeedEcTower.HMat κ) (Q : Conjectures.Bsd.SeedEcTower.QMat ι κ) (s t : Set ι) (c : ℝ) (i j : ι), (i ∈ s → j ∈ s → Conjectures.Bsd.MegaC14C15.hmatOnSet s A i j = A i j) ∧ (i ∉ s → Conjectures.Bsd.MegaC14C15.hmatOnSet s A i j = 0) ∧ (j ∉ s → Conjectures.Bsd.MegaC14C15.hmatOnSet s A i j = 0) ∧ Conjectures.Bsd.MegaC14C15.hmatOnSet s (Conjectures.Bsd.MegaC14C15.hmatOnSet t A) = Conjectures.Bsd.MegaC14C15.hmatOnSet (s ∩ t) A ∧ Conjectures.Bsd.MegaC14C15.hmatOnSet Set.univ A = A ∧ Conjectures.Bsd.MegaC14C15.hmatOnSet (∅ : Set ι) A = 0 ∧ Conjectures.Bsd.MegaC14C15.hmatOnSet s 0 = 0 ∧ Conjectures.Bsd.MegaC14C15.hmatOnSet s (A + B) = Conjectures.Bsd.MegaC14C15.hmatOnSet s A + Conjectures.Bsd.MegaC14C15.hmatOnSet s B ∧ Conjectures.Bsd.MegaC14C15.hmatOnSet s (c • A) = c • Conjectures.Bsd.MegaC14C15.hmatOnSet s A ∧ Conjectures.Bsd.MegaC14C15.hmatInner A B = (A.mat * B.mat).tr ∧ Conjectures.Bsd.MegaC14C15.hmatInner (A + B) B = Conjectures.Bsd.MegaC14C15.hmatInner A B + Conjectures.Bsd.MegaC14C15.hmatInner B B ∧ Conjectures.Bsd.MegaC14C15.hmatInner A (A + B) = Conjectures.Bsd.MegaC14C15.hmatInner A A + Conjectures.Bsd.MegaC14C15.hmatInner A B ∧ Conjectures.Bsd.MegaC14C15.hmatInner 0 B = 0 ∧ Conjectures.Bsd.MegaC14C15.hmatInner A 0 = 0 ∧ (IsUnit A.mat → A.mat * (Conjectures.Bsd.MegaC14C15.hmatInv A).mat = 1 ∧ (Conjectures.Bsd.MegaC14C15.hmatInv A).mat * A.mat = 1) ∧ (¬ IsUnit A.mat → Conjectures.Bsd.MegaC14C15.hmatInv A = 0) ∧ Conjectures.Bsd.MegaC14C15.hmatSchur A Q C = C - (Conjectures.Bsd.MegaC14C15.hmatInv A).pull Q ∧ Conjectures.Bsd.MegaC14C15.hmatSchur A 0 C = C) := by
  classical
  intro ι κ _ A B C Q s t c i j
  have entry (u : Set ι) (D : HMat ι) (x y : ι) :
      hmatOnSet u D x y = (if x ∈ u ∧ y ∈ u then D x y else 0) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro hi hj
    simp [entry, hi, hj]
  · intro hi
    simp [entry, hi]
  · intro hj
    simp [entry, hj]
  · apply HMat.ext_apply
    intro x y
    by_cases hxs : x ∈ s <;> by_cases hys : y ∈ s <;>
      simp [entry, Set.mem_inter_iff, hxs, hys]
  · apply HMat.ext_apply
    intro x y
    simp [entry]
  · apply HMat.ext_apply
    intro x y
    change hmatOnSet (∅ : Set ι) A x y = (0 : ℍ)
    simp [entry]
  · apply HMat.ext_apply
    intro x y
    rw [entry]
    change (if x ∈ s ∧ y ∈ s then (0 : ℍ) else 0) = 0
    simp
  · apply HMat.ext_apply
    intro x y
    change hmatOnSet s (A + B) x y = hmatOnSet s A x y + hmatOnSet s B x y
    simp only [entry]
    change (if x ∈ s ∧ y ∈ s then A x y + B x y else 0) = _
    by_cases h : x ∈ s ∧ y ∈ s <;> simp [h]
  · apply HMat.ext_apply
    intro x y
    change hmatOnSet s (c • A) x y = c • hmatOnSet s A x y
    simp only [entry]
    change (if x ∈ s ∧ y ∈ s then c • A x y else 0) = _
    by_cases h : x ∈ s ∧ y ∈ s <;> simp [h]
  · simp only [hmatInner, HMat.mat_add, add_mul, QMat.tr_add]
  · simp only [hmatInner, HMat.mat_add, mul_add, QMat.tr_add]
  · simp only [hmatInner, HMat.mat_zero, QMat.zero_mul, QMat.tr_zero]
  · simp only [hmatInner, HMat.mat_zero, QMat.mul_zero, QMat.tr_zero]
  · intro h
    exact ⟨Ring.mul_inverse_cancel A.mat h, Ring.inverse_mul_cancel A.mat h⟩
  · intro h
    apply HMat.ext
    change Ring.inverse A.mat = 0
    exact Ring.inverse_non_unit A.mat h
  · have hp : (hmatInv A).pull (0 : QMat ι κ) = 0 := by
      apply HMat.ext
      rw [HMat.mat_pull, QMat.mul_zero, HMat.mat_zero]
    rw [hmatSchur, hp, sub_zero]
