import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-- The double-commutator trace step used to prepare compatible triples in
Volume II, V5, line 106 of *Function-Field Ramanujan and Reciprocity*.
The proof uses cyclicity of trace between consecutive images of powers of `N`. -/
theorem Conjectures.GeneralizedRamanujan.NilpotentDoubleTrace : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (N Y : Module.End ℂ V), IsNilpotent N → N * (N * Y - Y * N) = (N * Y - Y * N) * N → LinearMap.trace ℂ V (N * Y) = 0) := by
  classical
  intro V _ _ _ N Y hn h
  let A : Module.End ℂ V := N * Y
  let C : Module.End ℂ V := N * Y - Y * N
  have hcomm : N * C = C * N := h
  have hB : Y * N = A - C := by
    dsimp [A, C]
    abel
  have hstep : A * N + C * N = N * A := by
    rw [← hcomm]
    simp only [A, C, mul_sub, mul_assoc]
    abel
  have hp (i : ℕ) : C * N ^ i = N ^ i * C :=
    (show Commute C N from hcomm.symm).pow_right i
  have hmove (i : ℕ) : (A + (i : ℂ) • C) * N ^ i = N ^ (i + 1) * Y := by
    induction i with
    | zero => simp [A]
    | succ i ih =>
      have he : (A + ((i + 1 : ℕ) : ℂ) • C) * N = N * (A + (i : ℂ) • C) := by
        simp only [Nat.cast_succ, add_smul, one_smul, add_mul, mul_add,
          smul_mul_assoc, mul_smul_comm, hcomm]
        rw [← hstep]
        abel
      calc
        _ = ((A + ((i + 1 : ℕ) : ℂ) • C) * N) * N ^ i := by
          rw [pow_succ', mul_assoc]
        _ = N * ((A + (i : ℂ) • C) * N ^ i) := by rw [he, mul_assoc]
        _ = _ := by rw [ih, ← mul_assoc, ← pow_succ']
  have hback (i : ℕ) : Y * N ^ (i + 1) = N ^ i * (A - ((i + 1 : ℕ) : ℂ) • C) := by
    have he : A * N ^ i + (i : ℂ) • (N ^ i * C) = N ^ i * A := by
      simpa only [add_mul, smul_mul_assoc, hp, pow_succ, mul_assoc, A] using hmove i
    rw [pow_succ', ← mul_assoc, hB, sub_mul, mul_sub, mul_smul_comm, hp, ← he,
      Nat.cast_succ, add_smul, one_smul]
    abel
  let P (i : ℕ) : Submodule ℂ V := LinearMap.range (N ^ i)
  have hP (i : ℕ) : P (i + 1) ≤ P i := by
    intro x hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr ⟨N v, by simp only [pow_succ, Module.End.mul_apply]⟩
  have hN (i : ℕ) : ∀ x ∈ P i, N x ∈ P (i + 1) := by
    intro x hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr ⟨v, by simp only [pow_succ', Module.End.mul_apply]⟩
  have hY (i : ℕ) : ∀ x ∈ P (i + 1), Y x ∈ P i := by
    intro x hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    refine LinearMap.mem_range.mpr ⟨(A - ((i + 1 : ℕ) : ℂ) • C) v, ?_⟩
    exact (congrArg (fun f : Module.End ℂ V => f v) (hback i)).symm
  have hT (i : ℕ) : ∀ x ∈ P i, (A + (i : ℂ) • C) x ∈ P (i + 1) := by
    intro x hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr
      ⟨Y v, (congrArg (fun f : Module.End ℂ V => f v) (hmove i)).symm⟩
  have hC (i : ℕ) : ∀ x ∈ P i, C x ∈ P i := by
    intro x hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr
      ⟨C v, (congrArg (fun f : Module.End ℂ V => f v) (hp i)).symm⟩
  have hA (i : ℕ) : ∀ x ∈ P i, A x ∈ P i := by
    intro x hx
    have hm := (P i).sub_mem (hP i (hT i x hx)) ((P i).smul_mem (i : ℂ) (hC i x hx))
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, add_sub_cancel_right] using hm
  let Ar (i : ℕ) : Module.End ℂ (P i) := A.restrict (hA i)
  let Cr (i : ℕ) : Module.End ℂ (P i) := C.restrict (hC i)
  let a (i : ℕ) : ℂ := LinearMap.trace ℂ (P i) (Ar i)
  let c (i : ℕ) : ℂ := LinearMap.trace ℂ (P i) (Cr i)
  have htrace₁ (i : ℕ) : a i - c i = a (i + 1) := by
    let f : P i →ₗ[ℂ] P (i + 1) := N.restrict (hN i)
    let g : P (i + 1) →ₗ[ℂ] P i := Y.restrict (hY i)
    have hg : g.comp f = Ar i - Cr i := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (Y * N) (x : V) = (A - C) (x : V)
      rw [hB]
    have hf : f.comp g = Ar (i + 1) := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rfl
    have ht := LinearMap.trace_comp_comm' f g
    rw [hg, hf, map_sub] at ht
    exact ht
  have htrace₂ (i : ℕ) : a i + (i : ℂ) * c i = a (i + 1) + (i : ℂ) * c (i + 1) := by
    let f : P i →ₗ[ℂ] P (i + 1) := (A + (i : ℂ) • C).restrict (hT i)
    let g : P (i + 1) →ₗ[ℂ] P i := Submodule.inclusion (hP i)
    have hg : g.comp f = Ar i + (i : ℂ) • Cr i := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rfl
    have hf : f.comp g = Ar (i + 1) + (i : ℂ) • Cr (i + 1) := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rfl
    have ht := LinearMap.trace_comp_comm' f g
    rw [hg, hf] at ht
    simpa only [map_add, map_smul, smul_eq_mul, a, c] using ht
  obtain ⟨k, hk⟩ := hn
  have hbase : a k = 0 ∧ c k = 0 := by
    have hbot : P k = ⊥ := by
      change LinearMap.range (N ^ k) = ⊥
      rw [hk, LinearMap.range_zero]
    letI : Subsingleton (P k) := Submodule.subsingleton_iff_eq_bot.mpr hbot
    change LinearMap.trace ℂ (P k) (Ar k) = 0 ∧ LinearMap.trace ℂ (P k) (Cr k) = 0
    rw [show Ar k = 0 from Subsingleton.elim _ _, show Cr k = 0 from Subsingleton.elim _ _, map_zero]
    exact ⟨rfl, rfl⟩
  have hzero : a 0 = 0 ∧ c 0 = 0 := by
    refine Nat.decreasingInduction (motive := fun i _ => a i = 0 ∧ c i = 0)
      (fun i _ hi => ?_) hbase (Nat.zero_le k)
    obtain ⟨ha, hc⟩ := hi
    have he₁ := htrace₁ i
    have he₂ := htrace₂ i
    rw [ha] at he₁
    rw [ha, hc] at he₂
    have hz : ((i : ℂ) + 1) * c i = 0 := by
      linear_combination he₂ - he₁
    have hne : (i : ℂ) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hc' : c i = 0 := (mul_eq_zero.mp hz).resolve_left hne
    exact ⟨by simpa only [hc', sub_zero] using he₁, hc'⟩
  let f : V →ₗ[ℂ] P 0 := A.codRestrict (P 0) (fun x => by
    exact LinearMap.mem_range.mpr ⟨A x, by simp [Module.End.one_apply]⟩)
  have ht := LinearMap.trace_comp_comm' f (P 0).subtype
  change LinearMap.trace ℂ V A = a 0 at ht
  exact ht.trans hzero.1
