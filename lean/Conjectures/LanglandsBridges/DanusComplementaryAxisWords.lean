import Mathlib.LinearAlgebra.Prod

theorem Conjectures.LanglandsBridges.DanusComplementaryAxisWords : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      (L B : Module.End k V) (c : k), c ≠ 0 → L * B = 0 → B * L = 0 →
      (2 : k) • L + B = c • 1 →
      let P := (2/c) • L
      let Q := c⁻¹ • B
      IsCompl (LinearMap.range L) (LinearMap.range B) ∧
        P*P = P ∧ Q*Q = Q ∧
        ∃ e : V ≃ₗ[k] (LinearMap.range L × LinearMap.range B),
          ∀ v, (e v).1.val = P v ∧ (e v).2.val = Q v) := by
  intro k V _ _ _ _ L B c hc hLB hBL hsum
  let P : Module.End k V := (2 / c) • L
  let Q : Module.End k V := c⁻¹ • B
  have hsum_one : P + Q = 1 := by
    calc
      P + Q = c⁻¹ • ((2 : k) • L + B) := by
        simp only [P, Q, smul_add, smul_smul, div_eq_mul_inv, mul_comm (2 : k) c⁻¹]
      _ = 1 := by rw [hsum, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hsplit (v : V) : P v + Q v = v := LinearMap.congr_fun hsum_one v
  have hP_mem (v : V) : P v ∈ LinearMap.range L := by
    change (2 / c) • L v ∈ LinearMap.range L
    exact (LinearMap.range L).smul_mem _ (LinearMap.mem_range_self L v)
  have hQ_mem (v : V) : Q v ∈ LinearMap.range B := by
    change c⁻¹ • B v ∈ LinearMap.range B
    exact (LinearMap.range B).smul_mem _ (LinearMap.mem_range_self B v)
  have hPB {v : V} (hv : v ∈ LinearMap.range B) : P v = 0 := by
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
    have hw : L (B w) = 0 := LinearMap.congr_fun hLB w
    change (2 / c) • L (B w) = 0
    rw [hw, smul_zero]
  have hQL {v : V} (hv : v ∈ LinearMap.range L) : Q v = 0 := by
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
    have hw : B (L w) = 0 := LinearMap.congr_fun hBL w
    change c⁻¹ • B (L w) = 0
    rw [hw, smul_zero]
  have hPL {v : V} (hv : v ∈ LinearMap.range L) : P v = v := by
    simpa only [hQL hv, add_zero] using hsplit v
  have hQB {v : V} (hv : v ∈ LinearMap.range B) : Q v = v := by
    simpa only [hPB hv, zero_add] using hsplit v
  have hcompl : IsCompl (LinearMap.range L) (LinearMap.range B) := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
    · intro v hvL hvB
      exact (hPL hvL).symm.trans (hPB hvB)
    · apply Submodule.eq_top_iff'.mpr
      intro v
      rw [← hsplit v]
      exact Submodule.add_mem_sup (hP_mem v) (hQ_mem v)
  have hPP : P * P = P := by
    apply LinearMap.ext
    intro v
    change P (P v) = P v
    exact hPL (hP_mem v)
  have hQQ : Q * Q = Q := by
    apply LinearMap.ext
    intro v
    change Q (Q v) = Q v
    exact hQB (hQ_mem v)
  let f : V →ₗ[k] (LinearMap.range L × LinearMap.range B) :=
    (LinearMap.codRestrict (LinearMap.range L) P hP_mem).prod
      (LinearMap.codRestrict (LinearMap.range B) Q hQ_mem)
  let e : V ≃ₗ[k] (LinearMap.range L × LinearMap.range B) :=
    { __ := f
      invFun := fun x => x.1.val + x.2.val
      left_inv := hsplit
      right_inv := by
        intro x
        apply Prod.ext
        · apply Subtype.ext
          change P (x.1.val + x.2.val) = x.1.val
          rw [map_add, hPL x.1.property, hPB x.2.property, add_zero]
        · apply Subtype.ext
          change Q (x.1.val + x.2.val) = x.2.val
          rw [map_add, hQL x.1.property, hQB x.2.property, zero_add] }
  exact ⟨hcompl, hPP, hQQ, e, fun v => ⟨rfl, rfl⟩⟩
