import Mathlib.LinearAlgebra.FiniteDimensional.Basic

theorem Conjectures.LanglandsBridges.DanusDivisorDefectFiltration : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (F : ℕ → Submodule k V) (n : ℕ)
      (d : ℕ → ℤ → ℕ) (c : ℕ → ℤ),
      Monotone F → F 0 = ⊥ → F n = ⊤ →
      (∀ i < n, ∀ j, j ≠ c i → d i j + d i (j-1) = 0) →
      (∀ i < n, Module.finrank k (F (i+1) ⧸ (F i).comap (F (i+1)).subtype) ≠ 0 →
        ∃ j, d i j ≠ 0) → Subsingleton V) := by
  classical
  intro k V _ _ _ _ F n d c hmono hbottom htop hconc hdetect
  have hd : ∀ i < n, ∀ j, d i j = 0 := by
    intro i hi j
    by_cases hj : j = c i
    · have hnext : j + 1 ≠ c i := by
        rw [← hj]
        exact ne_of_gt (lt_add_of_pos_right j zero_lt_one)
      have hsum : d i (j + 1) + d i j = 0 := by
        simpa only [add_sub_cancel_right] using hconc i hi (j + 1) hnext
      exact Nat.eq_zero_of_add_eq_zero_left hsum
    · exact Nat.eq_zero_of_add_eq_zero_right (hconc i hi j hj)
  have hstep : ∀ i < n, F i = F (i + 1) := by
    intro i hi
    let S : Submodule k (F (i + 1)) := (F i).comap (F (i + 1)).subtype
    have hfin : Module.finrank k (F (i + 1) ⧸ S) = 0 := by
      by_contra hne
      obtain ⟨j, hj⟩ := hdetect i hi hne
      exact hj (hd i hi j)
    have hsub : Subsingleton (F (i + 1) ⧸ S) :=
      (Module.finrank_zero_iff (R := k) (M := F (i + 1) ⧸ S)).mp hfin
    refine le_antisymm (hmono (Nat.le_succ i)) ?_
    intro x hx
    let y : F (i + 1) := ⟨x, hx⟩
    have hy : (Submodule.Quotient.mk y : F (i + 1) ⧸ S) = 0 :=
      @Subsingleton.elim _ hsub _ _
    have hyS : y ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hy
    change x ∈ F i at hyS
    exact hyS
  have hbottomAll : ∀ i ≤ n, F i = ⊥ := by
    intro i
    induction i with
    | zero =>
        intro _
        exact hbottom
    | succ i ih =>
        intro hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact (hstep i hlt).symm.trans (ih (Nat.le_of_lt hlt))
  have htopBottom : (⊤ : Submodule k V) = ⊥ :=
    htop.symm.trans (hbottomAll n le_rfl)
  have hzero : ∀ x : V, x = 0 := by
    intro x
    have hx : x ∈ (⊤ : Submodule k V) := Submodule.mem_top
    rw [htopBottom] at hx
    exact (Submodule.mem_bot k).mp hx
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩
