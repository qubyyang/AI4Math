import Mathlib

open scoped BigOperators

theorem Conjectures.LanglandsBridges.PrincipalSectorAtLevel : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (V : Type) [AddCommGroup V] [Module k V]
      (Y : Type) [CommGroup Y] [Fintype Y] (I : Type) [MulAction Y I]
      (σ : I) (T : Y →* Module.End k V) (P : I → Module.End k V) (L : Submodule k V),
      (∀ (i : I) (x : V), P i (P i x) = P i x) →
      (∀ (i j : I), i ≠ j → ∀ x : V, P i (P j x) = 0) →
      (∀ (y : Y) (i : I) (x : V), T y (P i x) = P (y • i) (T y x)) →
      (∀ (y : Y) (x : V), x ∈ L → T y x ∈ L) →
      (∀ (i : I) (x : V), x ∈ L → P i x ∈ L) →
      let A : V → V := fun x => (Fintype.card Y : k)⁻¹ • (∑ y : Y, T y x)
      let W : Submodule k V := ⨆ y : Y, LinearMap.range (P (y • σ))
      let S : Set V := {x | x ∈ L ∧ P σ x = x ∧ ∀ y : Y, y • σ = σ → T y x = x}
      let D : Set V := {z | z ∈ L ∧ ∃ w ∈ W, A w = z}
      let m : ℕ := Nat.card {y : Y // y • σ = σ}
      let B : V → V := fun z => ((Fintype.card Y : k) / (m : k)) • P σ z
      Set.MapsTo A S D ∧ Set.MapsTo B D S ∧
        (∀ x ∈ S, B (A x) = x) ∧ (∀ z ∈ D, A (B z) = z)) := by
  classical
  intro k _ _ V _ _ Y _ _ I _ σ T P L hidem horth hcov hTL hPL A W S D m B
  let n : k := Fintype.card Y
  let F : Finset Y := Finset.univ.filter (fun y : Y => y • σ = σ)
  have hcard : F.card = m := by
    change F.card = Nat.card {y : Y // y • σ = σ}
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun y : Y => y • σ = σ)).symm
  have hn : n ≠ 0 := by
    change (Fintype.card Y : k) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Y ≠ 0)
  have hm : (m : k) ≠ 0 := by
    have hpos : 0 < F.card :=
      Finset.card_pos.mpr ⟨1, by simp [F]⟩
    rw [hcard] at hpos
    exact_mod_cast (Nat.ne_of_gt hpos)
  let c : k := (n / (m : k)) * n⁻¹
  have hc : c * (m : k) = 1 := by
    dsimp only [c]
    field_simp [hn, hm] <;> ring
  let a : Module.End k V := n⁻¹ • (∑ y : Y, T y)
  let b : Module.End k V := (n / (m : k)) • P σ
  have ha (x : V) : a x = A x := by
    change (n⁻¹ • (∑ y : Y, T y) : Module.End k V) x =
      n⁻¹ • (∑ y : Y, T y x)
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  have hb (x : V) : b x = B x := rfl
  have hmul (y t : Y) (x : V) : T (y * t) x = T y (T t x) := by
    change T (y * t) x = (T y * T t) x
    rw [map_mul]
  have hone (x : V) : T 1 x = x := by
    change T 1 x = (1 : Module.End k V) x
    rw [map_one]
  have hright (y : Y) (x : V) : a (T y x) = a x := by
    simp only [ha]
    change n⁻¹ • (∑ t : Y, T t (T y x)) = n⁻¹ • (∑ t : Y, T t x)
    simp only [← hmul]
    exact congrArg (fun v : V => n⁻¹ • v)
      (Equiv.sum_comp (Equiv.mulRight y) (fun t : Y => T t x))
  have hleft (y : Y) (x : V) : T y (a x) = a x := by
    simp only [ha]
    change T y (n⁻¹ • (∑ t : Y, T t x)) = n⁻¹ • (∑ t : Y, T t x)
    simp only [map_smul, map_sum, ← hmul]
    exact congrArg (fun v : V => n⁻¹ • v)
      (Equiv.sum_comp (Equiv.mulLeft y) (fun t : Y => T t x))
  have hproj (x : V) (hx : P σ x = x) :
      P σ (a x) = n⁻¹ • (∑ y ∈ F, T y x) := by
    rw [ha]
    change P σ (n⁻¹ • (∑ y : Y, T y x)) = _
    rw [map_smul, map_sum]
    apply congrArg (fun v : V => n⁻¹ • v)
    dsimp only [F]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    have hcomponent : T y x = P (y • σ) (T y x) := by
      simpa only [hx] using hcov y σ x
    by_cases hy : y • σ = σ
    · simpa [hy] using hcomponent.symm
    · calc
        P σ (T y x) = P σ (P (y • σ) (T y x)) := congrArg (P σ) hcomponent
        _ = 0 := horth _ _ (Ne.symm hy) _
        _ = _ := by simp [hy]
  have hba (x : V) (hx : P σ x = x) : b (a x) = c • (∑ y ∈ F, T y x) := by
    change (n / (m : k)) • P σ (a x) = _
    rw [hproj x hx, smul_smul]
  have hconst (v : V) : (∑ _y ∈ F, v) = (m : k) • v := by
    rw [Finset.sum_const, hcard, Nat.cast_smul_eq_nsmul k]
  have habPrincipal (x : V) (hx : P σ x = x) : a (b (a x)) = a x := by
    rw [hba x hx, map_smul, map_sum]
    calc
      c • (∑ y ∈ F, a (T y x)) = c • (∑ _y ∈ F, a x) := by
        simp only [hright]
      _ = a x := by rw [hconst, smul_smul, hc, one_smul]
  have hab (w : V) (hw : w ∈ W) : a (b (a w)) = a w := by
    refine Submodule.iSup_induction (fun y : Y => LinearMap.range (P (y • σ)))
      (motive := fun v => a (b (a v)) = a v) hw ?_ ?_ ?_
    · intro y v hv
      rcases hv with ⟨u, rfl⟩
      let x := P σ (T y⁻¹ u)
      have hx : P σ x = x := hidem σ (T y⁻¹ u)
      have hyx : T y x = P (y • σ) u := by
        change T y (P σ (T y⁻¹ u)) = _
        rw [hcov, ← hmul, mul_inv_cancel, hone]
      rw [← hyx, hright]
      exact habPrincipal x hx
    · simp
    · intro x y hx hy
      simp only [map_add, hx, hy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨hxL, hxP, _⟩
    refine ⟨L.smul_mem _ (L.sum_mem fun y _ => hTL y x hxL), x, ?_, rfl⟩
    have hxR : x ∈ LinearMap.range (P ((1 : Y) • σ)) := by
      rw [one_smul]
      exact ⟨x, hxP⟩
    exact Submodule.mem_iSup_of_mem (1 : Y) hxR
  · intro z hz
    rcases hz with ⟨hzL, w, _hw, hwz⟩
    have hzfixed (y : Y) : T y z = z := by
      simpa only [ha, hwz] using hleft y w
    refine ⟨L.smul_mem _ (hPL σ z hzL), ?_, ?_⟩
    · change P σ ((n / (m : k)) • P σ z) = (n / (m : k)) • P σ z
      rw [map_smul, hidem]
    · intro y hy
      change T y ((n / (m : k)) • P σ z) = (n / (m : k)) • P σ z
      rw [map_smul, hcov, hy, hzfixed y]
  · intro x hx
    rcases hx with ⟨_, hxP, hxfixed⟩
    have h : b (a x) = x := by
      rw [hba x hxP]
      calc
        c • (∑ y ∈ F, T y x) = c • (∑ _y ∈ F, x) := by
          apply congrArg (fun v : V => c • v)
          apply Finset.sum_congr rfl
          intro y hy
          exact hxfixed y (Finset.mem_filter.mp hy).2
        _ = x := by rw [hconst, smul_smul, hc, one_smul]
    simpa only [ha, hb] using h
  · intro z hz
    rcases hz with ⟨_, w, hw, hwz⟩
    simpa only [ha, hb, hwz] using hab w hw
