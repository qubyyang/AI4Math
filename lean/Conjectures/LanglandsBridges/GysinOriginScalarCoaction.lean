import Mathlib

theorem Conjectures.LanglandsBridges.GysinOriginScalarCoaction : (by
  classical
  exact
    ∀ (k : Type) [Field k]
      (A U V W B : Type)
      [AddCommGroup A] [Module k A] [AddCommGroup U] [Module k U]
      [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      [AddCommGroup B] [Module k B]
      [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
      (P J : Type) [AddCommGroup P] [AddCommGroup J]
      (res : P →+ J) (L : P)
      (l : P →+ (A →ₗ[k] V)) (m : P →+ (U →ₗ[k] W))
      (t : P →+ (V →ₗ[k] B))
      (C C₂ O₀ O : Type)
      [AddCommGroup C] [Module k C] [AddCommGroup C₂] [Module k C₂]
      [AddCommGroup O₀] [Module k O₀] [AddCommGroup O] [Module k O]
      (a : J →+ (C →ₗ[k] C₂)) (b : J →+ (O₀ →ₗ[k] O))
      (i : C →ₗ[k] V) (i₂ : C₂ →ₗ[k] B)
      (j₀ : A →ₗ[k] O₀) (j : V →ₗ[k] O),
      (∀ M : P, (t M).comp i = i₂.comp (a (res M))) →
      (∀ M : P, j.comp (l M) = (b (res M)).comp j₀) →
      res L = 0 →
        let Z₀ := V × LinearMap.ker (m L)
        let Z₁ := W × LinearMap.ker (t L)
        let B₀ : Submodule k Z₀ :=
          LinearMap.range ((LinearMap.inl k V (LinearMap.ker (m L))).comp (l L))
        let B₁ : Submodule k Z₁ :=
          LinearMap.range ((LinearMap.inl k W (LinearMap.ker (t L))).comp (m L))
        let H₀ := Z₀ ⧸ B₀
        let H₁ := Z₁ ⧸ B₁
        let pull := fun x : Z₁ =>
          (x.1, (0 : LinearMap.ker (t L)), x.2)
        let splitKum := fun x : W × LinearMap.ker (t L) × LinearMap.ker (t L) =>
          (B₁.mkQ (x.1, x.2.1 + x.2.2), B₀.mkQ (x.2.2.val, 0))
        let R := (LinearMap.range (l L)).mkQ.comp (LinearMap.ker (t L)).subtype
        ∃! α : H₁ →ₗ[k] (H₁ × H₀),
          (∀ x : Z₁, α (B₁.mkQ x) = splitKum (pull x)) ∧
          (LinearMap.fst k H₁ H₀).comp α = LinearMap.id ∧
          (let D := (LinearMap.snd k H₁ H₀).comp α
           Module.finrank k (LinearMap.range (j.comp i)) ≤
             Module.finrank k (LinearMap.range R) ∧
           Module.finrank k (LinearMap.range R) =
             Module.finrank k (LinearMap.range D) ∧
           ∀ x : LinearMap.ker (t L), (R x = 0 ↔ x.val ∈ LinearMap.range (l L)))) := by
  classical
  intro k _ A U V W B _ _ _ _ _ _ _ _ _ _ _ _ _ P J _ _ res L l m t
  intro C C₂ O₀ O _ _ _ _ _ _ _ _ a b i i₂ j₀ j hi hj hL
  intro Z₀ Z₁ B₀ B₁ H₀ H₁ pull splitKum R
  have ht : (t L).comp i = 0 := by rw [hi, hL, map_zero]; simp
  have hl : j.comp (l L) = 0 := by rw [hj, hL, map_zero]; simp
  let q := (l L).range.liftQ j (LinearMap.range_le_ker_iff.mpr hl)
  let g := q.comp R.range.subtype
  have hsub : (j.comp i).range ≤ g.range := by
    rintro _ ⟨c, rfl⟩
    have hc : i c ∈ (t L).ker := by
      change ((t L).comp i) c = 0
      rw [ht]
      rfl
    let x : (t L).ker := ⟨i c, hc⟩
    exact ⟨⟨R x, x, rfl⟩, rfl⟩
  have hR (x : (t L).ker) : R x = 0 ↔ x.val ∈ (l L).range := by
    change (Submodule.Quotient.mk x.val : V ⧸ (l L).range) = 0 ↔ _
    exact Submodule.Quotient.mk_eq_zero _
  let f : (t L).ker →ₗ[k] H₀ :=
    B₀.mkQ.comp ((LinearMap.inl k V (m L).ker).comp (t L).ker.subtype)
  have hk : R.ker = f.ker := by
    apply SetLike.ext
    intro x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hR]
    change x.val ∈ (l L).range ↔ B₀.mkQ (x.val, 0) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, Prod.ext hu rfl⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, congrArg Prod.fst hu⟩
  let s := LinearMap.snd k W (t L).ker
  have hs : B₁ ≤ s.ker := by
    rintro _ ⟨u, rfl⟩
    rfl
  let d := f.comp (B₁.liftQ s hs)
  let α : H₁ →ₗ[k] H₁ × H₀ := LinearMap.id.prod d
  have hα (x : Z₁) : α (B₁.mkQ x) = splitKum (pull x) := by
    change (B₁.mkQ x, f x.2) = (B₁.mkQ (x.1, 0 + x.2), f x.2)
    rw [zero_add]
  have hd : d.range = f.range := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact ⟨B₁.liftQ s hs y, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨B₁.mkQ (0, x), rfl⟩
  refine ⟨α, ⟨hα, rfl, ?_⟩, ?_⟩
  · refine ⟨(Submodule.finrank_mono hsub).trans g.finrank_range_le, ?_, hR⟩
    change Module.finrank k R.range = Module.finrank k d.range
    rw [hd]
    have hr := R.finrank_range_add_finrank_ker
    rw [hk] at hr
    exact Nat.add_right_cancel (hr.trans f.finrank_range_add_finrank_ker.symm)
  · intro β hβ
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := B₁.mkQ_surjective y
    exact (hβ.1 x).trans (hα x).symm
