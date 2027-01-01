import Mathlib

open scoped BigOperators

theorem Conjectures.LanglandsBridges.V4RecPinnedLeviCentralCocharacters : (by
  classical
  exact
    ∀ (k H W Δ I X : Type) [Field k] [IsAlgClosed k] [Group H] [Group W]
      [Group Δ] [Fintype Δ] [Fintype I] [AddCommGroup X] [Module.Free ℤ X]
      [Module.Finite ℤ X] (β : I → X) (a : Δ →* (X ≃ₗ[ℤ] X))
      (r : Δ →* Equiv.Perm I) (J : Set I)
      (ι : (Multiplicative X →* kˣ) →* H) (U : I → Bool → k → H)
      (s : Δ →* H) (e : W →* Δ) (ρ : W →* H) (c : H),
    let levi := fun A : Set I => Subgroup.closure
      ((ι.range : Set H) ∪ {g : H | ∃ i ∈ A, ∃ b : Bool, ∃ x : k, g = U i b x})
    let D := levi Set.univ
    let C := D ⊓ Subgroup.centralizer (Set.range ρ)
    let Z := (D ⊓ Subgroup.centralizer (D : Set H)) ⊓ Subgroup.centralizer (Set.range s)
    LinearIndependent ℤ β →
    (∀ δ i, a δ (β i) = β (r δ i)) →
    (∀ δ i, r δ i ∈ J ↔ i ∈ J) →
    (∀ i, Function.Injective (U i true)) →
    (∀ (t : Multiplicative X →* kˣ) i b x, ι t * U i b x * (ι t)⁻¹ =
      U i b (((t (Multiplicative.ofAdd (β i))) : kˣ).val ^ (if b then (1 : ℤ) else -1) * x)) →
    (∀ (δ : Δ) (t u : Multiplicative X →* kˣ), (∀ x : X, u (Multiplicative.ofAdd (a δ x)) = t (Multiplicative.ofAdd x)) →
      s δ * ι t * (s δ)⁻¹ = ι u) →
    c ∈ D →
    (∀ w, c * ρ w * c⁻¹ * (s (e w))⁻¹ ∈ levi J) →
    (∃ N : ℕ, 0 < N ∧
      ∀ h : I → ℤ, (∀ δ i, h (r δ i) = h i) → (∀ i ∈ J, h i = 0) →
      ∃ (l : X →+ ℤ) (t : kˣ →* (Multiplicative X →* kˣ)),
        (∀ δ x, l (a δ x) = l x) ∧
        (∀ i, l (β i) = (N : ℤ) * h i) ∧
        (∀ z x, t z (Multiplicative.ofAdd x) = z ^ l x) ∧
        (∀ z, ι (t z) ∈ Subgroup.centralizer (levi J : Set H)) ∧
        (∀ z, c⁻¹ * ι (t z) * c ∈ C) ∧
        ((∃ i, h i ≠ 0) → ∀ F : Finset H, ∃ z : kˣ,
          ∀ y ∈ F, y⁻¹ * (c⁻¹ * ι (t z) * c) ∉ Z)) ∧
    ((∃ F : Finset H, ∀ x ∈ C, ∃ y ∈ F, y⁻¹ * x ∈ Z) → J = Set.univ ∧ levi J = D)) := by
  classical
  intro k H W Δ I X _ _ _ _ _ _ _ _ _ _ β a r J ι U s e ρ c levi D C Z
    hind ha hr hinj hU hs hc hρ
  let L := Submodule.span ℤ (Set.range β)
  let B := Module.Basis.span hind
  obtain ⟨n, S⟩ := L.smithNormalForm (Module.Free.chooseBasis ℤ X)
  have hnz (j : Fin n) : S.a j ≠ 0 := by
    intro hj
    have hz : (S.bN j : X) = 0 := by rw [S.snf, hj, zero_smul]
    exact S.bN.ne_zero j (Subtype.ext hz)
  let M : ℕ := ∏ j : Fin n, (S.a j).natAbs
  have hM : 0 < M := Finset.prod_pos fun j _ => Int.natAbs_pos.mpr (hnz j)
  have hd (j : Fin n) : S.a j ∣ (M : ℤ) :=
    Int.dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun j => (S.a j).natAbs) (Finset.mem_univ j))
  choose q hq using hd
  have extendWeights (h : I → ℤ) : ∃ m : X →+ ℤ, ∀ i, m (β i) = (M : ℤ) * h i := by
    let g : L →ₗ[ℤ] ℤ := B.constr ℤ h
    let f : X →ₗ[ℤ] ℤ := S.bM.constr ℤ
      (Function.extend S.f (fun j => q j * g (S.bN j)) (fun _ => 0))
    have heq : f.comp L.subtype = (M : ℤ) • g := by
      apply S.bN.ext
      intro j
      change f (S.bN j : X) = (M : ℤ) • g (S.bN j)
      rw [S.snf, map_smul]
      change S.a j • (S.bM.constr ℤ _ : X →ₗ[ℤ] ℤ) (S.bM (S.f j)) = _
      rw [Module.Basis.constr_basis, S.f.injective.extend_apply, smul_eq_mul, smul_eq_mul, hq] <;> ring
    refine ⟨f.toAddMonoidHom, fun i => ?_⟩
    have hi := congrArg (fun v : L →ₗ[ℤ] ℤ => v (B i)) heq
    have hg : g (B i) = h i := Module.Basis.constr_basis B ℤ h i
    change f (B i : X) = (M : ℤ) * g (B i) at hi
    rw [hg] at hi
    change f (β i) = (M : ℤ) * h i
    have hBi : (B i : X) = β i := Module.Basis.coe_span_apply hind i
    rw [hBi] at hi
    exact hi
  have tmem (t : Multiplicative X →* kˣ) : ι t ∈ D :=
    Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)
  have umem (i : I) : U i true 1 ∈ D :=
    Subgroup.subset_closure (Or.inr ⟨i, Set.mem_univ i, true, 1, rfl⟩)
  have roots (v : kˣ) (m : ℤ) (hm : m ≠ 0) : ∃ z : kˣ, z ^ m = v := by
    have pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
    have root (u : kˣ) : ∃ z : kˣ, z ^ m.natAbs = u := by
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq u.val pos
      have hx0 : x ≠ 0 := fun he =>
        u.ne_zero (hx.symm.trans (by rw [he, zero_pow pos.ne']))
      exact ⟨Units.mk0 x hx0, Units.ext hx⟩
    rcases Int.natAbs_eq m with hp | hn
    · obtain ⟨z, hz⟩ := root v
      exact ⟨z, by rw [hp, zpow_natCast]; exact hz⟩
    · obtain ⟨z, hz⟩ := root v⁻¹
      exact ⟨z, by rw [hn, zpow_neg, zpow_natCast, hz, inv_inv]⟩
  have result :
      ∃ N : ℕ, 0 < N ∧
      ∀ h : I → ℤ, (∀ δ i, h (r δ i) = h i) → (∀ i ∈ J, h i = 0) →
      ∃ (l : X →+ ℤ) (t : kˣ →* (Multiplicative X →* kˣ)),
        (∀ δ x, l (a δ x) = l x) ∧
        (∀ i, l (β i) = (N : ℤ) * h i) ∧
        (∀ z x, t z (Multiplicative.ofAdd x) = z ^ l x) ∧
        (∀ z, ι (t z) ∈ Subgroup.centralizer (levi J : Set H)) ∧
        (∀ z, c⁻¹ * ι (t z) * c ∈ C) ∧
        ((∃ i, h i ≠ 0) → ∀ F : Finset H, ∃ z : kˣ,
          ∀ y ∈ F, y⁻¹ * (c⁻¹ * ι (t z) * c) ∉ Z) := by
    refine ⟨Fintype.card Δ * M, Nat.mul_pos Fintype.card_pos hM, ?_⟩
    intro h hh hj
    obtain ⟨m, hm⟩ := extendWeights h
    let l : X →+ ℤ :=
      { toFun := fun x => ∑ δ : Δ, m (a δ x)
        map_zero' := by simp
        map_add' := by intro x y; simp [Finset.sum_add_distrib] }
    have linv (δ : Δ) (x : X) : l (a δ x) = l x := by
      change (∑ γ : Δ, m (a γ (a δ x))) = ∑ γ : Δ, m (a γ x)
      apply Fintype.sum_bijective (fun γ : Δ => γ * δ) (Equiv.mulRight δ).bijective
      intro γ
      rw [map_mul] <;> rfl
    have lβ (i : I) : l (β i) = ((Fintype.card Δ * M : ℕ) : ℤ) * h i := by
      change (∑ δ : Δ, m (a δ (β i))) = _
      simp_rw [ha, hm, hh]
      simp [mul_assoc]
    let t : kˣ →* (Multiplicative X →* kˣ) :=
      { toFun := fun z =>
          { toFun := fun x => z ^ l (Multiplicative.toAdd x)
            map_one' := by change z ^ l 0 = 1; simp
            map_mul' := by
              intro x y
              change z ^ l (x.toAdd + y.toAdd) = _
              rw [map_add, zpow_add] <;> rfl }
        map_one' := by
          apply MonoidHom.ext
          intro x
          change (1 : kˣ) ^ l x.toAdd = 1
          simp
        map_mul' := by
          intro z w
          apply MonoidHom.ext
          intro x
          change (z * w) ^ l x.toAdd = z ^ l x.toAdd * w ^ l x.toAdd
          rw [mul_zpow] }
    let T (z : kˣ) := ι (t z)
    let P (z : kˣ) := c⁻¹ * T z * c
    have tc (z : kˣ) : T z ∈ Subgroup.centralizer (levi J : Set H) := by
      rw [Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
      rintro g (⟨u, rfl⟩ | ⟨i, hi, b, x, rfl⟩)
      · exact (Commute.all u (t z)).map ι
      · have hz : t z (Multiplicative.ofAdd (β i)) = 1 := by
          change z ^ l (β i) = 1
          rw [lβ, hj i hi, mul_zero, zpow_zero]
        have hconj : T z * U i b x * (T z)⁻¹ = U i b x := by
          dsimp [T]
          rw [hU, hz]
          simp
        exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
    have ts (z : kˣ) (δ : Δ) : s δ * T z = T z * s δ := by
      apply mul_inv_eq_iff_eq_mul.mp
      exact hs δ (t z) (t z) (fun x => by change z ^ l (a δ x) = z ^ l x; rw [linv])
    have pc (z : kˣ) : P z ∈ C := by
      refine ⟨D.mul_mem (D.mul_mem (D.inv_mem hc) (tmem (t z))) hc, ?_⟩
      change P z ∈ Subgroup.centralizer (Set.range ρ)
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨w, rfl⟩
      let g := c * ρ w * c⁻¹ * (s (e w))⁻¹
      have hg : g * T z = T z * g := Subgroup.mem_centralizer_iff.mp (tc z) g (hρ w)
      have hw : ρ w = c⁻¹ * (g * s (e w)) * c := by dsimp [g]; group
      change ρ w * (c⁻¹ * T z * c) = (c⁻¹ * T z * c) * ρ w
      rw [hw]
      calc
        _ = c⁻¹ * (g * (s (e w) * T z)) * c := by group
        _ = c⁻¹ * ((g * T z) * s (e w)) * c := by simp only [ts, mul_assoc]
        _ = _ := by rw [hg]; group
    refine ⟨l, t, linv, lβ, fun _ _ => rfl, tc, pc, ?_⟩
    rintro ⟨i, hi⟩ F
    have hm0 : l (β i) ≠ 0 := by
      rw [lβ]
      exact mul_ne_zero (by exact_mod_cast (Nat.mul_pos (Fintype.card_pos (α := Δ)) hM).ne') hi
    let v (z : kˣ) := (z ^ l (β i) : kˣ)
    have same (y : H) (u z : kˣ) (hu : y⁻¹ * P u ∈ Z) (hz : y⁻¹ * P z ∈ Z) :
        v u = v z := by
      have hdif : (P u)⁻¹ * P z ∈ Z := by
        convert Z.mul_mem (Z.inv_mem hu) hz using 1 <;> group
      have hcent := Subgroup.mem_centralizer_iff.mp hdif.1.2 c hc
      have he : (T u)⁻¹ * T z = (P u)⁻¹ * P z := by
        calc
          _ = c * ((P u)⁻¹ * P z) * c⁻¹ := by dsimp [P]; group
          _ = _ := by rw [hcent, mul_assoc, mul_inv_cancel, mul_one]
      have hroot := Subgroup.mem_centralizer_iff.mp hdif.1.2 (U i true 1) (umem i)
      rw [← he] at hroot
      let d := u⁻¹ * z
      have hdT : T d = (T u)⁻¹ * T z := by dsimp [T, d]; simp
      rw [← hdT] at hroot
      have hcj : T d * U i true 1 * (T d)⁻¹ = U i true 1 := by
        rw [← hroot, mul_assoc, mul_inv_cancel, mul_one]
      have hv : (v d).val = 1 := by
        apply hinj i
        have hact := hU (t d) i true (1 : k)
        change T d * U i true 1 * (T d)⁻¹ = _ at hact
        rw [hcj] at hact
        simpa [t, v] using hact.symm
      have hv1 : v d = 1 := Units.ext hv
      change (u⁻¹ * z) ^ l (β i) = 1 at hv1
      rw [mul_zpow, inv_zpow] at hv1
      exact inv_mul_eq_one.mp hv1
    let pick (y : H) : kˣ :=
      if hy : ∃ z : kˣ, y⁻¹ * P z ∈ Z then Classical.choose hy else 1
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset
      (insert (0 : k) (F.image (fun y => (v (pick y)).val)))
    have hw0 : w ≠ 0 := by
      intro hz
      apply hw
      rw [hz]
      exact Finset.mem_insert_self _ _
    obtain ⟨z, hz⟩ := roots (Units.mk0 w hw0) _ hm0
    refine ⟨z, fun y hy hyz => hw (Finset.mem_insert_of_mem ?_)⟩
    have hp : y⁻¹ * P (pick y) ∈ Z := by
      have hex : ∃ z : kˣ, y⁻¹ * P z ∈ Z := ⟨z, hyz⟩
      simpa only [pick, dif_pos hex] using Classical.choose_spec hex
    exact Finset.mem_image.mpr ⟨y, hy, congrArg Units.val ((same y _ z hp hyz).trans hz)⟩
  refine ⟨result, ?_⟩
  rintro ⟨F, hF⟩
  have hJ : J = Set.univ := by
    by_contra hn
    have hex : ∃ i, i ∉ J := by
      by_contra hall
      apply hn
      ext i
      have hi : i ∈ J := by by_contra h; exact hall ⟨i, h⟩
      simp [hi]
    obtain ⟨i, hi⟩ := hex
    let h (j : I) : ℤ := if j ∈ J then 0 else 1
    obtain ⟨N, _, hN⟩ := result
    obtain ⟨l, t, _, _, _, _, hC, hout⟩ :=
      hN h (fun δ j => by simp [h, hr δ j]) (fun j hj => by simp [h, hj])
    obtain ⟨z, hz⟩ := hout ⟨i, by simp [h, hi]⟩ F
    obtain ⟨y, hy, hyz⟩ := hF _ (hC z)
    exact hz y hy hyz
  exact ⟨hJ, by rw [hJ]⟩
