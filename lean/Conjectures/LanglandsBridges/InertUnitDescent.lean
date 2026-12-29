import Mathlib

theorem Conjectures.LanglandsBridges.InertUnitDescent : (by
  classical
  exact
    ∀ (E : Type) [Field E] (c : E ≃+* E) (v : Eˣ →* Multiplicative ℤ) (π : Eˣ),
      let onUnits : Eˣ →* Eˣ := Units.map c.toRingHom.toMonoidHom
      let unitRatio : Eˣ →* Eˣ := MonoidHom.id Eˣ / onUnits
      let normOne : Subgroup Eˣ := (MonoidHom.id Eˣ * onUnits).ker
      let induces := fun (χ : v.ker →* ℂˣ) (η : normOne →* ℂˣ) =>
        ∀ (u : v.ker) (y : normOne), y.val = unitRatio u.val → η y = χ u
      Function.Involutive c →
      (∃ a : E, c a ≠ a) →
      (∀ x : Eˣ, v (onUnits x) = v x) →
      onUnits π = π →
      v π = Multiplicative.ofAdd (1 : ℤ) →
      (v.ker.map (unitRatio) = normOne ∧
        ∀ χ : v.ker →* ℂˣ, (∀ u : v.ker, onUnits u.val = u.val → χ u = 1) →
          ((∃! η : normOne →* ℂˣ, induces χ η) ∧
           ∀ η : normOne →* ℂˣ, induces χ η → (η = 1 ↔ χ = 1)))) := by
  classical
  intro E _ c v π onUnits unitRatio normOne induces hc hmoved _ hπ hvπ
  have hcc (x : Eˣ) : onUnits (onUnits x) = x := by
    apply Units.ext
    exact hc (x : E)
  have hnorm (x : Eˣ) : unitRatio x ∈ normOne := by
    change (x / onUnits x) * onUnits (x / onUnits x) = 1
    rw [map_div, hcc, div_mul_div_comm, div_eq_one]
    exact mul_comm _ _
  have hπratio : unitRatio π = 1 := by
    change π / onUnits π = 1
    rw [hπ, div_self']
  have hpre (y : normOne) : ∃ u : v.ker, unitRatio u.val = y.val := by
    let z : E := (y.val : E)
    have hynorm : y.val * onUnits y.val = 1 := y.property
    have hz : z * c z = 1 :=
      congrArg (fun x : Eˣ => (x : E)) hynorm
    have hb : ∃ b : E, b ≠ 0 ∧ b = z * c b := by
      by_cases hy : z = -1
      · obtain ⟨a, ha⟩ := hmoved
        refine ⟨a - c a, sub_ne_zero.mpr (Ne.symm ha), ?_⟩
        rw [map_sub, hc a, hy]
        ring
      · refine ⟨z + 1, ?_, ?_⟩
        · intro h
          apply hy
          simpa using congrArg (fun t : E => t - 1) h
        · rw [map_add, map_one, mul_add, hz, mul_one]
          exact add_comm _ _
    obtain ⟨b, hb₀, hb⟩ := hb
    let x : Eˣ := Units.mk0 b hb₀
    have hx : unitRatio x = y.val := by
      change x / onUnits x = y.val
      apply div_eq_iff_eq_mul.mpr
      apply Units.ext
      exact hb
    let k : ℤ := -(v x).toAdd
    have hvx : x * π ^ k ∈ v.ker := by
      change v (x * π ^ k) = 1
      rw [map_mul, map_zpow, hvπ]
      apply Multiplicative.toAdd.injective
      change (v x).toAdd + ((Multiplicative.ofAdd (1 : ℤ)) ^ k).toAdd = 0
      rw [Int.toAdd_zpow]
      change (v x).toAdd + 1 * k = 0
      simp [k]
    refine ⟨⟨x * π ^ k, hvx⟩, ?_⟩
    change unitRatio (x * π ^ k) = y.val
    simp [hx, hπratio]
  constructor
  · apply Subgroup.ext
    intro y
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨x, _, rfl⟩
      exact hnorm x
    · intro hy
      obtain ⟨u, hu⟩ := hpre ⟨y, hy⟩
      exact ⟨u.val, u.property, hu⟩
  · intro χ hχ
    have hfiber (u w : v.ker) (h : unitRatio u.val = unitRatio w.val) : χ u = χ w := by
      have hratio : unitRatio (u / w).val = 1 := by
        change unitRatio (u.val / w.val) = 1
        rw [map_div, h, div_self']
      have hfixed : (u / w).val = onUnits (u / w).val := div_eq_one.mp hratio
      have hχdiv := hχ (u / w) hfixed.symm
      rw [map_div] at hχdiv
      exact div_eq_one.mp hχdiv
    let pre (y : normOne) : v.ker := (hpre y).choose
    have hpre_eq (y : normOne) : unitRatio (pre y).val = y.val :=
      (hpre y).choose_spec
    let η : normOne →* ℂˣ :=
      { toFun := fun y => χ (pre y)
        map_one' := by
          calc
            χ (pre 1) = χ 1 := by
              apply hfiber
              rw [hpre_eq]
              change (1 : Eˣ) = unitRatio 1
              exact (map_one unitRatio).symm
            _ = 1 := map_one χ
        map_mul' := by
          intro y z
          calc
            χ (pre (y * z)) = χ (pre y * pre z) := by
              apply hfiber
              rw [hpre_eq]
              change y.val * z.val = unitRatio ((pre y).val * (pre z).val)
              rw [map_mul, hpre_eq, hpre_eq]
            _ = χ (pre y) * χ (pre z) := map_mul χ _ _ }
    constructor
    · have hη : induces χ η := by
        intro u y hy
        exact hfiber (pre y) u ((hpre_eq y).trans hy)
      refine ⟨η, hη, ?_⟩
      intro η' hη'
      apply MonoidHom.ext
      intro y
      exact (hη' (pre y) y (hpre_eq y).symm).trans
        (hη (pre y) y (hpre_eq y).symm).symm
    · intro η' hη'
      constructor
      · intro h
        apply MonoidHom.ext
        intro u
        let y : normOne := ⟨unitRatio u.val, hnorm u.val⟩
        have he := hη' u y rfl
        rw [h] at he
        exact he.symm
      · intro h
        apply MonoidHom.ext
        intro y
        have he := hη' (pre y) y (hpre_eq y).symm
        rw [h] at he
        exact he
