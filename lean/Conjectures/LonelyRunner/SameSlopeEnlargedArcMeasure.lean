import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.LonelyRunner.SameSlopeEnlargedArcMeasure.Helpers

open SameSlopeAux

private lemma minimal_cover_ineq {N : ℕ} (sl : Fin N → ℚ) (L w : Fin N → ℝ) (cap : ℝ)
    (hw0 : ∀ α, 0 < w α) (hw1 : ∀ α, w α < 1) (_hcap : 0 < cap)
    (hdisj : ∀ α β, α ≠ β → sl α = sl β → ∀ y,
      ¬ (inArc (L α) (L α + w α) y ∧ inArc (L β) (L β + w β) y))
    (hcov : ∀ y : ℝ, ∃ α : Fin N, inArc (L α) (L α + w α) y) :
    (1 ≤ ∑ α : Fin N, w α) ∧
    (1 + ∑ α : Fin N, (min (w α) cap - w α) ≤
      ∑ α : Fin N, ∑ β : Fin N,
        if sl α ≠ sl β then phi (w α) (w β) cap ((L α + w α) - L β) else 0) := by
  classical
  -- Find a cardinality-minimal subcover T ⊆ Finset.univ
  have hex_cov : ∃ k : ℕ, ∃ T : Finset (Fin N), T.card = k ∧
      ∀ y : ℝ, ∃ α ∈ T, inArc (L α) (L α + w α) y :=
    ⟨N, Finset.univ, Finset.card_fin N, fun y =>
      let ⟨α, hα⟩ := hcov y; ⟨α, Finset.mem_univ α, hα⟩⟩
  let m := Nat.find hex_cov
  obtain ⟨T, hTcard, hTcov⟩ := Nat.find_spec hex_cov
  have hTmin : ∀ T' : Finset (Fin N), T'.card < m →
      ¬ (∀ y : ℝ, ∃ α ∈ T', inArc (L α) (L α + w α) y) := by
    intro T' hlt hcov'
    exact Nat.find_min hex_cov hlt ⟨T', rfl, hcov'⟩
  -- Helper: no α ∈ T can be redundant
  have hno_sub : ∀ α ∈ T, ∀ β ∈ T, α ≠ β →
      ¬ (∀ y, inArc (L α) (L α + w α) y → inArc (L β) (L β + w β) y) := by
    intro α hα β hβ hne hsub
    have hcard_lt : (T.erase α).card < m := by
      rw [Finset.card_erase_of_mem hα, hTcard]
      have : 0 < m := by change 0 < Nat.find hex_cov; rw [← hTcard]; exact Finset.card_pos.mpr ⟨α, hα⟩
      omega
    refine hTmin (T.erase α) hcard_lt (fun y => ?_)
    obtain ⟨γ, hγT, hγy⟩ := hTcov y
    by_cases hγα : γ = α
    · subst hγα
      exact ⟨β, Finset.mem_erase.mpr ⟨hne.symm, hβ⟩, hsub y hγy⟩
    · exact ⟨γ, Finset.mem_erase.mpr ⟨hγα, hγT⟩, hγy⟩
  -- Show 2 ≤ m
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    push Not at hm_lt
    have hm_le1 : T.card ≤ 1 := by omega
    obtain ⟨α₀, _⟩ := hcov 0
    have : Nonempty (Fin N) := ⟨α₀⟩
    rcases Finset.card_le_one_iff_subset_singleton.mp hm_le1 with ⟨α, hTsub⟩
    have hcov_α : ∀ y : ℝ, inArc (L α) (L α + w α) y := by
      intro y
      obtain ⟨β, hβT, hβy⟩ := hTcov y
      have hβα : β = α := Finset.mem_singleton.mp (hTsub hβT)
      rwa [hβα] at hβy
    obtain ⟨k, hk1, hk2⟩ := hcov_α (L α + w α + (1 - w α) / 2)
    have hwα0 := hw0 α
    have hwα1 := hw1 α
    have hk_gt : (0 : ℝ) < (k : ℝ) := by linarith
    have hk_lt : (k : ℝ) < 1 := by linarith
    have hk_gt_z : (0 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_lt_z : k < 1 := by exact_mod_cast hk_lt
    omega
  -- Normalize left endpoints to [0, 1)
  let l₀ : Fin N → ℝ := fun α => Int.fract (L α)
  have hl0_inj : Set.InjOn l₀ (T : Set (Fin N)) := by
    intro α hα β hβ heq
    by_contra hne
    rcases le_total (w α) (w β) with hw | hw
    · refine hno_sub α hα β hβ hne (fun y hy => ?_)
      rw [← inArc_fract] at hy ⊢
      exact inArc_mono_of_subset (by dsimp only [l₀] at heq; linarith)
        (by dsimp only [l₀] at heq; linarith) y hy
    · refine hno_sub β hβ α hα (Ne.symm hne) (fun y hy => ?_)
      rw [← inArc_fract] at hy ⊢
      exact inArc_mono_of_subset (by dsimp only [l₀] at heq; linarith)
        (by dsimp only [l₀] at heq; linarith) y hy
  -- Sort T by increasing l₀
  have himg_card : (T.image l₀).card = m := by
    rw [Finset.card_image_of_injOn hl0_inj, hTcard]
  let f : Fin m ↪o ℝ := (T.image l₀).orderEmbOfFin himg_card
  have hf_mem : ∀ j : Fin m, f j ∈ T.image l₀ := fun j =>
    Finset.orderEmbOfFin_mem (T.image l₀) himg_card j
  have hex_e : ∀ j : Fin m, ∃ α ∈ T, l₀ α = f j := fun j =>
    Finset.mem_image.mp (hf_mem j)
  let e : Fin m → Fin N := fun j => Classical.choose (hex_e j)
  have he_mem : ∀ j : Fin m, e j ∈ T := fun j => (Classical.choose_spec (hex_e j)).1
  have he_l0 : ∀ j : Fin m, l₀ (e j) = f j := fun j => (Classical.choose_spec (hex_e j)).2
  have he_inj : Function.Injective e := by
    intro j₁ j₂ h
    apply f.injective
    rw [← he_l0 j₁, ← he_l0 j₂, h]
  have he_surj : ∀ α ∈ T, ∃ j : Fin m, e j = α := by
    intro α hα
    have hmem : l₀ α ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem l₀ hα
    rcases hmem with ⟨j, hj⟩
    exact ⟨j, hl0_inj (he_mem j) hα ((he_l0 j).trans hj)⟩
  let u : Fin m → ℝ := fun j => l₀ (e j)
  let v : Fin m → ℝ := fun j => u j + w (e j)
  have hu_nn : ∀ j : Fin m, 0 ≤ u j := fun j => Int.fract_nonneg _
  have hu_lt1 : ∀ j : Fin m, u j < 1 := fun j => Int.fract_lt_one _
  have hu_mono : StrictMono u := fun j₁ j₂ h => by
    dsimp only [u]; rw [he_l0, he_l0]; exact f.strictMono h
  have hTcov_e : ∀ y : ℝ, ∃ k : Fin m, inArc (u k) (v k) y := by
    intro y
    obtain ⟨α, hαT, hαy⟩ := hTcov y
    obtain ⟨k, rfl⟩ := he_surj α hαT
    exact ⟨k, (inArc_fract (L (e k)) (w (e k)) y).mpr hαy⟩
  have hno_sub_e : ∀ j k : Fin m, j ≠ k →
      ¬ (∀ y, inArc (u j) (v j) y → inArc (u k) (v k) y) := by
    intro j k hne hsub
    refine hno_sub (e j) (he_mem j) (e k) (he_mem k) (fun h => hne (he_inj h)) (fun y hy => ?_)
    rw [← inArc_fract] at hy ⊢
    exact hsub y hy
  -- Define cyclic shift next : Equiv.Perm (Fin m)
  let next : Equiv.Perm (Fin m) :=
    { toFun := fun j => ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      invFun := fun j => ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      left_inv := fun j => by
        ext; dsimp only
        by_cases hj : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hj]
          have : j.val + 1 + m - 1 = j.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · have hjeq : j.val + 1 = m := by omega
          rw [hjeq, Nat.mod_self, zero_add]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      right_inv := fun j => by
        ext; dsimp only
        by_cases hj : j.val = 0
        · rw [hj, zero_add]
          have h1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : m - 1 + 1 = m := by omega
          rw [h2, Nat.mod_self]
        · have h1 : j.val + m - 1 = (j.val - 1) + m := by omega
          rw [h1, Nat.add_mod_right]
          have h2 : (j.val - 1) % m = j.val - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h2]
          have h3 : j.val - 1 + 1 = j.val := by omega
          rw [h3, Nat.mod_eq_of_lt j.isLt] }
  have hnext_lt : ∀ j : Fin m, j.val + 1 < m → (next j).val = j.val + 1 := fun j hj =>
    Nat.mod_eq_of_lt hj
  have hnext_last : ∀ j : Fin m, ¬ (j.val + 1 < m) → next j = ⟨0, by omega⟩ := by
    intro j hj
    ext; dsimp only [next]
    have hjeq : j.val + 1 = m := by omega
    show (j.val + 1) % m = 0
    rw [hjeq, Nat.mod_self]
  have hnext_ne : ∀ j : Fin m, j ≠ next j := by
    intro j heq
    have hval : j.val = (next j).val := congrArg Fin.val heq
    by_cases hj : j.val + 1 < m
    · rw [hnext_lt j hj] at hval; omega
    · rw [hnext_last j hj] at hval; dsimp only at hval; omega
  -- Define cyclic overlaps o : Fin m → ℝ
  let o : Fin m → ℝ := fun j =>
    if j.val + 1 < m then v j - u (next j) else v j - (u ⟨0, by omega⟩ + 1)
  have ho_sum : (∑ j : Fin m, o j) = (∑ j : Fin m, w (e j)) - 1 := by
    have hterm : ∀ j : Fin m, o j = (u j + w (e j)) - u (next j) - (if j.val + 1 < m then (0 : ℝ) else 1) := by
      intro j; dsimp only [o, v]
      split_ifs with hj
      · ring
      · rw [hnext_last j hj]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hperm : ∑ j : Fin m, u (next j) = ∑ j : Fin m, u j :=
      Equiv.sum_comp next u
    have hlast : ∑ j : Fin m, (if j.val + 1 < m then (0 : ℝ) else 1) = 1 := by
      let last : Fin m := ⟨m - 1, by omega⟩
      rw [Finset.sum_eq_single last]
      · simp [last]; omega
      · intro j _ hjne
        have hlt : j.val + 1 < m := by
          have : j.val ≠ m - 1 := fun h => hjne (Fin.ext h)
          omega
        simp [hlt]
      · intro h; exact False.elim (h (Finset.mem_univ last))
    rw [hperm, hlast]; ring
  have ho_nonneg : ∀ j : Fin m, 0 ≤ o j := by
    intro j
    by_contra hneg
    push Not at hneg
    dsimp only [o] at hneg
    split_ifs at hneg with hj
    · -- Case j.val + 1 < m: v j < u (next j)
      let y : ℝ := (v j + u (next j)) / 2
      have hv_lt_y : v j < y := by dsimp only [y]; linarith
      have hy_lt_u : y < u (next j) := by dsimp only [y]; linarith
      have hy_pos : 0 < y := by linarith [hu_nn j, hw0 (e j)]
      have hy_lt1 : y < 1 := lt_trans hy_lt_u (hu_lt1 (next j))
      obtain ⟨k, M, hM1, hM2⟩ := hTcov_e y
      have hM_le0 : M ≤ 0 := by
        have : (M : ℝ) < 1 := by linarith [hu_nn k]
        have : M < 1 := by exact_mod_cast this
        omega
      have hM_ge_neg1 : -1 ≤ M := by
        have : (-2 : ℝ) < (M : ℝ) := by linarith [hu_lt1 k, hw1 (e k)]
        have : (-2 : ℤ) < M := by exact_mod_cast this
        omega
      have hM_cases : M = 0 ∨ M = -1 := by omega
      rcases hM_cases with rfl | rfl
      · simp only [Int.cast_zero, add_zero] at hM1 hM2
        have hk_le_j : k.val ≤ j.val := by
          by_contra hgt
          push Not at hgt
          have hnj_le_k : next j ≤ k := by
            show (next j).val ≤ k.val
            rw [hnext_lt j hj]; omega
          have h1 : u (next j) ≤ u k := hu_mono.monotone hnj_le_k
          linarith
        have hkj : k ≠ j := fun h => by subst h; linarith
        have huk_le : u k ≤ u j := hu_mono.monotone hk_le_j
        exact hno_sub_e j k hkj.symm (inArc_mono_of_subset huk_le (by linarith))
      · simp only [Int.cast_neg, Int.cast_one] at hM1 hM2
        have hkj : k ≠ j := fun h => by subst h; linarith
        exact hno_sub_e j k hkj.symm
          (inArc_mono_of_shift_subset 1 (by push_cast; linarith [hu_lt1 k, hu_nn j])
            (by push_cast; linarith))
    · -- Case j.val + 1 = m: v j < u 0 + 1
      let z0 : Fin m := ⟨0, by omega⟩
      let y : ℝ := (v j + (u z0 + 1)) / 2
      have hv_lt_y : v j < y := by dsimp only [y]; linarith
      have hy_lt_u : y < u z0 + 1 := by dsimp only [y]; linarith
      have hy_pos : 0 < y := by linarith [hu_nn j, hw0 (e j)]
      have hy_lt2 : y < 2 := by linarith [hu_lt1 z0]
      obtain ⟨k, M, hM1, hM2⟩ := hTcov_e y
      have hM_le1 : M ≤ 1 := by
        have : (M : ℝ) < 2 := by linarith [hu_nn k]
        have : M < 2 := by exact_mod_cast this
        omega
      have hM_ge_neg1 : -1 ≤ M := by
        have : (-2 : ℝ) < (M : ℝ) := by linarith [hu_lt1 k, hw1 (e k)]
        have : (-2 : ℤ) < M := by exact_mod_cast this
        omega
      have hM_cases : M = 1 ∨ M = 0 ∨ M = -1 := by omega
      rcases hM_cases with rfl | rfl | rfl
      · simp only [Int.cast_one] at hM1 hM2
        have h1 : u z0 ≤ u k := hu_mono.monotone (Nat.zero_le k.val)
        linarith
      · simp only [Int.cast_zero, add_zero] at hM1 hM2
        have hk_le_j : k ≤ j := by show k.val ≤ j.val; omega
        have huk_le : u k ≤ u j := hu_mono.monotone hk_le_j
        have hkj : k ≠ j := fun h => by subst h; linarith
        exact hno_sub_e j k hkj.symm (inArc_mono_of_subset huk_le (by linarith))
      · simp only [Int.cast_neg, Int.cast_one] at hM1 hM2
        have hkj : k ≠ j := fun h => by subst h; linarith
        exact hno_sub_e j k hkj.symm
          (inArc_mono_of_shift_subset 1 (by push_cast; linarith [hu_lt1 k, hu_nn j])
            (by push_cast; linarith))
  have ho_le_min : ∀ j : Fin m, o j ≤ min (w (e j)) (w (e (next j))) := by
    intro j
    apply le_min
    · dsimp only [o, v]
      split_ifs with hj
      · have hlt : u j < u (next j) := hu_mono (by show j.val < (next j).val; rw [hnext_lt j hj]; omega)
        linarith
      · linarith [hu_lt1 j, hu_nn ⟨0, by omega⟩]
    · by_contra hgt
      push Not at hgt
      dsimp only [o, v] at hgt
      split_ifs at hgt with hj
      · have hlt : u j < u (next j) := hu_mono (by show j.val < (next j).val; rw [hnext_lt j hj]; omega)
        exact hno_sub_e (next j) j (hnext_ne j).symm
          (inArc_mono_of_subset hlt.le (by dsimp only [v]; linarith))
      · have hnj : next j = ⟨0, by omega⟩ := hnext_last j hj
        rw [hnj] at hgt
        exact hno_sub_e (next j) j (hnext_ne j).symm
          (inArc_mono_of_shift_subset 1
            (by rw [hnj]; push_cast; linarith [hu_lt1 j, hu_nn ⟨0, by omega⟩])
            (by rw [hnj]; dsimp only [v]; push_cast; linarith))
  -- Part (1): 1 ≤ ∑ α, w α
  have hsum_ge1 : 1 ≤ ∑ α : Fin N, w α := by
    have h1 : 1 ≤ ∑ j : Fin m, w (e j) := by
      have ho_sum_nn : 0 ≤ ∑ j : Fin m, o j := Finset.sum_nonneg (fun j _ => ho_nonneg j)
      linarith
    have h2 : ∑ j : Fin m, w (e j) ≤ ∑ α : Fin N, w α := by
      have himg : ∑ j : Fin m, w (e j) = ∑ α ∈ Finset.univ.image e, w α :=
        (Finset.sum_image (fun a _ b _ h => he_inj h)).symm
      rw [himg]
      exact Finset.sum_le_univ_sum_of_nonneg (fun α => (hw0 α).le)
    exact h1.trans h2
  -- Different slopes for consecutive arcs in the minimal cover
  have hsl_ne : ∀ j : Fin m, sl (e j) ≠ sl (e (next j)) := by
    intro j heq
    have hnn := ho_nonneg j
    dsimp only [o] at hnn
    split_ifs at hnn with hj
    · have hlt : u j < u (next j) := hu_mono (by show j.val < (next j).val; rw [hnext_lt j hj]; omega)
      have h1 : inArc (L (e j)) (L (e j) + w (e j)) (u (next j)) :=
        (inArc_fract _ _ _).mp ⟨0, by simp; linarith, by simp; linarith⟩
      have h2 : inArc (L (e (next j))) (L (e (next j)) + w (e (next j))) (u (next j)) :=
        (inArc_fract _ _ _).mp ⟨0, by simp [u, l₀], by simp [u, l₀]; linarith [hw0 (e (next j))]⟩
      exact hdisj (e j) (e (next j)) (fun h => hnext_ne j (he_inj h)) heq (u (next j)) ⟨h1, h2⟩
    · have hnj : next j = ⟨0, by omega⟩ := hnext_last j hj
      have h1 : inArc (L (e j)) (L (e j) + w (e j)) (u ⟨0, by omega⟩ + 1) :=
        (inArc_fract _ _ _).mp ⟨0, by simp; linarith [hu_lt1 j, hu_nn ⟨0, by omega⟩], by simp; linarith⟩
      have h2 : inArc (L (e (next j))) (L (e (next j)) + w (e (next j))) (u ⟨0, by omega⟩ + 1) :=
        (inArc_fract _ _ _).mp ⟨1, by rw [hnj]; push_cast; linarith,
          by rw [hnj]; push_cast; linarith [hw0 (e ⟨0, by omega⟩)]⟩
      exact hdisj (e j) (e (next j)) (fun h => hnext_ne j (he_inj h)) heq (u ⟨0, by omega⟩ + 1) ⟨h1, h2⟩
  -- Identify Int.fract ((L (e j) + w (e j)) - L (e (next j))) = o j
  have hfract_eq : ∀ j : Fin m, Int.fract ((L (e j) + w (e j)) - L (e (next j))) = o j := by
    intro j
    have ho0 : 0 ≤ o j := ho_nonneg j
    have ho1 : o j < 1 := lt_of_le_of_lt ((ho_le_min j).trans (min_le_left _ _)) (hw1 (e j))
    have hdiff_int : ∃ k : ℤ, (L (e j) + w (e j)) - L (e (next j)) = o j + (k : ℝ) := by
      have hL1 : L (e j) - (⌊L (e j)⌋ : ℝ) = u j := rfl
      have hL2 : L (e (next j)) - (⌊L (e (next j))⌋ : ℝ) = u (next j) := rfl
      dsimp only [o, v]
      split_ifs with hj
      · refine ⟨⌊L (e j)⌋ - ⌊L (e (next j))⌋, ?_⟩
        push_cast; linarith
      · rw [hnext_last j hj] at hL2 ⊢
        refine ⟨⌊L (e j)⌋ - ⌊L (e ⟨0, by omega⟩)⌋ + 1, ?_⟩
        push_cast; linarith
    rcases hdiff_int with ⟨k, hk⟩
    rw [hk, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨ho0, ho1⟩]
  -- Apply Part 2 (minimal_cover_cap_ineq)
  have hpart2 := minimal_cover_cap_ineq m next (fun j => w (e j)) o cap ho_sum
  -- Lower bound LHS using min (w α) cap - w α ≤ 0
  have hlhs_le : ∑ α : Fin N, (min (w α) cap - w α) ≤ ∑ j : Fin m, (min (w (e j)) cap - w (e j)) := by
    have himg : ∑ j : Fin m, (min (w (e j)) cap - w (e j)) =
        ∑ α ∈ Finset.univ.image e, (min (w α) cap - w α) :=
      (Finset.sum_image (f := fun α => min (w α) cap - w α) (g := e) (fun a _ b _ h => he_inj h)).symm
    rw [himg]
    have hnonpos : ∀ α : Fin N, min (w α) cap - w α ≤ 0 := fun α => by linarith [min_le_left (w α) cap]
    have hcomp : ∑ α : Fin N, (min (w α) cap - w α) =
        (∑ α ∈ Finset.univ.image e, (min (w α) cap - w α)) +
        ∑ α ∈ Finset.univ \ Finset.univ.image e, (min (w α) cap - w α) :=
      (Finset.sum_sdiff (Finset.subset_univ _)).symm.trans (by ring)
    have hrest_le : ∑ α ∈ Finset.univ \ Finset.univ.image e, (min (w α) cap - w α) ≤ 0 :=
      Finset.sum_nonpos (fun α _ => hnonpos α)
    linarith
  -- Upper bound RHS using phi and injectivity of j ↦ (e j, e (next j))
  have hrhs_le :
      (∑ j : Fin m, max 0 ((min (w (e j)) cap + min (w (e (next j))) cap) / 2 - o j)) ≤
      ∑ α : Fin N, ∑ β : Fin N,
        if sl α ≠ sl β then phi (w α) (w β) cap ((L α + w α) - L β) else 0 := by
    let F : Fin N × Fin N → ℝ := fun p =>
      if sl p.1 ≠ sl p.2 then phi (w p.1) (w p.2) cap ((L p.1 + w p.1) - L p.2) else 0
    have hF_nn : ∀ p : Fin N × Fin N, 0 ≤ F p := fun p => by
      dsimp only [F]; split_ifs
      · exact phi_nonneg _ _ _ _
      · exact le_rfl
    have hterm_eq : ∀ j : Fin m,
        max 0 ((min (w (e j)) cap + min (w (e (next j))) cap) / 2 - o j) = F (e j, e (next j)) := by
      intro j
      dsimp only [F]
      split_ifs with h
      · unfold phi
        rw [hfract_eq j]
        split_ifs with h2
        · rfl
        · exact False.elim (h2 (ho_le_min j))
      · exact False.elim (h (hsl_ne j))
    have hpair_inj : Function.Injective (fun j : Fin m => (e j, e (next j))) := fun j₁ j₂ h =>
      he_inj (congrArg Prod.fst h)
    calc ∑ j : Fin m, max 0 ((min (w (e j)) cap + min (w (e (next j))) cap) / 2 - o j)
        = ∑ j : Fin m, F (e j, e (next j)) := Finset.sum_congr rfl (fun j _ => hterm_eq j)
      _ = ∑ p ∈ Finset.univ.image (fun j : Fin m => (e j, e (next j))), F p :=
          (Finset.sum_image (fun a _ b _ h => hpair_inj h)).symm
      _ ≤ ∑ p : Fin N × Fin N, F p := Finset.sum_le_univ_sum_of_nonneg hF_nn
      _ = ∑ α : Fin N, ∑ β : Fin N, F (α, β) := Fintype.sum_prod_type F
  exact ⟨hsum_ge1, by linarith⟩


/-! ### Section 6: Orbit averaging via Part 1, IVT, and final measure bound -/

private lemma phi_intervalIntegrable_unit {w₁ w₂ cap : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hw₁1 : w₁ < 1) (_hw₂1 : w₂ < 1) :
    IntervalIntegrable (phi w₁ w₂ cap) MeasureTheory.volume 0 1 ∧
    ∫ u in (0 : ℝ)..1, phi w₁ w₂ cap u =
      ∫ o in (0 : ℝ)..min w₁ w₂, max 0 ((min w₁ cap + min w₂ cap) / 2 - o) := by
  set m := min w₁ w₂
  have hm0 : 0 < m := lt_min hw₁ hw₂
  have hm1 : m < 1 := lt_of_le_of_lt (min_le_left _ _) hw₁1
  have h1_ae : Set.EqOn (phi w₁ w₂ cap) (fun o => max 0 ((min w₁ cap + min w₂ cap) / 2 - o)) (Set.Ioo 0 m) := by
    intro u hu
    have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu.1.le, hu.2.trans hm1⟩
    unfold phi
    rw [hfr]
    have hle : u ≤ min w₁ w₂ := hu.2.le
    simp only [hle, ↓reduceIte]
  have h2_ae : Set.EqOn (phi w₁ w₂ cap) (fun _ => (0 : ℝ)) (Set.Ioo m 1) := by
    intro u hu
    have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨(hm0.trans hu.1).le, hu.2⟩
    unfold phi
    rw [hfr]
    have hgt : ¬ u ≤ min w₁ w₂ := not_le.mpr hu.1
    simp only [hgt, ↓reduceIte]
  have hint1_c : IntervalIntegrable (fun o : ℝ => max 0 ((min w₁ cap + min w₂ cap) / 2 - o))
      MeasureTheory.volume 0 m :=
    (continuous_const.max (continuous_const.sub continuous_id)).intervalIntegrable 0 m
  have hint1 : IntervalIntegrable (phi w₁ w₂ cap) MeasureTheory.volume 0 m := by
    refine hint1_c.congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_uIoc hm0.le] with u hu
    exact (h1_ae hu).symm
  have hint2 : IntervalIntegrable (phi w₁ w₂ cap) MeasureTheory.volume m 1 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_uIoc hm1.le] with u hu
    exact (h2_ae hu).symm
  refine ⟨hint1.trans hint2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : ∫ u in (0 : ℝ)..m, phi w₁ w₂ cap u =
      ∫ o in (0 : ℝ)..m, max 0 ((min w₁ cap + min w₂ cap) / 2 - o) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mp (ae_mem_Ioo_of_uIoc hm0.le)
    filter_upwards [hae] with u hu hmem
    exact h1_ae (hu hmem)
  have hI2 : ∫ u in m..1, phi w₁ w₂ cap u = 0 := by
    have h := intervalIntegral.integral_congr_ae (μ := MeasureTheory.volume) (a := m) (b := 1)
      (f := phi w₁ w₂ cap) (g := fun _ => (0 : ℝ)) (by
        have hae := (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mp (ae_mem_Ioo_of_uIoc hm1.le)
        filter_upwards [hae] with u hu hmem
        exact h2_ae (hu hmem))
    rw [h, intervalIntegral.integral_zero]
  rw [hI1, hI2, add_zero]

private lemma periodic_intervalIntegrable {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf01 : IntervalIntegrable f MeasureTheory.volume 0 1) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  have hstep : ∀ k : ℤ, IntervalIntegrable f MeasureTheory.volume (k : ℝ) ((k + 1 : ℤ) : ℝ) := by
    intro k
    have h := hf01.comp_sub_right (k : ℝ)
    have hfun : (fun x => f (x - (k : ℝ))) = f := by
      funext x
      have h1 : x = (x - (k : ℝ)) + (k : ℤ) • (1 : ℝ) := by simp
      conv_rhs => rw [h1]
      exact (hf_per.zsmul k (x - (k : ℝ))).symm
    rw [hfun] at h
    have hcomm : (1 : ℝ) + (k : ℝ) = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    simpa [hcomm] using h
  have hnat : ∀ (k : ℤ) (m : ℕ), IntervalIntegrable f MeasureTheory.volume (k : ℝ) ((k + (m : ℤ) : ℤ) : ℝ) := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : ((k + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) = ((k + (m : ℤ) + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [h1]
      exact ih.trans (hstep (k + (m : ℤ)))
  set lo : ℤ := ⌊min a b⌋
  set hi : ℤ := ⌈max a b⌉
  have hlo_le_hi : lo ≤ hi := by
    have h1 : (lo : ℝ) ≤ min a b := Int.floor_le _
    have h2 : max a b ≤ (hi : ℝ) := Int.le_ceil _
    have h3 : (lo : ℝ) ≤ (hi : ℝ) := h1.trans ((min_le_max).trans h2)
    exact_mod_cast h3
  set m : ℕ := (hi - lo).toNat
  have hbig : IntervalIntegrable f MeasureTheory.volume (lo : ℝ) (hi : ℝ) := by
    have hhi : hi = lo + (m : ℤ) := by omega
    rw [hhi]
    exact hnat lo m
  have hsub : Set.uIcc a b ⊆ Set.uIcc (lo : ℝ) (hi : ℝ) := by
    rw [Set.uIcc, Set.uIcc_of_le (by exact_mod_cast hlo_le_hi)]
    exact Set.Icc_subset_Icc (Int.floor_le _) (Int.le_ceil _)
  exact hbig.mono_set hsub

private lemma orbit_residue_sum {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (F : ℤ → ℝ) (hF : ∀ z : ℤ, F (z + (Nat.lcm q₁ q₂ : ℤ)) = F z) :
    let g := Nat.gcd q₁ q₂
    let L := Nat.lcm q₁ q₂
    let a := q₁ / g
    let b := q₂ / g
    ∑ k₁ : Fin q₁, ∑ k₂ : Fin q₂, F ((k₁.val : ℤ) * (b : ℤ) - (k₂.val : ℤ) * (a : ℤ)) =
      (g : ℝ) * ∑ r : Fin L, F (r.val : ℤ) := by
  intro g L a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q₂ hq₁
  have hL_pos : 0 < L := Nat.lcm_pos hq₁ hq₂
  have hga : g * a = q₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left q₁ q₂)
  have hgb : g * b = q₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right q₁ q₂)
  have ha_pos : 0 < a := by nlinarith
  have hb_pos : 0 < b := by nlinarith
  have hLg : L * g = q₁ * q₂ := Nat.lcm_mul_gcd q₁ q₂
  have hq1b : q₁ * b = L := by nlinarith
  have hq2a : q₂ * a = L := by nlinarith
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hbez : (a : ℤ) * Int.gcdA a b + (b : ℤ) * Int.gcdB a b = 1 := by
    have h1 := Int.gcd_eq_gcd_ab (a : ℤ) (b : ℤ)
    have h2 : Int.gcd (a : ℤ) (b : ℤ) = 1 := by
      simpa [Int.gcd] using hcop
    rw [h2] at h1
    push_cast at h1
    linarith
  have hF_mod : ∀ z₁ z₂ : ℤ, (L : ℤ) ∣ (z₁ - z₂) → F z₁ = F z₂ := by
    intro z₁ z₂ ⟨k, hk⟩
    have hz1 : z₁ = z₂ + k * (L : ℤ) := by linarith
    rw [hz1]
    have hper : ∀ m : ℤ, F (z₂ + m * (L : ℤ)) = F z₂ := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have : z₂ + ((n : ℤ) + 1) * (L : ℤ) = (z₂ + (n : ℤ) * (L : ℤ)) + (L : ℤ) := by ring
        rw [this, hF, ih]
      | pred n ih =>
        have : z₂ + (-(n : ℤ) - 1) * (L : ℤ) + (L : ℤ) = z₂ + (-(n : ℤ)) * (L : ℤ) := by ring
        rw [← hF, this, ih]
    exact hper k
  set x : ℤ := Int.gcdA a b
  set y : ℤ := Int.gcdB a b
  let toK1 : Fin L × Fin g → Fin q₁ := fun p =>
    ⟨(((p.1.val : ℤ) * y + (p.2.val : ℤ) * (a : ℤ)) % (q₁ : ℤ)).toNat, by
      have hnn := Int.emod_nonneg ((p.1.val : ℤ) * y + (p.2.val : ℤ) * (a : ℤ)) (Nat.cast_ne_zero.mpr hq₁.ne')
      have hlt := Int.emod_lt_of_pos ((p.1.val : ℤ) * y + (p.2.val : ℤ) * (a : ℤ)) (Nat.cast_pos.mpr hq₁)
      omega⟩
  let toK2 : Fin L × Fin g → Fin q₂ := fun p =>
    ⟨(((p.1.val : ℤ) * (-x) + (p.2.val : ℤ) * (b : ℤ)) % (q₂ : ℤ)).toNat, by
      have hnn := Int.emod_nonneg ((p.1.val : ℤ) * (-x) + (p.2.val : ℤ) * (b : ℤ)) (Nat.cast_ne_zero.mpr hq₂.ne')
      have hlt := Int.emod_lt_of_pos ((p.1.val : ℤ) * (-x) + (p.2.val : ℤ) * (b : ℤ)) (Nat.cast_pos.mpr hq₂)
      omega⟩
  let Φ : Fin L × Fin g → Fin q₁ × Fin q₂ := fun p => (toK1 p, toK2 p)
  have hΦ_mod : ∀ p : Fin L × Fin g,
      (L : ℤ) ∣ (((toK1 p).val : ℤ) * (b : ℤ) - ((toK2 p).val : ℤ) * (a : ℤ) - (p.1.val : ℤ)) := by
    intro p
    set z1 : ℤ := (p.1.val : ℤ) * y + (p.2.val : ℤ) * (a : ℤ)
    set z2 : ℤ := (p.1.val : ℤ) * (-x) + (p.2.val : ℤ) * (b : ℤ)
    have hk1_eq : ((toK1 p).val : ℤ) = z1 % (q₁ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z1 (Nat.cast_ne_zero.mpr hq₁.ne'))
    have hk2_eq : ((toK2 p).val : ℤ) = z2 % (q₂ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z2 (Nat.cast_ne_zero.mpr hq₂.ne'))
    have hz1_mod : z1 % (q₁ : ℤ) = z1 - (q₁ : ℤ) * (z1 / (q₁ : ℤ)) := by
      have := Int.mul_ediv_add_emod z1 (q₁ : ℤ); omega
    have hz2_mod : z2 % (q₂ : ℤ) = z2 - (q₂ : ℤ) * (z2 / (q₂ : ℤ)) := by
      have := Int.mul_ediv_add_emod z2 (q₂ : ℤ); omega
    rw [hk1_eq, hk2_eq, hz1_mod, hz2_mod]
    have hcomb : z1 * (b : ℤ) - z2 * (a : ℤ) = (p.1.val : ℤ) := by
      dsimp only [z1, z2]
      have : ((p.1.val : ℤ) * y + (p.2.val : ℤ) * (a : ℤ)) * (b : ℤ) -
          ((p.1.val : ℤ) * (-x) + (p.2.val : ℤ) * (b : ℤ)) * (a : ℤ) =
          (p.1.val : ℤ) * ((a : ℤ) * x + (b : ℤ) * y) := by ring
      rw [this, hbez, mul_one]
    have hL1 : (q₁ : ℤ) * (b : ℤ) = (L : ℤ) := by exact_mod_cast hq1b
    have hL2 : (q₂ : ℤ) * (a : ℤ) = (L : ℤ) := by exact_mod_cast hq2a
    refine ⟨-(z1 / (q₁ : ℤ)) + (z2 / (q₂ : ℤ)), ?_⟩
    linear_combination hcomb - (z1 / (q₁ : ℤ)) * hL1 + (z2 / (q₂ : ℤ)) * hL2
  have hΦ_inj : Function.Injective Φ := by
    intro p₁ p₂ h
    have h1 : toK1 p₁ = toK1 p₂ := congrArg Prod.fst h
    have h2 : toK2 p₁ = toK2 p₂ := congrArg Prod.snd h
    have hr_dvd : (L : ℤ) ∣ ((p₁.1.val : ℤ) - (p₂.1.val : ℤ)) := by
      rcases hΦ_mod p₁ with ⟨c₁, hc₁⟩
      rcases hΦ_mod p₂ with ⟨c₂, hc₂⟩
      rw [h1, h2] at hc₁
      exact ⟨c₂ - c₁, by linarith⟩
    have hr_eq : p₁.1 = p₂.1 := by
      ext
      rcases hr_dvd with ⟨c, hc⟩
      have h1lt : (p₁.1.val : ℤ) < (L : ℤ) := by exact_mod_cast p₁.1.isLt
      have h2lt : (p₂.1.val : ℤ) < (L : ℤ) := by exact_mod_cast p₂.1.isLt
      have hL_z : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL_pos
      have hc0 : c = 0 := by nlinarith only [hc, h1lt, h2lt, hL_z]
      subst hc0
      omega
    have ht_dvd : (q₁ : ℤ) ∣ (((p₁.2.val : ℤ) - (p₂.2.val : ℤ)) * (a : ℤ)) := by
      have hmod_eq : ((p₁.1.val : ℤ) * y + (p₁.2.val : ℤ) * (a : ℤ)) % (q₁ : ℤ) =
          ((p₂.1.val : ℤ) * y + (p₂.2.val : ℤ) * (a : ℤ)) % (q₁ : ℤ) := by
        have hval := congrArg Fin.val h1
        dsimp only [toK1] at hval
        have hnn1 := Int.emod_nonneg ((p₁.1.val : ℤ) * y + (p₁.2.val : ℤ) * (a : ℤ)) (Nat.cast_ne_zero.mpr hq₁.ne')
        have hnn2 := Int.emod_nonneg ((p₂.1.val : ℤ) * y + (p₂.2.val : ℤ) * (a : ℤ)) (Nat.cast_ne_zero.mpr hq₁.ne')
        omega
      rw [hr_eq] at hmod_eq
      have hdiv1 := Int.mul_ediv_add_emod ((p₂.1.val : ℤ) * y + (p₁.2.val : ℤ) * (a : ℤ)) (q₁ : ℤ)
      have hdiv2 := Int.mul_ediv_add_emod ((p₂.1.val : ℤ) * y + (p₂.2.val : ℤ) * (a : ℤ)) (q₁ : ℤ)
      refine ⟨((p₂.1.val : ℤ) * y + (p₁.2.val : ℤ) * (a : ℤ)) / (q₁ : ℤ) -
        ((p₂.1.val : ℤ) * y + (p₂.2.val : ℤ) * (a : ℤ)) / (q₁ : ℤ), ?_⟩
      linear_combination hdiv2 - hdiv1 + hmod_eq
    have ht_eq : p₁.2 = p₂.2 := by
      ext
      rcases ht_dvd with ⟨c, hc⟩
      have hq1_z : (q₁ : ℤ) = (g : ℤ) * (a : ℤ) := by exact_mod_cast hga.symm
      rw [hq1_z] at hc
      have ha_z : (a : ℤ) ≠ 0 := by exact_mod_cast ha_pos.ne'
      have hg_dvd : (p₁.2.val : ℤ) - (p₂.2.val : ℤ) = (g : ℤ) * c := by
        apply mul_right_cancel₀ ha_z; linarith
      have h1lt : (p₁.2.val : ℤ) < (g : ℤ) := by exact_mod_cast p₁.2.isLt
      have h2lt : (p₂.2.val : ℤ) < (g : ℤ) := by exact_mod_cast p₂.2.isLt
      have hg_z : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
      have hc0 : c = 0 := by nlinarith only [hg_dvd, h1lt, h2lt, hg_z]
      subst hc0
      omega
    exact Prod.ext hr_eq ht_eq
  have hΦ_bij : Function.Bijective Φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hΦ_inj, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact hLg
  let eΦ : Fin L × Fin g ≃ Fin q₁ × Fin q₂ := Equiv.ofBijective Φ hΦ_bij
  calc ∑ k₁ : Fin q₁, ∑ k₂ : Fin q₂, F ((k₁.val : ℤ) * (b : ℤ) - (k₂.val : ℤ) * (a : ℤ))
      = ∑ p : Fin q₁ × Fin q₂, F ((p.1.val : ℤ) * (b : ℤ) - (p.2.val : ℤ) * (a : ℤ)) :=
        (Fintype.sum_prod_type (fun p : Fin q₁ × Fin q₂ =>
          F ((p.1.val : ℤ) * (b : ℤ) - (p.2.val : ℤ) * (a : ℤ)))).symm
    _ = ∑ p : Fin L × Fin g, F (((eΦ p).1.val : ℤ) * (b : ℤ) - ((eΦ p).2.val : ℤ) * (a : ℤ)) :=
        (Equiv.sum_comp eΦ _).symm
    _ = ∑ p : Fin L × Fin g, F (p.1.val : ℤ) :=
        Finset.sum_congr rfl (fun p _ => hF_mod _ _ (hΦ_mod p))
    _ = ∑ r : Fin L, ∑ _t : Fin g, F (r.val : ℤ) := Fintype.sum_prod_type _
    _ = ∑ r : Fin L, (g : ℝ) * F (r.val : ℤ) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (g : ℝ) * ∑ r : Fin L, F (r.val : ℤ) := (Finset.mul_sum _ _ _).symm

private lemma periodic_step_sum {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf01 : IntervalIntegrable f MeasureTheory.volume 0 1)
    (L : ℕ) (hL : 0 < L) (c₀ : ℝ) (M : ℤ) :
    ∑ r : Fin L, ∫ u in (c₀ + (r.val : ℝ) / (L : ℝ))..(c₀ + ((r.val + M : ℤ) : ℝ) / (L : ℝ)), f u =
      (M : ℝ) * ∫ u in (0 : ℝ)..1, f u := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hint : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    periodic_intervalIntegrable hf_per hf01
  have hper_int : ∀ (a b : ℝ) (k : ℤ),
      ∫ u in (a + (k : ℝ))..(b + (k : ℝ)), f u = ∫ u in a..b, f u := by
    intro a b k
    have h1 := intervalIntegral.integral_comp_add_right f (k : ℝ) (a := a) (b := b)
    have hfun : (fun x => f (x + (k : ℝ))) = f := by
      funext x
      have : x + (k : ℝ) = x + k • (1 : ℝ) := by simp
      rw [this]
      exact hf_per.zsmul k x
    rw [hfun] at h1
    exact h1.symm
  have hstep1 : ∀ shift : ℤ,
      ∑ r : Fin L, ∫ u in (c₀ + ((r.val + shift : ℤ) : ℝ) / (L : ℝ))..
        (c₀ + ((r.val + shift + 1 : ℤ) : ℝ) / (L : ℝ)), f u =
      ∫ u in (0 : ℝ)..1, f u := by
    intro shift
    have hterm_per : ∀ z : ℤ,
        ∫ u in (c₀ + ((z + (L : ℤ) : ℤ) : ℝ) / (L : ℝ))..
          (c₀ + ((z + (L : ℤ) + 1 : ℤ) : ℝ) / (L : ℝ)), f u =
        ∫ u in (c₀ + (z : ℝ) / (L : ℝ))..(c₀ + ((z + 1 : ℤ) : ℝ) / (L : ℝ)), f u := by
      intro z
      have h1 : c₀ + ((z + (L : ℤ) : ℤ) : ℝ) / (L : ℝ) = (c₀ + (z : ℝ) / (L : ℝ)) + (1 : ℤ) := by
        push_cast; field_simp [hLr.ne']; ring
      have h2 : c₀ + ((z + (L : ℤ) + 1 : ℤ) : ℝ) / (L : ℝ) =
          (c₀ + ((z + 1 : ℤ) : ℝ) / (L : ℝ)) + (1 : ℤ) := by
        push_cast; field_simp [hLr.ne']; ring
      rw [h1, h2]
      exact hper_int _ _ 1
    have hterm_mod : ∀ z₁ z₂ : ℤ, (L : ℤ) ∣ (z₁ - z₂) →
        ∫ u in (c₀ + (z₁ : ℝ) / (L : ℝ))..(c₀ + ((z₁ + 1 : ℤ) : ℝ) / (L : ℝ)), f u =
        ∫ u in (c₀ + (z₂ : ℝ) / (L : ℝ))..(c₀ + ((z₂ + 1 : ℤ) : ℝ) / (L : ℝ)), f u := by
      intro z₁ z₂ ⟨k, hk⟩
      have h1 : c₀ + (z₁ : ℝ) / (L : ℝ) = (c₀ + (z₂ : ℝ) / (L : ℝ)) + (k : ℝ) := by
        have hz : (z₁ : ℝ) = (z₂ : ℝ) + (L : ℝ) * (k : ℝ) := by
          have : z₁ = z₂ + (L : ℤ) * k := by linarith
          exact_mod_cast this
        rw [hz]; field_simp [hLr.ne']; ring
      have h2 : c₀ + ((z₁ + 1 : ℤ) : ℝ) / (L : ℝ) = (c₀ + ((z₂ + 1 : ℤ) : ℝ) / (L : ℝ)) + (k : ℝ) := by
        have hz : ((z₁ + 1 : ℤ) : ℝ) = ((z₂ + 1 : ℤ) : ℝ) + (L : ℝ) * (k : ℝ) := by
          have : z₁ + 1 = (z₂ + 1) + (L : ℤ) * k := by linarith
          exact_mod_cast this
        rw [hz]; field_simp [hLr.ne']; ring
      rw [h1, h2]
      exact hper_int _ _ k
    let rot : Fin L → Fin L := fun r =>
      ⟨(((r.val : ℤ) + shift) % (L : ℤ)).toNat, by
        have hnn := Int.emod_nonneg ((r.val : ℤ) + shift) (Nat.cast_ne_zero.mpr hL.ne')
        have hlt := Int.emod_lt_of_pos ((r.val : ℤ) + shift) (Nat.cast_pos.mpr hL)
        omega⟩
    have hrot_inj : Function.Injective rot := by
      intro r₁ r₂ h
      have hval := congrArg Fin.val h
      dsimp only [rot] at hval
      have hnn1 := Int.emod_nonneg ((r₁.val : ℤ) + shift) (Nat.cast_ne_zero.mpr hL.ne')
      have hnn2 := Int.emod_nonneg ((r₂.val : ℤ) + shift) (Nat.cast_ne_zero.mpr hL.ne')
      have hmod : ((r₁.val : ℤ) + shift) % (L : ℤ) = ((r₂.val : ℤ) + shift) % (L : ℤ) := by omega
      have hdiv1 := Int.mul_ediv_add_emod ((r₁.val : ℤ) + shift) (L : ℤ)
      have hdiv2 := Int.mul_ediv_add_emod ((r₂.val : ℤ) + shift) (L : ℤ)
      have h1lt : (r₁.val : ℤ) < (L : ℤ) := by exact_mod_cast r₁.isLt
      have h2lt : (r₂.val : ℤ) < (L : ℤ) := by exact_mod_cast r₂.isLt
      have hqeq : ((r₁.val : ℤ) + shift) / (L : ℤ) = ((r₂.val : ℤ) + shift) / (L : ℤ) := by nlinarith
      have hreq : (r₁.val : ℤ) = (r₂.val : ℤ) := by rw [hqeq] at hdiv1; linarith
      ext; exact_mod_cast hreq
    have hrot_bij : Function.Bijective rot :=
      (Fintype.bijective_iff_injective_and_card rot).mpr ⟨hrot_inj, rfl⟩
    let erot : Fin L ≃ Fin L := Equiv.ofBijective rot hrot_bij
    have hsum_rot :
        ∑ r : Fin L, ∫ u in (c₀ + ((r.val + shift : ℤ) : ℝ) / (L : ℝ))..
          (c₀ + ((r.val + shift + 1 : ℤ) : ℝ) / (L : ℝ)), f u =
        ∑ r : Fin L, ∫ u in (c₀ + (r.val : ℝ) / (L : ℝ))..
          (c₀ + ((r.val + 1 : ℤ) : ℝ) / (L : ℝ)), f u := by
      calc ∑ r : Fin L, ∫ u in (c₀ + ((r.val + shift : ℤ) : ℝ) / (L : ℝ))..
            (c₀ + ((r.val + shift + 1 : ℤ) : ℝ) / (L : ℝ)), f u
          = ∑ r : Fin L, ∫ u in (c₀ + ((erot r).val : ℝ) / (L : ℝ))..
              (c₀ + (((erot r).val + 1 : ℤ) : ℝ) / (L : ℝ)), f u := by
            refine Finset.sum_congr rfl (fun r _ => hterm_mod _ _ ?_)
            have hrot_z : ((erot r).val : ℤ) = ((r.val : ℤ) + shift) % (L : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hL.ne'))
            have hdiv := Int.mul_ediv_add_emod ((r.val : ℤ) + shift) (L : ℤ)
            exact ⟨((r.val : ℤ) + shift) / (L : ℤ), by linarith⟩
        _ = ∑ r : Fin L, ∫ u in (c₀ + (r.val : ℝ) / (L : ℝ))..
              (c₀ + ((r.val + 1 : ℤ) : ℝ) / (L : ℝ)), f u :=
            Equiv.sum_comp erot (fun r : Fin L =>
              ∫ u in (c₀ + (r.val : ℝ) / (L : ℝ))..(c₀ + ((r.val + 1 : ℤ) : ℝ) / (L : ℝ)), f u)
    rw [hsum_rot]
    have htelescope : ∀ k : ℕ,
        ∑ r ∈ Finset.range k, ∫ u in (c₀ + (r : ℝ) / (L : ℝ))..(c₀ + ((r + 1 : ℕ) : ℝ) / (L : ℝ)), f u =
        ∫ u in c₀..(c₀ + (k : ℝ) / (L : ℝ)), f u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih,
          intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    have hfin : ∑ r : Fin L, ∫ u in (c₀ + (r.val : ℝ) / (L : ℝ))..(c₀ + ((r.val + 1 : ℤ) : ℝ) / (L : ℝ)), f u =
        ∑ r ∈ Finset.range L, ∫ u in (c₀ + (r : ℝ) / (L : ℝ))..(c₀ + ((r + 1 : ℕ) : ℝ) / (L : ℝ)), f u := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun r _ => by push_cast; rfl)
    rw [hfin, htelescope L, div_self hLr.ne']
    simpa using hf_per.intervalIntegral_add_eq c₀ 0
  have hnat : ∀ m : ℕ,
      ∑ r : Fin L, ∫ u in (c₀ + (r.val : ℝ) / (L : ℝ))..(c₀ + ((r.val + (m : ℤ) : ℤ) : ℝ) / (L : ℝ)), f u =
        (m : ℝ) * ∫ u in (0 : ℝ)..1, f u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : ∀ r : Fin L,
          ∫ u in (c₀ + (r.val : ℝ) / (L : ℝ))..(c₀ + ((r.val + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (L : ℝ)), f u =
          (∫ u in (c₀ + (r.val : ℝ) / (L : ℝ))..(c₀ + ((r.val + (m : ℤ) : ℤ) : ℝ) / (L : ℝ)), f u) +
          (∫ u in (c₀ + ((r.val + (m : ℤ) : ℤ) : ℝ) / (L : ℝ))..
            (c₀ + ((r.val + (m : ℤ) + 1 : ℤ) : ℝ) / (L : ℝ)), f u) := by
        intro r
        have h1 : (r.val : ℤ) + ((m + 1 : ℕ) : ℤ) = (r.val : ℤ) + (m : ℤ) + 1 := by omega
        rw [h1]
        exact (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
      simp_rw [hsplit, Finset.sum_add_distrib, ih, hstep1 (m : ℤ)]
      push_cast; ring
  rcases le_or_gt 0 M with hM | hM
  · set m : ℕ := M.toNat
    have hm : (m : ℤ) = M := Int.toNat_of_nonneg hM
    rw [← hm]
    exact_mod_cast hnat m
  · set m : ℕ := (-M).toNat
    have hm : (m : ℤ) = -M := Int.toNat_of_nonneg (by omega)
    have hneg : M = -(m : ℤ) := by omega
    rw [hneg]
    have hsym : ∀ r : Fin L,
        ∫ u in (c₀ + (r.val : ℝ) / (L : ℝ))..(c₀ + ((r.val + -(m : ℤ) : ℤ) : ℝ) / (L : ℝ)), f u =
        -(∫ u in (c₀ + ((r.val - (m : ℤ) : ℤ) : ℝ) / (L : ℝ))..
          (c₀ + (((r.val - (m : ℤ)) + (m : ℤ) : ℤ) : ℝ) / (L : ℝ)), f u) := by
      intro r
      have h1 : (r.val : ℤ) + -(m : ℤ) = (r.val : ℤ) - (m : ℤ) := by ring
      have h2 : (r.val : ℤ) - (m : ℤ) + (m : ℤ) = (r.val : ℤ) := by ring
      rw [h1, h2]
      simp only [Int.cast_natCast]
      exact intervalIntegral.integral_symm _ _
    simp_rw [hsym, Finset.sum_neg_distrib]
    -- Reindex by shifting c₀ → c₀ - m / L
    have hshift :
        ∑ r : Fin L, ∫ u in (c₀ + ((r.val - (m : ℤ) : ℤ) : ℝ) / (L : ℝ))..
          (c₀ + (((r.val - (m : ℤ)) + (m : ℤ) : ℤ) : ℝ) / (L : ℝ)), f u =
        ∑ r : Fin L, ∫ u in ((c₀ - (m : ℝ) / (L : ℝ)) + (r.val : ℝ) / (L : ℝ))..
          ((c₀ - (m : ℝ) / (L : ℝ)) + ((r.val + (m : ℤ) : ℤ) : ℝ) / (L : ℝ)), f u := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have h1 : c₀ + ((r.val - (m : ℤ) : ℤ) : ℝ) / (L : ℝ) =
          (c₀ - (m : ℝ) / (L : ℝ)) + (r.val : ℝ) / (L : ℝ) := by
        push_cast; ring
      have h2 : c₀ + (((r.val - (m : ℤ)) + (m : ℤ) : ℤ) : ℝ) / (L : ℝ) =
          (c₀ - (m : ℝ) / (L : ℝ)) + ((r.val + (m : ℤ) : ℤ) : ℝ) / (L : ℝ) := by
        push_cast; ring
      rw [h1, h2]
    rw [hshift]
    have hnat' : ∑ r : Fin L, ∫ u in ((c₀ - (m : ℝ) / (L : ℝ)) + (r.val : ℝ) / (L : ℝ))..
        ((c₀ - (m : ℝ) / (L : ℝ)) + ((r.val + (m : ℤ) : ℤ) : ℝ) / (L : ℝ)), f u =
        (m : ℝ) * ∫ u in (0 : ℝ)..1, f u := by
      -- Apply the same induction with c₀' = c₀ - m / L
      set c₀' := c₀ - (m : ℝ) / (L : ℝ)
      have hstep1' : ∀ shift : ℤ,
          ∑ r : Fin L, ∫ u in (c₀' + ((r.val + shift : ℤ) : ℝ) / (L : ℝ))..
            (c₀' + ((r.val + shift + 1 : ℤ) : ℝ) / (L : ℝ)), f u =
          ∫ u in (0 : ℝ)..1, f u := by
        intro shift
        have hcomp : ∀ r : Fin L,
            ∫ u in (c₀' + ((r.val + shift : ℤ) : ℝ) / (L : ℝ))..
              (c₀' + ((r.val + shift + 1 : ℤ) : ℝ) / (L : ℝ)), f u =
            ∫ u in (c₀ + ((r.val + (shift - (m : ℤ)) : ℤ) : ℝ) / (L : ℝ))..
              (c₀ + ((r.val + (shift - (m : ℤ)) + 1 : ℤ) : ℝ) / (L : ℝ)), f u := by
          intro r
          have ha : c₀' + ((r.val + shift : ℤ) : ℝ) / (L : ℝ) =
              c₀ + ((r.val + (shift - (m : ℤ)) : ℤ) : ℝ) / (L : ℝ) := by
            dsimp only [c₀']; push_cast; ring
          have hb : c₀' + ((r.val + shift + 1 : ℤ) : ℝ) / (L : ℝ) =
              c₀ + ((r.val + (shift - (m : ℤ)) + 1 : ℤ) : ℝ) / (L : ℝ) := by
            dsimp only [c₀']; push_cast; ring
          rw [ha, hb]
        simp_rw [hcomp]
        exact hstep1 (shift - (m : ℤ))
      clear hshift hsym
      induction m with
      | zero => simp
      | succ k ih =>
        have hsplit : ∀ r : Fin L,
            ∫ u in (c₀' + (r.val : ℝ) / (L : ℝ))..(c₀' + ((r.val + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (L : ℝ)), f u =
            (∫ u in (c₀' + (r.val : ℝ) / (L : ℝ))..(c₀' + ((r.val + (k : ℤ) : ℤ) : ℝ) / (L : ℝ)), f u) +
            (∫ u in (c₀' + ((r.val + (k : ℤ) : ℤ) : ℝ) / (L : ℝ))..
              (c₀' + ((r.val + (k : ℤ) + 1 : ℤ) : ℝ) / (L : ℝ)), f u) := by
          intro r
          have h1 : (r.val : ℤ) + ((k + 1 : ℕ) : ℤ) = (r.val : ℤ) + (k : ℤ) + 1 := by omega
          rw [h1]
          exact (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
        simp_rw [hsplit, Finset.sum_add_distrib, ih, hstep1' (k : ℤ)]
        push_cast; ring
    rw [hnat']
    push_cast; ring

private lemma orbit_pair_integral {s₁ s₂ : ℚ} (hs : s₁ ≠ s₂)
    {w₁ w₂ cap : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₁1 : w₁ < 1) (hw₂1 : w₂ < 1) (hcap : 0 < cap)
    (c₀ : ℝ) :
    (∀ (k₁ : Fin s₁.den) (k₂ : Fin s₂.den),
      IntervalIntegrable
        (fun τ : ℝ => phi w₁ w₂ cap
          (c₀ + (k₁.val : ℝ) / (s₁.den : ℝ) - (k₂.val : ℝ) / (s₂.den : ℝ) + ((s₁ : ℝ) - (s₂ : ℝ)) * τ))
        MeasureTheory.volume 0 1) ∧
    (∑ k₁ : Fin s₁.den, ∑ k₂ : Fin s₂.den,
      ∫ τ in (0 : ℝ)..1, phi w₁ w₂ cap
        (c₀ + (k₁.val : ℝ) / (s₁.den : ℝ) - (k₂.val : ℝ) / (s₂.den : ℝ) + ((s₁ : ℝ) - (s₂ : ℝ)) * τ) =
      (s₁.den : ℝ) * (s₂.den : ℝ) * ((min w₁ cap * min w₂ cap) / 2)) := by
  set q₁ : ℕ := s₁.den
  set q₂ : ℕ := s₂.den
  have hq₁ : 0 < q₁ := s₁.pos
  have hq₂ : 0 < q₂ := s₂.pos
  have hq₁r : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
  have hq₂r : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂
  set g : ℕ := Nat.gcd q₁ q₂
  set L : ℕ := Nat.lcm q₁ q₂
  set a : ℕ := q₁ / g
  set b : ℕ := q₂ / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q₂ hq₁
  have hL_pos : 0 < L := Nat.lcm_pos hq₁ hq₂
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hga : g * a = q₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left q₁ q₂)
  have hgb : g * b = q₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right q₁ q₂)
  have hLg : L * g = q₁ * q₂ := Nat.lcm_mul_gcd q₁ q₂
  have hq1b : q₁ * b = L := by nlinarith
  have hq2a : q₂ * a = L := by nlinarith
  set M : ℤ := s₁.num * (b : ℤ) - s₂.num * (a : ℤ)
  have hdiff_eq : (s₁ : ℝ) - (s₂ : ℝ) = (M : ℝ) / (L : ℝ) := by
    have hs1 : (s₁ : ℝ) = (s₁.num : ℝ) / (q₁ : ℝ) := by rw [Rat.cast_def]
    have hs2 : (s₂ : ℝ) = (s₂.num : ℝ) / (q₂ : ℝ) := by rw [Rat.cast_def]
    have hL1 : (q₁ : ℝ) * (b : ℝ) = (L : ℝ) := by exact_mod_cast hq1b
    have hL2 : (q₂ : ℝ) * (a : ℝ) = (L : ℝ) := by exact_mod_cast hq2a
    rw [hs1, hs2]
    dsimp only [M]
    push_cast
    field_simp [hq₁r.ne', hq₂r.ne', hLr.ne']
    linear_combination -((s₁.num : ℝ) * (q₂ : ℝ) * hL1) + (q₁ : ℝ) * (s₂.num : ℝ) * hL2
  have hdiff_ne : (s₁ : ℝ) - (s₂ : ℝ) ≠ 0 := by
    intro h0
    apply hs
    have : (s₁ : ℝ) = (s₂ : ℝ) := sub_eq_zero.mp h0
    exact_mod_cast this
  have hM_ne : (M : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hdiff_eq
    exact hdiff_ne hdiff_eq
  rcases phi_intervalIntegrable_unit hw₁ hw₂ hw₁1 hw₂1 with ⟨hphi_int01, hphi_eq⟩
  have hphi_int : ∀ x y : ℝ, IntervalIntegrable (phi w₁ w₂ cap) MeasureTheory.volume x y :=
    periodic_intervalIntegrable (phi_periodic w₁ w₂ cap) hphi_int01
  have hphi_val : ∫ u in (0 : ℝ)..1, phi w₁ w₂ cap u = (min w₁ cap * min w₂ cap) / 2 := by
    rw [hphi_eq]
    have hdir := directed_integral_eq w₁ w₂ cap hw₁ hw₂ hcap
    linarith
  refine ⟨?_, ?_⟩
  · intro k₁ k₂
    set α : ℝ := c₀ + (k₁.val : ℝ) / (q₁ : ℝ) - (k₂.val : ℝ) / (q₂ : ℝ)
    have hfun : (fun τ : ℝ => phi w₁ w₂ cap (α + ((s₁ : ℝ) - (s₂ : ℝ)) * τ)) =
        (fun τ : ℝ => phi w₁ w₂ cap (((s₁ : ℝ) - (s₂ : ℝ)) * τ + α)) := by
      funext τ; ring_nf
    rw [hfun]
    have hshift_int : IntervalIntegrable (fun x => phi w₁ w₂ cap (x + α)) MeasureTheory.volume
        (((s₁ : ℝ) - (s₂ : ℝ)) * 0) (((s₁ : ℝ) - (s₂ : ℝ)) * 1) := by
      have h0 := (hphi_int (((s₁ : ℝ) - (s₂ : ℝ)) * 0 + α) (((s₁ : ℝ) - (s₂ : ℝ)) * 1 + α)).comp_add_right α
      have hlo : ((s₁ : ℝ) - (s₂ : ℝ)) * 0 + α - α = ((s₁ : ℝ) - (s₂ : ℝ)) * 0 := by ring
      have hhi : ((s₁ : ℝ) - (s₂ : ℝ)) * 1 + α - α = ((s₁ : ℝ) - (s₂ : ℝ)) * 1 := by ring
      rw [hlo, hhi] at h0
      exact h0
    have hmul := IntervalIntegrable.comp_mul_left hshift_int (c := (s₁ : ℝ) - (s₂ : ℝ))
    have h0 : ((s₁ : ℝ) - (s₂ : ℝ)) * 0 / ((s₁ : ℝ) - (s₂ : ℝ)) = 0 := by simp
    have h1 : ((s₁ : ℝ) - (s₂ : ℝ)) * 1 / ((s₁ : ℝ) - (s₂ : ℝ)) = 1 := by
      rw [mul_one, div_self hdiff_ne]
    rw [h0, h1] at hmul
    exact hmul
  · have hcomp_eq : ∀ (k₁ : Fin q₁) (k₂ : Fin q₂),
        ∫ τ in (0 : ℝ)..1, phi w₁ w₂ cap
          (c₀ + (k₁.val : ℝ) / (q₁ : ℝ) - (k₂.val : ℝ) / (q₂ : ℝ) + ((s₁ : ℝ) - (s₂ : ℝ)) * τ) =
        ((M : ℝ) / (L : ℝ))⁻¹ *
          ∫ u in (c₀ + (((k₁.val : ℤ) * (b : ℤ) - (k₂.val : ℤ) * (a : ℤ) : ℤ) : ℝ) / (L : ℝ))..
            (c₀ + (((k₁.val : ℤ) * (b : ℤ) - (k₂.val : ℤ) * (a : ℤ) + M : ℤ) : ℝ) / (L : ℝ)),
            phi w₁ w₂ cap u := by
      intro k₁ k₂
      set α : ℝ := c₀ + (k₁.val : ℝ) / (q₁ : ℝ) - (k₂.val : ℝ) / (q₂ : ℝ)
      have hα_eq : α = c₀ + (((k₁.val : ℤ) * (b : ℤ) - (k₂.val : ℤ) * (a : ℤ) : ℤ) : ℝ) / (L : ℝ) := by
        dsimp only [α]
        have hL1 : (q₁ : ℝ) * (b : ℝ) = (L : ℝ) := by exact_mod_cast hq1b
        have hL2 : (q₂ : ℝ) * (a : ℝ) = (L : ℝ) := by exact_mod_cast hq2a
        push_cast
        field_simp [hq₁r.ne', hq₂r.ne', hLr.ne']
        linear_combination -((k₁.val : ℝ) * (q₂ : ℝ) * hL1) + (q₁ : ℝ) * (k₂.val : ℝ) * hL2
      have hfun : (fun τ : ℝ => phi w₁ w₂ cap (α + ((s₁ : ℝ) - (s₂ : ℝ)) * τ)) =
          (fun τ : ℝ => phi w₁ w₂ cap (((M : ℝ) / (L : ℝ)) * τ + α)) := by
        funext τ; rw [hdiff_eq]; ring_nf
      rw [hfun, intervalIntegral.integral_comp_mul_add (fun u => phi w₁ w₂ cap u) (div_ne_zero hM_ne hLr.ne')]
      simp only [mul_zero, zero_add, mul_one, smul_eq_mul]
      rw [hα_eq]
      have hhi : (M : ℝ) / (L : ℝ) + (c₀ + (((k₁.val : ℤ) * (b : ℤ) - (k₂.val : ℤ) * (a : ℤ) : ℤ) : ℝ) / (L : ℝ)) =
          c₀ + (((k₁.val : ℤ) * (b : ℤ) - (k₂.val : ℤ) * (a : ℤ) + M : ℤ) : ℝ) / (L : ℝ) := by
        push_cast; ring
      rw [hhi]
    simp_rw [hcomp_eq, ← Finset.mul_sum]
    let F : ℤ → ℝ := fun z =>
      ∫ u in (c₀ + (z : ℝ) / (L : ℝ))..(c₀ + ((z + M : ℤ) : ℝ) / (L : ℝ)), phi w₁ w₂ cap u
    have hF_per : ∀ z : ℤ, F (z + (L : ℤ)) = F z := by
      intro z
      dsimp only [F]
      have h1 : c₀ + ((z + (L : ℤ) : ℤ) : ℝ) / (L : ℝ) = (c₀ + (z : ℝ) / (L : ℝ)) + 1 := by
        push_cast; field_simp [hLr.ne']; ring
      have h2 : c₀ + (((z + (L : ℤ) + M : ℤ) : ℤ) : ℝ) / (L : ℝ) =
          (c₀ + ((z + M : ℤ) : ℝ) / (L : ℝ)) + 1 := by
        push_cast; field_simp [hLr.ne']; ring
      rw [h1, h2]
      have hcomp := intervalIntegral.integral_comp_add_right (phi w₁ w₂ cap) 1
        (a := c₀ + (z : ℝ) / (L : ℝ)) (b := c₀ + ((z + M : ℤ) : ℝ) / (L : ℝ))
      have hfun : (fun x => phi w₁ w₂ cap (x + 1)) = phi w₁ w₂ cap := by
        funext x; exact phi_periodic w₁ w₂ cap x
      rw [hfun] at hcomp
      exact hcomp.symm
    have hsum1 := orbit_residue_sum hq₁ hq₂ F hF_per
    have hsum2 := periodic_step_sum (phi_periodic w₁ w₂ cap) hphi_int01 L hL_pos c₀ M
    change ((M : ℝ) / (L : ℝ))⁻¹ * ∑ k₁ : Fin q₁, ∑ k₂ : Fin q₂,
      F ((k₁.val : ℤ) * (b : ℤ) - (k₂.val : ℤ) * (a : ℤ)) = _
    rw [hsum1]
    dsimp only [F]
    simp only [Int.cast_natCast]
    rw [hsum2, hphi_val]
    have hLgr : (L : ℝ) * (g : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by exact_mod_cast hLg
    field_simp [hM_ne, hLr.ne']
    nlinarith

private lemma same_slope_disjoint_arcs {q : ℕ} (hq : 0 < q) {y₀ : ℝ} {M : List (ℝ × ℝ)}
    (hMb : ∀ p ∈ M, y₀ < p.1 ∧ p.1 < p.2 ∧ p.2 < y₀ + 1 / (q : ℝ))
    (hMsep : List.Pairwise (fun a b : ℝ × ℝ => a.2 < b.1) M)
    {j₁ j₂ : Fin M.length} {k₁ k₂ : Fin q} (hne : j₁ ≠ j₂ ∨ k₁ ≠ k₂)
    (shift y : ℝ) :
    ¬ (inArc ((M[j₁.val]).1 + (k₁.val : ℝ) / (q : ℝ) + shift)
        ((M[j₁.val]).2 + (k₁.val : ℝ) / (q : ℝ) + shift) y ∧
      inArc ((M[j₂.val]).1 + (k₂.val : ℝ) / (q : ℝ) + shift)
        ((M[j₂.val]).2 + (k₂.val : ℝ) / (q : ℝ) + shift) y) := by
  rintro ⟨⟨m₁, hm1a, hm1b⟩, ⟨m₂, hm2a, hm2b⟩⟩
  have hqr_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set y' : ℝ := y - shift
  have hb1 := hMb _ (List.getElem_mem j₁.isLt)
  have hb2 := hMb _ (List.getElem_mem j₂.isLt)
  have hN1_lo : ((m₁ * (q : ℤ) + (k₁.val : ℤ) : ℤ) : ℝ) < (q : ℝ) * (y' - y₀) := by
    have hsub : ((M[j₁.val]).1 - y₀) + (k₁.val : ℝ) / (q : ℝ) + (m₁ : ℝ) ≤ y' - y₀ := by
      dsimp only [y']; linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hqr_pos.le
    have hpos : 0 < (q : ℝ) * ((M[j₁.val]).1 - y₀) := mul_pos hqr_pos (by linarith [hb1.1])
    have hdiv : (q : ℝ) * ((k₁.val : ℝ) / (q : ℝ)) = (k₁.val : ℝ) := by field_simp [hqr_pos.ne']
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]; nlinarith only [hmul, hpos, hdiv]
  have hN1_hi : (q : ℝ) * (y' - y₀) < ((m₁ * (q : ℤ) + (k₁.val : ℤ) : ℤ) : ℝ) + 1 := by
    have hsub : y' - y₀ ≤ ((M[j₁.val]).2 - y₀) + (k₁.val : ℝ) / (q : ℝ) + (m₁ : ℝ) := by
      dsimp only [y']; linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hqr_pos.le
    have hlt : (q : ℝ) * ((M[j₁.val]).2 - y₀) < 1 := by
      have := mul_lt_mul_of_pos_left (by linarith [hb1.2.2] : (M[j₁.val]).2 - y₀ < 1 / (q : ℝ)) hqr_pos
      field_simp [hqr_pos.ne'] at this; linarith
    have hdiv : (q : ℝ) * ((k₁.val : ℝ) / (q : ℝ)) = (k₁.val : ℝ) := by field_simp [hqr_pos.ne']
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]; nlinarith only [hmul, hlt, hdiv]
  have hN2_lo : ((m₂ * (q : ℤ) + (k₂.val : ℤ) : ℤ) : ℝ) < (q : ℝ) * (y' - y₀) := by
    have hsub : ((M[j₂.val]).1 - y₀) + (k₂.val : ℝ) / (q : ℝ) + (m₂ : ℝ) ≤ y' - y₀ := by
      dsimp only [y']; linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hqr_pos.le
    have hpos : 0 < (q : ℝ) * ((M[j₂.val]).1 - y₀) := mul_pos hqr_pos (by linarith [hb2.1])
    have hdiv : (q : ℝ) * ((k₂.val : ℝ) / (q : ℝ)) = (k₂.val : ℝ) := by field_simp [hqr_pos.ne']
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]; nlinarith only [hmul, hpos, hdiv]
  have hN2_hi : (q : ℝ) * (y' - y₀) < ((m₂ * (q : ℤ) + (k₂.val : ℤ) : ℤ) : ℝ) + 1 := by
    have hsub : y' - y₀ ≤ ((M[j₂.val]).2 - y₀) + (k₂.val : ℝ) / (q : ℝ) + (m₂ : ℝ) := by
      dsimp only [y']; linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hqr_pos.le
    have hlt : (q : ℝ) * ((M[j₂.val]).2 - y₀) < 1 := by
      have := mul_lt_mul_of_pos_left (by linarith [hb2.2.2] : (M[j₂.val]).2 - y₀ < 1 / (q : ℝ)) hqr_pos
      field_simp [hqr_pos.ne'] at this; linarith
    have hdiv : (q : ℝ) * ((k₂.val : ℝ) / (q : ℝ)) = (k₂.val : ℝ) := by field_simp [hqr_pos.ne']
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]; nlinarith only [hmul, hlt, hdiv]
  have hN_eq : m₁ * (q : ℤ) + (k₁.val : ℤ) = m₂ * (q : ℤ) + (k₂.val : ℤ) := by
    have h1_lt : m₁ * (q : ℤ) + (k₁.val : ℤ) < m₂ * (q : ℤ) + (k₂.val : ℤ) + 1 := by
      exact_mod_cast lt_trans hN1_lo hN2_hi
    have h2_lt : m₂ * (q : ℤ) + (k₂.val : ℤ) < m₁ * (q : ℤ) + (k₁.val : ℤ) + 1 := by
      exact_mod_cast lt_trans hN2_lo hN1_hi
    omega
  have hk1lt : (k₁.val : ℤ) < (q : ℤ) := by exact_mod_cast k₁.isLt
  have hk2lt : (k₂.val : ℤ) < (q : ℤ) := by exact_mod_cast k₂.isLt
  have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hm_eq : m₁ = m₂ := by nlinarith only [hN_eq, hk1lt, hk2lt, hqz]
  subst hm_eq
  have hk_eq : k₁ = k₂ := by ext; omega
  subst hk_eq
  have hj_ne : j₁ ≠ j₂ := hne.elim id (fun h => False.elim (h rfl))
  rw [List.pairwise_iff_getElem] at hMsep
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj_ne) with hlt | hgt
  · have hsep := hMsep j₁.val j₂.val j₁.isLt j₂.isLt hlt
    linarith
  · have hsep := hMsep j₂.val j₁.val j₂.isLt j₁.isLt hgt
    linarith

private lemma same_slope_enlarged_arc_measure_part3
    (n : ℕ) (hn1 : 1 ≤ n) (hn11 : n ≤ 11)
    (a : Fin n → ℤ) (c : Fin n → ℕ) (hc : ∀ i, 0 < c i) :
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let K : ℕ := ∑ i, c i
    let h : ℝ := if n = 11 then 1 / (40 * (K : ℝ)) else 1 / (20 * (K : ℝ))
    let bound : ℝ := if n = 11 then 1 / 4 else if n = 10 then 1 / 10 else 0
    let cover : Set ℝ := {τ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ y : ℝ, ∃ i, ρ ((a i : ℝ) * τ + (c i : ℝ) * y) ≤
        1 / 20 + (c i : ℝ) * h / 2}
    let noGap : Set ℝ := {τ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ ∃ (y d : ℝ), h < d ∧ ∀ x ∈ Set.Ioo y (y + d), ∀ i,
        1 / 20 < ρ ((a i : ℝ) * τ + (c i : ℝ) * x)}
    MeasureTheory.volume.real cover ≤ bound ∧ MeasureTheory.volume.real noGap ≤ bound := by
  classical
  intro ρ K h bound cover noGap
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have h1 : 0 < K := by
      have hi0 : Fin n := ⟨0, by omega⟩
      exact lt_of_lt_of_le (hc hi0) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ hi0))
    exact_mod_cast h1
  have hh_pos : 0 < h := by dsimp only [h]; split_ifs <;> positivity
  have hKh_eq : (K : ℝ) * h = if n = 11 then 1 / 40 else 1 / 20 := by
    dsimp only [h]; split_ifs <;> field_simp [hK_pos.ne']
  let δ : Fin n → ℝ := fun i => 1 / 20 + (c i : ℝ) * h / 2
  have hδ_sum : ∑ i : Fin n, 2 * δ i = (n : ℝ) / 10 + (K : ℝ) * h := by
    dsimp only [δ]
    have h1 : ∀ i : Fin n, 2 * (1 / 20 + (c i : ℝ) * h / 2) = 1 / 10 + (c i : ℝ) * h := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul]
    have hK_cast : ∑ i : Fin n, (c i : ℝ) = (K : ℝ) := by exact_mod_cast rfl
    rw [hK_cast]; ring
  -- Group indices by slope s = -a_i / c_i
  let slopeOf : Fin n → ℚ := fun i => -(a i : ℚ) / (c i : ℚ)
  let slopes : Finset ℚ := Finset.univ.image slopeOf
  let classOf (s : ℚ) : Finset (Fin n) := Finset.univ.filter (fun i => slopeOf i = s)
  -- For each slope s, extract (y₀ s, M s) from slope_class_orbits
  have horb_ex : ∀ s : ℚ, ∃ (y₀ : ℝ) (M : List (ℝ × ℝ)),
      (∀ p ∈ M, y₀ < p.1 ∧ p.1 < p.2 ∧ p.2 < y₀ + 1 / (s.den : ℝ)) ∧
      List.Pairwise (fun a b : ℝ × ℝ => a.2 < b.1) M ∧
      (s.den : ℝ) * (M.map (fun p => p.2 - p.1)).sum ≤ ∑ i ∈ classOf s, 2 * δ i ∧
      (∀ y : ℝ, (∃ i ∈ classOf s, rho ((c i : ℝ) * y) ≤ δ i) ↔
        ∃ p ∈ M, ∃ k : Fin s.den,
          inArc (p.1 + (k : ℝ) / (s.den : ℝ)) (p.2 + (k : ℝ) / (s.den : ℝ)) y) := fun s =>
    slope_class_orbits hn1 hn11 a c hc s (classOf s) (fun i hi => (Finset.mem_filter.mp hi).2)
  let y₀ : ℚ → ℝ := fun s => Classical.choose (horb_ex s)
  let M : ℚ → List (ℝ × ℝ) := fun s => Classical.choose (Classical.choose_spec (horb_ex s))
  have hM_spec : ∀ s : ℚ,
      (∀ p ∈ M s, y₀ s < p.1 ∧ p.1 < p.2 ∧ p.2 < y₀ s + 1 / (s.den : ℝ)) ∧
      List.Pairwise (fun a b : ℝ × ℝ => a.2 < b.1) (M s) ∧
      (s.den : ℝ) * ((M s).map (fun p => p.2 - p.1)).sum ≤ ∑ i ∈ classOf s, 2 * δ i ∧
      (∀ y : ℝ, (∃ i ∈ classOf s, rho ((c i : ℝ) * y) ≤ δ i) ↔
        ∃ p ∈ M s, ∃ k : Fin s.den,
          inArc (p.1 + (k : ℝ) / (s.den : ℝ)) (p.2 + (k : ℝ) / (s.den : ℝ)) y) := fun s =>
    Classical.choose_spec (Classical.choose_spec (horb_ex s))
  -- Index all orbits by Σ s : slopes, Fin (M s.1).length
  let Orb := Σ s : slopes, Fin (M s.1).length
  let Arc := Σ o : Orb, Fin o.1.1.den
  let osl : Orb → ℚ := fun o => o.1.1
  let ol : Orb → ℝ := fun o => ((M o.1.1)[o.2.val]).1
  let or_ : Orb → ℝ := fun o => ((M o.1.1)[o.2.val]).2
  let ow : Orb → ℝ := fun o => or_ o - ol o
  have how_pos : ∀ o : Orb, 0 < ow o := fun o => by
    have hb := (hM_spec o.1.1).1 _ (List.getElem_mem o.2.isLt)
    dsimp only [ow, ol, or_]; linarith
  have how_lt1 : ∀ o : Orb, ow o < 1 := fun o => by
    have hb := (hM_spec o.1.1).1 _ (List.getElem_mem o.2.isLt)
    have hq1 : (1 : ℝ) ≤ (o.1.1.den : ℝ) := by exact_mod_cast o.1.1.pos
    have hinv : 1 / (o.1.1.den : ℝ) ≤ 1 := div_le_one_of_le₀ hq1 (by positivity)
    dsimp only [ow, ol, or_]; linarith
  -- Total length of all arcs
  let S_tot : ℝ := ∑ o : Orb, (o.1.1.den : ℝ) * ow o
  have hS_tot_le : S_tot ≤ (n : ℝ) / 10 + (K : ℝ) * h := by
    rw [← hδ_sum]
    have hpart : ∑ i : Fin n, 2 * δ i = ∑ s ∈ slopes, ∑ i ∈ classOf s, 2 * δ i := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i
        simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
        exact ⟨slopeOf i, Finset.mem_image_of_mem slopeOf (Finset.mem_univ i),
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    rw [hpart]
    dsimp only [S_tot]
    rw [Fintype.sum_sigma]
    have hattach : ∑ s : slopes, ∑ j : Fin (M s.1).length, (s.1.den : ℝ) * ow ⟨s, j⟩ =
        ∑ s ∈ slopes, ∑ j : Fin (M s).length, (s.den : ℝ) * (((M s)[j.val]).2 - ((M s)[j.val]).1) := by
      simpa using (Finset.sum_coe_sort slopes (fun s =>
        ∑ j : Fin (M s).length, (s.den : ℝ) * (((M s)[j.val]).2 - ((M s)[j.val]).1)))
    rw [hattach]
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [← Finset.mul_sum]
    have hlist_sum : ∑ j : Fin (M s).length, (((M s)[j.val]).2 - ((M s)[j.val]).1) =
        ((M s).map (fun p => p.2 - p.1)).sum := by
      have haux : ∀ l : List (ℝ × ℝ), ∑ j : Fin l.length, ((l[j.val]).2 - (l[j.val]).1) =
          (l.map (fun p => p.2 - p.1)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
            simp only [Fin.sum_univ_succ, List.length_cons, List.getElem_cons_zero,
              List.getElem_cons_succ, List.map_cons, List.sum_cons, Fin.val_zero, Fin.val_succ, ih]
      exact haux (M s)
    rw [hlist_sum]
    exact (hM_spec s).2.2.1
  -- Same-slope disjointness on Arc
  have harc_disj : ∀ (τ : ℝ) (α β : Arc), α ≠ β → osl α.1 = osl β.1 →
      ∀ y : ℝ, ¬ (inArc (ol α.1 + (α.2.val : ℝ) / (osl α.1).den + (osl α.1 : ℝ) * τ)
          (ol α.1 + (α.2.val : ℝ) / (osl α.1).den + (osl α.1 : ℝ) * τ + ow α.1) y ∧
        inArc (ol β.1 + (β.2.val : ℝ) / (osl β.1).den + (osl β.1 : ℝ) * τ)
          (ol β.1 + (β.2.val : ℝ) / (osl β.1).den + (osl β.1 : ℝ) * τ + ow β.1) y) := by
    rintro τ ⟨⟨s₁, j₁⟩, k₁⟩ ⟨⟨s₂, j₂⟩, k₂⟩ hne hsl_eq y
    have hs_eq : s₁ = s₂ := Subtype.ext hsl_eq
    subst hs_eq
    have hne' : j₁ ≠ j₂ ∨ k₁ ≠ k₂ := by
      by_contra h
      push Not at h
      exact hne (by rcases h with ⟨rfl, rfl⟩; rfl)
    have h := same_slope_disjoint_arcs s₁.1.pos (hM_spec s₁.1).1 (hM_spec s₁.1).2.1 hne' ((s₁.1 : ℝ) * τ) y
    have heq1 : ol ⟨s₁, j₁⟩ + (k₁.val : ℝ) / (osl ⟨s₁, j₁⟩).den + (osl ⟨s₁, j₁⟩ : ℝ) * τ + ow ⟨s₁, j₁⟩ =
        ((M s₁.1)[j₁.val]).2 + (k₁.val : ℝ) / (s₁.1.den : ℝ) + (s₁.1 : ℝ) * τ := by
      dsimp only [osl, ol, or_, ow]; ring
    have heq2 : ol ⟨s₁, j₂⟩ + (k₂.val : ℝ) / (osl ⟨s₁, j₂⟩).den + (osl ⟨s₁, j₂⟩ : ℝ) * τ + ow ⟨s₁, j₂⟩ =
        ((M s₁.1)[j₂.val]).2 + (k₂.val : ℝ) / (s₁.1.den : ℝ) + (s₁.1 : ℝ) * τ := by
      dsimp only [osl, ol, or_, ow]; ring
    rw [heq1, heq2]
    exact h
  -- Equivalence of covering at time τ with arc covering
  have hcov_arc : ∀ τ ∈ cover, ∀ y : ℝ, ∃ α : Arc,
      inArc (ol α.1 + (α.2.val : ℝ) / (osl α.1).den + (osl α.1 : ℝ) * τ)
        (ol α.1 + (α.2.val : ℝ) / (osl α.1).den + (osl α.1 : ℝ) * τ + ow α.1) y := by
    intro τ hτ y
    obtain ⟨i, hi⟩ := hτ.2 y
    set s : ℚ := slopeOf i
    have hs_mem : s ∈ slopes := Finset.mem_image_of_mem slopeOf (Finset.mem_univ i)
    have hi_cls : i ∈ classOf s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have ha_eq : (a i : ℝ) = -(c i : ℝ) * (s : ℝ) := (slope_den_dvd (hc i) rfl).2
    have harg : (a i : ℝ) * τ + (c i : ℝ) * y = (c i : ℝ) * (y - (s : ℝ) * τ) := by
      rw [ha_eq]; ring
    rw [harg] at hi
    have hex : ∃ i' ∈ classOf s, rho ((c i' : ℝ) * (y - (s : ℝ) * τ)) ≤ δ i' := ⟨i, hi_cls, hi⟩
    obtain ⟨p, hpM, k, hpin⟩ := ((hM_spec s).2.2.2 (y - (s : ℝ) * τ)).mp hex
    obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hpM
    refine ⟨⟨⟨⟨s, hs_mem⟩, ⟨j, hjlt⟩⟩, k⟩, ?_⟩
    dsimp only [osl, ol, or_, ow]
    rcases hpin with ⟨m, hm1, hm2⟩
    exact ⟨m, by linarith, by linarith⟩
  -- Transfer Arc to Fin N
  let eArc : Arc ≃ Fin (Fintype.card Arc) := Fintype.equivFin Arc
  have hcover_bound : MeasureTheory.volume.real cover ≤ bound := by
    by_cases hS1 : S_tot < 1
    · -- S_tot < 1 implies cover = ∅ (this covers all n ≤ 9 as well)
      have hempty : cover = ∅ := by
        ext τ
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hτ
        have hmin := minimal_cover_ineq
          (fun idx => osl (eArc.symm idx).1)
          (fun idx => ol (eArc.symm idx).1 + ((eArc.symm idx).2.val : ℝ) / (osl (eArc.symm idx).1).den +
            (osl (eArc.symm idx).1 : ℝ) * τ)
          (fun idx => ow (eArc.symm idx).1)
          (1 : ℝ)
          (fun idx => how_pos _) (fun idx => how_lt1 _) zero_lt_one
          (fun idx₁ idx₂ hne hsl y => harc_disj τ _ _ (fun h => hne (eArc.symm.injective h)) hsl y)
          (fun y => let ⟨α, hα⟩ := hcov_arc τ hτ y; ⟨eArc α, by rw [eArc.symm_apply_apply]; exact hα⟩)
        have hsum_eq : ∑ idx : Fin (Fintype.card Arc), ow (eArc.symm idx).1 = S_tot := by
          rw [Equiv.sum_comp eArc.symm (fun α : Arc => ow α.1)]
          dsimp only [S_tot]
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl (fun o _ => ?_)
          simp [Finset.sum_const, nsmul_eq_mul]
        linarith [hmin.1]
      rw [hempty]
      have hbound_nn : 0 ≤ bound := by dsimp only [bound]; split_ifs <;> norm_num
      simpa [MeasureTheory.Measure.real] using hbound_nn
    · -- 1 ≤ S_tot, so n ∈ {10, 11}
      push Not at hS1
      have hn10 : n = 10 ∨ n = 11 := by
        by_contra hlt
        have hn9 : n ≤ 9 := by omega
        have hn9r : (n : ℝ) ≤ 9 := by exact_mod_cast hn9
        have hKh : (K : ℝ) * h ≤ 1 / 20 := by rw [hKh_eq]; split_ifs <;> norm_num
        linarith
      let ε : ℝ := if n = 11 then 1 / 8 else 1 / 20
      have hε_pos : 0 < ε := by dsimp only [ε]; split_ifs <;> norm_num
      have hbound_eq : bound = 2 * ε := by
        dsimp only [bound, ε]
        rcases hn10 with rfl | rfl <;> norm_num
      have hS_le : S_tot ≤ 1 + ε := by
        dsimp only [ε]
        rcases hn10 with rfl | rfl
        · rw [hKh_eq] at hS_tot_le; norm_num at hS_tot_le ⊢; linarith
        · rw [hKh_eq] at hS_tot_le; norm_num at hS_tot_le ⊢; linarith
      have h2ε_le1 : 2 * ε ≤ 1 := by dsimp only [ε]; split_ifs <;> norm_num
      -- Choose cap ∈ (0, 1] by IVT so that ∑ o, q_o * min (ow o) cap = 2 * ε
      let F : ℝ → ℝ := fun t => ∑ o : Orb, (o.1.1.den : ℝ) * min (ow o) t
      have hF_cont : Continuous F := by
        dsimp only [F]
        have haux : ∀ S : Finset Orb, Continuous (fun t : ℝ => ∑ o ∈ S, (o.1.1.den : ℝ) * min (ow o) t) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert o S' ho ih =>
            have hfun : (fun t : ℝ => ∑ x ∈ insert o S', (x.1.1.den : ℝ) * min (ow x) t) =
                (fun t : ℝ => (o.1.1.den : ℝ) * min (ow o) t + ∑ x ∈ S', (x.1.1.den : ℝ) * min (ow x) t) := by
              funext t; exact Finset.sum_insert ho
            rw [hfun]
            exact (continuous_const.mul (continuous_const.min continuous_id)).add ih
        exact haux Finset.univ
      have hF0 : F 0 = 0 := by
        dsimp only [F]
        refine Finset.sum_eq_zero (fun o _ => ?_)
        rw [min_eq_right (how_pos o).le, mul_zero]
      have hF1 : F 1 = S_tot := by
        dsimp only [F, S_tot]
        refine Finset.sum_congr rfl (fun o _ => ?_)
        rw [min_eq_left (how_lt1 o).le]
      have hmem : 2 * ε ∈ Set.Icc (F 0) (F 1) := ⟨by rw [hF0]; linarith, by rw [hF1]; linarith⟩
      obtain ⟨cap, hcap_mem, hFcap⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) hF_cont.continuousOn hmem
      have hcap_pos : 0 < cap := by
        by_contra h0
        have hcap0 : cap = 0 := le_antisymm (not_lt.mp h0) hcap_mem.1
        rw [hcap0, hF0] at hFcap
        linarith
      -- Define G(τ) as the sum over all ordered pairs of different-slope arcs
      let G : ℝ → ℝ := fun τ =>
        ∑ o₁ : Orb, ∑ o₂ : Orb,
          if osl o₁ ≠ osl o₂ then
            ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
              phi (ow o₁) (ow o₂) cap
                ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                  ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)
          else 0
      have hG_nn : ∀ τ : ℝ, 0 ≤ G τ := fun τ =>
        Finset.sum_nonneg (fun o₁ _ => Finset.sum_nonneg (fun o₂ _ => by
          split_ifs
          · exact Finset.sum_nonneg (fun k₁ _ => Finset.sum_nonneg (fun k₂ _ => phi_nonneg _ _ _ _))
          · exact le_rfl))
      have hG_ge : ∀ τ ∈ cover, ε ≤ G τ := by
        intro τ hτ
        have hmin := minimal_cover_ineq
          (fun idx => osl (eArc.symm idx).1)
          (fun idx => ol (eArc.symm idx).1 + ((eArc.symm idx).2.val : ℝ) / (osl (eArc.symm idx).1).den +
            (osl (eArc.symm idx).1 : ℝ) * τ)
          (fun idx => ow (eArc.symm idx).1)
          cap
          (fun idx => how_pos _) (fun idx => how_lt1 _) hcap_pos
          (fun idx₁ idx₂ hne hsl y => harc_disj τ _ _ (fun h => hne (eArc.symm.injective h)) hsl y)
          (fun y => let ⟨α, hα⟩ := hcov_arc τ hτ y; ⟨eArc α, by rw [eArc.symm_apply_apply]; exact hα⟩)
        have hlhs : ∑ idx : Fin (Fintype.card Arc), (min (ow (eArc.symm idx).1) cap - ow (eArc.symm idx).1) =
            2 * ε - S_tot := by
          rw [Finset.sum_sub_distrib,
            Equiv.sum_comp eArc.symm (fun α : Arc => min (ow α.1) cap),
            Equiv.sum_comp eArc.symm (fun α : Arc => ow α.1)]
          have h1 : ∑ α : Arc, min (ow α.1) cap = F cap := by
            rw [Fintype.sum_sigma]; dsimp only [F]
            refine Finset.sum_congr rfl (fun o _ => by simp [Finset.sum_const, nsmul_eq_mul])
          have h2 : ∑ α : Arc, ow α.1 = S_tot := by
            rw [Fintype.sum_sigma]; dsimp only [S_tot]
            refine Finset.sum_congr rfl (fun o _ => by simp [Finset.sum_const, nsmul_eq_mul])
          rw [h1, h2, hFcap]
        have hrhs :
            (∑ idx₁ : Fin (Fintype.card Arc), ∑ idx₂ : Fin (Fintype.card Arc),
              if osl (eArc.symm idx₁).1 ≠ osl (eArc.symm idx₂).1 then
                phi (ow (eArc.symm idx₁).1) (ow (eArc.symm idx₂).1) cap
                  ((ol (eArc.symm idx₁).1 + ((eArc.symm idx₁).2.val : ℝ) / (osl (eArc.symm idx₁).1).den +
                    (osl (eArc.symm idx₁).1 : ℝ) * τ + ow (eArc.symm idx₁).1) -
                   (ol (eArc.symm idx₂).1 + ((eArc.symm idx₂).2.val : ℝ) / (osl (eArc.symm idx₂).1).den +
                    (osl (eArc.symm idx₂).1 : ℝ) * τ))
              else 0) = G τ := by
          have hrew1 :
              (∑ idx₁ : Fin (Fintype.card Arc), ∑ idx₂ : Fin (Fintype.card Arc),
                if osl (eArc.symm idx₁).1 ≠ osl (eArc.symm idx₂).1 then
                  phi (ow (eArc.symm idx₁).1) (ow (eArc.symm idx₂).1) cap
                    ((ol (eArc.symm idx₁).1 + ((eArc.symm idx₁).2.val : ℝ) / (osl (eArc.symm idx₁).1).den +
                      (osl (eArc.symm idx₁).1 : ℝ) * τ + ow (eArc.symm idx₁).1) -
                     (ol (eArc.symm idx₂).1 + ((eArc.symm idx₂).2.val : ℝ) / (osl (eArc.symm idx₂).1).den +
                      (osl (eArc.symm idx₂).1 : ℝ) * τ))
                else 0) =
              ∑ α : Arc, ∑ β : Arc,
                if osl α.1 ≠ osl β.1 then
                  phi (ow α.1) (ow β.1) cap
                    ((ol α.1 + (α.2.val : ℝ) / (osl α.1).den + (osl α.1 : ℝ) * τ + ow α.1) -
                     (ol β.1 + (β.2.val : ℝ) / (osl β.1).den + (osl β.1 : ℝ) * τ))
                else 0 := by
            rw [Equiv.sum_comp eArc.symm (fun α : Arc =>
              ∑ idx₂ : Fin (Fintype.card Arc),
                if osl α.1 ≠ osl (eArc.symm idx₂).1 then
                  phi (ow α.1) (ow (eArc.symm idx₂).1) cap
                    ((ol α.1 + (α.2.val : ℝ) / (osl α.1).den + (osl α.1 : ℝ) * τ + ow α.1) -
                     (ol (eArc.symm idx₂).1 + ((eArc.symm idx₂).2.val : ℝ) / (osl (eArc.symm idx₂).1).den +
                      (osl (eArc.symm idx₂).1 : ℝ) * τ))
                else 0)]
            refine Finset.sum_congr rfl (fun α _ => ?_)
            exact Equiv.sum_comp eArc.symm (fun β : Arc =>
              if osl α.1 ≠ osl β.1 then
                phi (ow α.1) (ow β.1) cap
                  ((ol α.1 + (α.2.val : ℝ) / (osl α.1).den + (osl α.1 : ℝ) * τ + ow α.1) -
                   (ol β.1 + (β.2.val : ℝ) / (osl β.1).den + (osl β.1 : ℝ) * τ))
              else 0)
          rw [hrew1, Fintype.sum_sigma]
          dsimp only [G]
          refine Finset.sum_congr rfl (fun o₁ _ => ?_)
          have hinner : ∀ k₁ : Fin o₁.1.1.den,
              ∑ β : Arc, (if osl o₁ ≠ osl β.1 then
                phi (ow o₁) (ow β.1) cap
                  ((ol o₁ + (k₁.val : ℝ) / (osl o₁).den + (osl o₁ : ℝ) * τ + ow o₁) -
                   (ol β.1 + (β.2.val : ℝ) / (osl β.1).den + (osl β.1 : ℝ) * τ))
              else 0) =
              ∑ o₂ : Orb, if osl o₁ ≠ osl o₂ then
                ∑ k₂ : Fin o₂.1.1.den,
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)
              else 0 := by
            intro k₁
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl (fun o₂ _ => ?_)
            split_ifs
            · refine Finset.sum_congr rfl (fun k₂ _ => ?_)
              congr 1; dsimp only [ow, osl]; ring
            · simp
          simp_rw [hinner]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun o₂ _ => ?_)
          split_ifs
          · rfl
          · simp
        linarith [hmin.2]
      -- Integrability and integral bound of G on 0..1
      have hG_int_and_val : IntervalIntegrable G MeasureTheory.volume 0 1 ∧
          ∫ τ in (0 : ℝ)..1, G τ ≤ 2 * ε ^ 2 := by
        have hpair_int : ∀ o₁ o₂ : Orb,
            IntervalIntegrable (fun τ : ℝ =>
              if osl o₁ ≠ osl o₂ then
                ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)
              else 0) MeasureTheory.volume 0 1 := by
          intro o₁ o₂
          by_cases hs : osl o₁ ≠ osl o₂
          · have hfun_if : (fun τ : ℝ =>
                if osl o₁ ≠ osl o₂ then
                  ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                    phi (ow o₁) (ow o₂) cap
                      ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                        ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)
                else 0) =
                (fun τ : ℝ =>
                  ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                    phi (ow o₁) (ow o₂) cap
                      ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                        ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)) := by
              funext τ; split_ifs; rfl
            rw [hfun_if]
            have horb := (orbit_pair_integral hs (how_pos o₁) (how_pos o₂) (how_lt1 o₁) (how_lt1 o₂) hcap_pos
              (or_ o₁ - ol o₂)).1
            have hsum1 : ∀ k₁ : Fin o₁.1.1.den,
                IntervalIntegrable (fun τ : ℝ => ∑ k₂ : Fin o₂.1.1.den,
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)) MeasureTheory.volume 0 1 := fun k₁ => by
              have h := IntervalIntegrable.sum Finset.univ (fun k₂ _ => horb k₁ k₂)
              have hf : (∑ k₂ : Fin o₂.1.1.den, fun τ : ℝ =>
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)) =
                  (fun τ : ℝ => ∑ k₂ : Fin o₂.1.1.den,
                    phi (ow o₁) (ow o₂) cap
                      ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                        ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)) := by
                funext τ; simp [Finset.sum_apply]
              rwa [hf] at h
            have h := IntervalIntegrable.sum Finset.univ (fun k₁ _ => hsum1 k₁)
            have hf : (∑ k₁ : Fin o₁.1.1.den, fun τ : ℝ => ∑ k₂ : Fin o₂.1.1.den,
                phi (ow o₁) (ow o₂) cap
                  ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                    ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)) =
                (fun τ : ℝ => ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)) := by
              funext τ; simp [Finset.sum_apply]
            rwa [hf] at h
          · have hfun_if : (fun τ : ℝ =>
                if osl o₁ ≠ osl o₂ then
                  ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                    phi (ow o₁) (ow o₂) cap
                      ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                        ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)
                else 0) = (fun _ => (0 : ℝ)) := by
              funext τ; split_ifs; rfl
            rw [hfun_if]
            exact intervalIntegrable_const
        have hrow_int : ∀ o₁ : Orb,
            IntervalIntegrable (fun τ : ℝ => ∑ o₂ : Orb,
              if osl o₁ ≠ osl o₂ then
                ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)
              else 0) MeasureTheory.volume 0 1 := fun o₁ => by
          have h := IntervalIntegrable.sum Finset.univ (fun o₂ _ => hpair_int o₁ o₂)
          have hf : (∑ o₂ : Orb, fun τ : ℝ =>
              if osl o₁ ≠ osl o₂ then
                ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)
              else 0) =
              (fun τ : ℝ => ∑ o₂ : Orb,
                if osl o₁ ≠ osl o₂ then
                  ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                    phi (ow o₁) (ow o₂) cap
                      ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                        ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)
                else 0) := by
            funext τ; simp [Finset.sum_apply]
          rwa [hf] at h
        have hG_int : IntervalIntegrable G MeasureTheory.volume 0 1 := by
          have h := IntervalIntegrable.sum Finset.univ (fun o₁ _ => hrow_int o₁)
          have hf : (∑ o₁ : Orb, fun τ : ℝ => ∑ o₂ : Orb,
              if osl o₁ ≠ osl o₂ then
                ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)
              else 0) = G := by
            funext τ; simp [G, Finset.sum_apply]
          rwa [hf] at h
        refine ⟨hG_int, ?_⟩
        dsimp only [G]
        rw [intervalIntegral.integral_finsetSum (fun o₁ _ => hrow_int o₁)]
        have hrow_eq : ∀ o₁ : Orb,
            (∫ τ in (0 : ℝ)..1, ∑ o₂ : Orb,
              if osl o₁ ≠ osl o₂ then
                ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)
              else 0) ≤
            ∑ o₂ : Orb, (o₁.1.1.den : ℝ) * (o₂.1.1.den : ℝ) * ((min (ow o₁) cap * min (ow o₂) cap) / 2) := by
          intro o₁
          rw [intervalIntegral.integral_finsetSum (fun o₂ _ => hpair_int o₁ o₂)]
          refine Finset.sum_le_sum (fun o₂ _ => ?_)
          by_cases hs : osl o₁ ≠ osl o₂
          · have hfun_if : (fun τ : ℝ =>
                if osl o₁ ≠ osl o₂ then
                  ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                    phi (ow o₁) (ow o₂) cap
                      ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                        ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)
                else 0) =
                (fun τ : ℝ =>
                  ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                    phi (ow o₁) (ow o₂) cap
                      ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                        ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)) := by
              funext τ; split_ifs; rfl
            rw [hfun_if]
            have horb := orbit_pair_integral hs (how_pos o₁) (how_pos o₂) (how_lt1 o₁) (how_lt1 o₂) hcap_pos
              (or_ o₁ - ol o₂)
            have hsum1 : ∀ k₁ : Fin o₁.1.1.den,
                IntervalIntegrable (fun τ : ℝ => ∑ k₂ : Fin o₂.1.1.den,
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)) MeasureTheory.volume 0 1 := fun k₁ => by
              have h := IntervalIntegrable.sum Finset.univ (fun k₂ _ => horb.1 k₁ k₂)
              have hf : (∑ k₂ : Fin o₂.1.1.den, fun τ : ℝ =>
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)) =
                  (fun τ : ℝ => ∑ k₂ : Fin o₂.1.1.den,
                    phi (ow o₁) (ow o₂) cap
                      ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                        ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)) := by
                funext τ; simp [Finset.sum_apply]
              rwa [hf] at h
            rw [intervalIntegral.integral_finsetSum (fun k₁ _ => hsum1 k₁)]
            have hinner : ∀ k₁ : Fin o₁.1.1.den,
                (∫ τ in (0 : ℝ)..1, ∑ k₂ : Fin o₂.1.1.den,
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)) =
                ∑ k₂ : Fin o₂.1.1.den, ∫ τ in (0 : ℝ)..1,
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ) := fun k₁ =>
              intervalIntegral.integral_finsetSum (fun k₂ _ => horb.1 k₁ k₂)
            simp_rw [hinner]
            exact horb.2.le
          · have hfun_if : (fun τ : ℝ =>
                if osl o₁ ≠ osl o₂ then
                  ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                    phi (ow o₁) (ow o₂) cap
                      ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                        ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)
                else 0) = (fun _ => (0 : ℝ)) := by
              funext τ; split_ifs; rfl
            rw [hfun_if, intervalIntegral.integral_zero]
            have h1 : 0 ≤ min (ow o₁) cap := le_min (how_pos o₁).le hcap_pos.le
            have h2 : 0 ≤ min (ow o₂) cap := le_min (how_pos o₂).le hcap_pos.le
            positivity
        have htot_le :
            (∑ o₁ : Orb, ∫ τ in (0 : ℝ)..1, ∑ o₂ : Orb,
              if osl o₁ ≠ osl o₂ then
                ∑ k₁ : Fin o₁.1.1.den, ∑ k₂ : Fin o₂.1.1.den,
                  phi (ow o₁) (ow o₂) cap
                    ((or_ o₁ - ol o₂) + (k₁.val : ℝ) / (o₁.1.1.den : ℝ) - (k₂.val : ℝ) / (o₂.1.1.den : ℝ) +
                      ((osl o₁ : ℝ) - (osl o₂ : ℝ)) * τ)
              else (0 : ℝ)) ≤
            ∑ o₁ : Orb, ∑ o₂ : Orb,
              (o₁.1.1.den : ℝ) * (o₂.1.1.den : ℝ) * ((min (ow o₁) cap * min (ow o₂) cap) / 2) :=
          Finset.sum_le_sum (fun o₁ _ => hrow_eq o₁)
        have htot_eq :
            (∑ o₁ : Orb, ∑ o₂ : Orb,
              (o₁.1.1.den : ℝ) * (o₂.1.1.den : ℝ) * ((min (ow o₁) cap * min (ow o₂) cap) / 2)) =
            (1 / 2 : ℝ) * (F cap) ^ 2 := by
          dsimp only [F]
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun o₁ _ => Finset.sum_congr rfl (fun o₂ _ => by ring))
        have htot_val : (1 / 2 : ℝ) * (F cap) ^ 2 = 2 * ε ^ 2 := by rw [hFcap]; ring
        linarith
      -- Markov's inequality on Set.Ioc 0 1
      have hG_int_on : MeasureTheory.IntegrableOn G (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one (α := ℝ))).mp hG_int_and_val.1
      have hG_int_eq : ∫ τ in Set.Ioc (0 : ℝ) 1, G τ = ∫ τ in (0 : ℝ)..1, G τ :=
        (intervalIntegral.integral_of_le (zero_le_one (α := ℝ))).symm
      set E : Set ℝ := {τ ∈ Set.Ioc (0 : ℝ) 1 | ε ≤ G τ}
      have hcov_sub_E : cover ⊆ E := fun τ hτ => ⟨⟨hτ.1.1, hτ.1.2.le⟩, hG_ge τ hτ⟩
      have hmarkov : ε * (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1) {τ | ε ≤ G τ}).toReal ≤
          ∫ τ in Set.Ioc (0 : ℝ) 1, G τ :=
        MeasureTheory.mul_meas_ge_le_integral_of_nonneg
          (Filter.Eventually.of_forall hG_nn) hG_int_on ε
      have hmeas_E : MeasureTheory.volume E = MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1) {τ | ε ≤ G τ} := by
        rw [MeasureTheory.Measure.restrict_apply']
        · congr 1; ext τ; simp [E, Set.mem_inter_iff, and_comm]
        · exact measurableSet_Ioc
      have hE_fin : MeasureTheory.volume E ≠ ⊤ := by
        have hle : MeasureTheory.volume E ≤ MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) :=
          MeasureTheory.measure_mono (fun _ h => h.1)
        have h1 : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by simp
        exact (lt_of_le_of_lt hle h1).ne
      have hcov_le_E : MeasureTheory.volume.real cover ≤ MeasureTheory.volume.real E :=
        ENNReal.toReal_mono hE_fin (MeasureTheory.measure_mono hcov_sub_E)
      rw [← hmeas_E, hG_int_eq] at hmarkov
      have hE_le : ε * MeasureTheory.volume.real E ≤ 2 * ε ^ 2 :=
        hmarkov.trans hG_int_and_val.2
      have hE_bound : MeasureTheory.volume.real E ≤ 2 * ε := by nlinarith
      rw [hbound_eq]
      exact hcov_le_E.trans hE_bound
  have hsub : noGap ⊆ cover := noGap_subset_cover n hn1 a c hc h
  have hcover_fin : MeasureTheory.volume cover ≠ ⊤ := by
    have hle : MeasureTheory.volume cover ≤ MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) :=
      MeasureTheory.measure_mono (fun _ h => h.1)
    have h1 : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) < ⊤ := by simp
    exact (lt_of_le_of_lt hle h1).ne
  have hnoGap_le : MeasureTheory.volume.real noGap ≤ MeasureTheory.volume.real cover :=
    ENNReal.toReal_mono hcover_fin (MeasureTheory.measure_mono hsub)
  exact ⟨hcover_bound, hnoGap_le.trans hcover_bound⟩

theorem Conjectures.LonelyRunner.SameSlopeEnlargedArcMeasure : (by
  classical
  exact
    (∀ (w₁ w₂ cap : ℝ), 0 < w₁ → 0 < w₂ → 0 < cap →
      let x₁ := min w₁ cap
      let x₂ := min w₂ cap
      2 * (∫ o in (0 : ℝ)..min w₁ w₂, max 0 ((x₁ + x₂) / 2 - o)) = x₁ * x₂) ∧
    (∀ (m : ℕ) (next : Equiv.Perm (Fin m)) (w o : Fin m → ℝ) (cap : ℝ),
      2 ≤ m → 0 < cap → (∀ i, 0 < w i ∧ 0 ≤ o i ∧ o i ≤ min (w i) (w (next i))) →
      (∑ i, o i) = (∑ i, w i) - 1 →
      let x : Fin m → ℝ := fun i => min (w i) cap
      1 + (∑ i, (x i - w i)) ≤
        ∑ i, max 0 ((x i + x (next i)) / 2 - o i)) ∧
    (∀ (n : ℕ), 1 ≤ n → n ≤ 11 →
      ∀ (a : Fin n → ℤ) (c : Fin n → ℕ), (∀ i, 0 < c i) →
      let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
      let K : ℕ := ∑ i, c i
      let h : ℝ := if n = 11 then 1 / (40 * (K : ℝ)) else 1 / (20 * (K : ℝ))
      let bound : ℝ := if n = 11 then 1 / 4 else if n = 10 then 1 / 10 else 0
      let cover : Set ℝ := {τ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ y : ℝ, ∃ i, ρ ((a i : ℝ) * τ + (c i : ℝ) * y) ≤
          1 / 20 + (c i : ℝ) * h / 2}
      let noGap : Set ℝ := {τ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ¬ ∃ (y d : ℝ), h < d ∧ ∀ x ∈ Set.Ioo y (y + d), ∀ i,
          1 / 20 < ρ ((a i : ℝ) * τ + (c i : ℝ) * x)}
      MeasureTheory.volume.real cover ≤ bound ∧ MeasureTheory.volume.real noGap ≤ bound)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w₁ w₂ cap hw₁ hw₂ hcap
    exact directed_integral_eq w₁ w₂ cap hw₁ hw₂ hcap
  · intro m next w o cap _ _ _ ho_sum
    exact minimal_cover_cap_ineq m next w o cap ho_sum
  · intro n hn1 hn11 a c hc
    exact same_slope_enlarged_arc_measure_part3 n hn1 hn11 a c hc
