import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Separation.Hausdorff

theorem Conjectures.LanglandsBridges.DanusFiniteWeilExtension : (by
  classical
  exact
    ∀ (Γ H : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [CompactSpace Γ] [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
      (W : Subgroup Γ) (φ : ↥W) (d : ↥W →* Multiplicative ℤ) (B : ↥W →* H),
      Dense (W : Set Γ) → d φ = Multiplicative.ofAdd 1 →
      (∀ U : Set Γ, IsOpen U → 1 ∈ U → ∃ K : Subgroup Γ, K.Normal ∧
        IsOpen (K : Set Γ) ∧ (K : Set Γ) ⊆ U) →
      (∀ m : ℕ, 0 < m → ∃ U : Set Γ, IsOpen U ∧ 1 ∈ U ∧
        ∀ w : ↥W, w.val ∈ U → (m : ℤ) ∣ (d w).toAdd) →
      (∃ U : Set Γ, IsOpen U ∧ 1 ∈ U ∧ ∀ w : ↥W, w.val ∈ U → d w = 1 → B w = 1) →
      ∃! b : Γ →* H, Continuous b ∧ ∀ w : ↥W, b w.val = B w) := by
  classical
  intro Γ H _ _ _ _ _ _ _ _ W φ d B hW hφ hbase hdegree hlocal
  obtain ⟨U, hUo, hU1, hU⟩ := hlocal
  obtain ⟨K, hKn, hKo, hKU⟩ := hbase U hUo hU1
  letI : K.Normal := hKn
  letI : DiscreteTopology (Γ ⧸ K) := QuotientGroup.discreteTopology hKo
  letI : Finite (Γ ⧸ K) := finite_of_compact_of_discrete
  let F : ↥W →* (Γ ⧸ K) × H := ((QuotientGroup.mk' K).comp W.subtype).prod B
  let m : ℕ := orderOf (F φ)
  obtain ⟨V, hVo, hV1, hV⟩ := hdegree m (orderOf_pos (F φ))
  obtain ⟨L, hLn, hLo, hL⟩ :=
    hbase ((K : Set Γ) ∩ V) (hKo.inter hVo) ⟨K.one_mem, hV1⟩
  letI : L.Normal := hLn
  letI : DiscreteTopology (Γ ⧸ L) := QuotientGroup.discreteTopology hLo
  let q : Γ →* (Γ ⧸ L) := QuotientGroup.mk' L
  let f : ↥W →* (Γ ⧸ L) := q.comp W.subtype
  have hker : f.ker ≤ B.ker := by
    intro w hw
    have hwq : f w = 1 := MonoidHom.mem_ker.mp hw
    have hwL : w.val ∈ L := (QuotientGroup.eq_one_iff (N := L) w.val).mp hwq
    have hwKV : w.val ∈ (K : Set Γ) ∩ V := hL hwL
    obtain ⟨k, hk⟩ := hV w hwKV.2
    let t : ↥W := φ ^ ((m : ℤ) * k)
    have ht : F t = 1 := by
      change F (φ ^ ((m : ℤ) * k)) = 1
      rw [map_zpow, zpow_mul, zpow_natCast]
      change ((F φ) ^ orderOf (F φ)) ^ k = 1
      rw [pow_orderOf_eq_one, one_zpow]
    have htq : (t.val : Γ ⧸ K) = 1 := congrArg Prod.fst ht
    have htK : t.val ∈ K := (QuotientGroup.eq_one_iff (N := K) t.val).mp htq
    have htB : B t = 1 := congrArg Prod.snd ht
    have hdt : d t = d w := by
      change d (φ ^ ((m : ℤ) * k)) = d w
      rw [map_zpow, hφ]
      apply Multiplicative.toAdd.injective
      rw [Int.toAdd_zpow]
      change 1 * ((m : ℤ) * k) = (d w).toAdd
      rw [one_mul, hk]
    have hmem : (w * t⁻¹).val ∈ K := K.mul_mem hwKV.1 (K.inv_mem htK)
    have hd : d (w * t⁻¹) = 1 := by rw [map_mul, map_inv, hdt, mul_inv_cancel]
    have hB := hU (w * t⁻¹) (hKU hmem) hd
    rw [map_mul, map_inv, htB, inv_one, mul_one] at hB
    exact MonoidHom.mem_ker.mpr hB
  have hq : Continuous q := QuotientGroup.continuous_mk (N := L)
  have hfDense : DenseRange f :=
    (QuotientGroup.mk'_surjective L).denseRange.comp hW.denseRange_val hq
  have hf : Function.Surjective f := denseRange_discrete.mp hfDense
  let c : (Γ ⧸ L) →* H := f.liftOfSurjective hf ⟨B, hker⟩
  let b : Γ →* H := c.comp q
  have hbCont : Continuous b :=
    (continuous_of_discreteTopology : Continuous (c : (Γ ⧸ L) → H)).comp hq
  have hbW : ∀ w : ↥W, b w.val = B w := by
    intro w
    change c (f w) = B w
    exact f.liftOfRightInverse_comp_apply (Function.surjInv hf)
      (Function.rightInverse_surjInv hf) ⟨B, hker⟩ w
  refine ⟨b, ⟨hbCont, hbW⟩, ?_⟩
  intro b' hb'
  apply DFunLike.coe_injective
  refine Continuous.ext_on hW hb'.1 hbCont ?_
  intro x hx
  exact (hb'.2 ⟨x, hx⟩).trans (hbW ⟨x, hx⟩).symm
