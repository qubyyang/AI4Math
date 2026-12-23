import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomSeedC08 : (by classical exact ∀ {K : Type*} [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {r : ℝ}, 0 < r → ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (_ : MeasurableSpace I) (_ : MeasurableSingletonClass I) (q : K → I) (k : I → K), Measurable q ∧ ∀ x : K, dist x (k (q x)) ≤ r) := by
  intro K _ _ _ _ _ _ r hr
  classical
  have hcover : (Set.univ : Set K) ⊆ ⋃ x : K, Metric.ball x r := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : K => Metric.ball x r)
    (fun _ => Metric.isOpen_ball) hcover
  have ht_cov : ∀ x : K, ∃ y ∈ t, dist x y < r := fun x => by
    have hx := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hx
    exact hx
  have ht_ne : t.Nonempty := by
    obtain ⟨y, hy, _⟩ := ht_cov (1 : K)
    exact ⟨y, hy⟩
  have hcard_pos : 0 < Fintype.card t := by
    obtain ⟨y, hy⟩ := ht_ne
    exact Fintype.card_pos_iff.mpr ⟨⟨y, hy⟩⟩
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  let k : Fin (Fintype.card t) → K := fun i => (e i).1
  have hex : ∀ x : K, ∃ n : ℕ, ∃ hn : n < Fintype.card t, dist x (k ⟨n, hn⟩) < r := fun x => by
    obtain ⟨y, hy, hdist⟩ := ht_cov x
    let i := e.symm ⟨y, hy⟩
    refine ⟨i.1, i.2, ?_⟩
    have : k ⟨i.1, i.2⟩ = y := by
      change (e (e.symm ⟨y, hy⟩)).1 = y
      simp
    rwa [this]
  let q : K → Fin (Fintype.card t) := fun x => ⟨Nat.find (hex x), (Nat.find_spec (hex x)).1⟩
  refine ⟨Fin (Fintype.card t), inferInstance, ⟨⟨0, hcard_pos⟩⟩, ⊤, inferInstance, q, k, ?_, ?_⟩
  · apply measurable_to_countable'
    intro i
    have hpre : q ⁻¹' {i} =
        {x : K | dist x (k i) < r} ∩
          ⋂ (j : Fin (Fintype.card t)) (_ : j.1 < i.1), {x : K | dist x (k j) < r}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro hq
        refine ⟨?_, ?_⟩
        · have hs := (Nat.find_spec (hex x)).2
          have hfin : (⟨Nat.find (hex x), (Nat.find_spec (hex x)).1⟩ : Fin (Fintype.card t)) = i := hq
          rwa [hfin] at hs
        · intro j hj hdj
          have hi : Nat.find (hex x) = i.1 := congrArg Fin.val hq
          have hlt : j.1 < Nat.find (hex x) := by omega
          exact Nat.find_min (hex x) hlt ⟨j.2, hdj⟩
      · rintro ⟨hdi, hmin⟩
        ext
        change Nat.find (hex x) = i.1
        apply le_antisymm
        · exact Nat.find_min' (hex x) ⟨i.2, hdi⟩
        · by_contra hlt
          push Not at hlt
          have hn := (Nat.find_spec (hex x)).1
          have hd := (Nat.find_spec (hex x)).2
          exact hmin ⟨Nat.find (hex x), hn⟩ hlt hd
    rw [hpre]
    refine MeasurableSet.inter ?_ ?_
    · change MeasurableSet (Metric.ball (k i) r)
      exact Metric.isOpen_ball.measurableSet
    · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
      change MeasurableSet (Metric.ball (k j) r)ᶜ
      exact Metric.isOpen_ball.measurableSet.compl
  · intro x
    exact le_of_lt (Nat.find_spec (hex x)).2
