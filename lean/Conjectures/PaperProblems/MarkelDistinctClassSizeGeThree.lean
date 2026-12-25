import Mathlib.GroupTheory.Index

theorem Conjectures.PaperProblems.MarkelDistinctClassSizeGeThree : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ c : ConjClasses G, 3 ≤ Nat.card c.carrier) := by
  intro G _ _ hinj hne
  obtain ⟨z, hz⟩ := hne
  by_contra h
  have hone : (conjugatesOf (1 : G)).ncard = 1 := by
    have hs : conjugatesOf (1 : G) = {(1 : G)} := by
      ext x
      exact isConj_one_right
    rw [hs, Set.ncard_singleton]
  have htwo (x : G) (hx : x ≠ 1) : (conjugatesOf x).ncard = 2 := by
    have hpos : 0 < (conjugatesOf x).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨x, mem_conjugatesOf_self⟩
    have hlt : ¬ 3 ≤ (conjugatesOf x).ncard := fun hge =>
      h ⟨ConjClasses.mk x, hge⟩
    have hneone : (conjugatesOf x).ncard ≠ 1 := by
      intro heq
      have he := hinj (ConjClasses.mk x) (ConjClasses.mk (1 : G)) (heq.trans hone.symm)
      exact hx (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he))
    omega
  have hall : (Set.univ : Set G) = insert 1 (conjugatesOf z) := by
    refine Set.eq_univ_of_forall (s := insert 1 (conjugatesOf z)) ?_ |>.symm
    intro x
    by_cases hx : x = 1
    · exact Set.mem_insert_iff.mpr (Or.inl hx)
    · have he := hinj (ConjClasses.mk z) (ConjClasses.mk x)
        ((htwo z hz).trans (htwo x hx).symm)
      exact Set.mem_insert_iff.mpr (Or.inr (ConjClasses.mk_eq_mk_iff_isConj.mp he))
  have hout : (1 : G) ∉ conjugatesOf z := fun hc => hz (isConj_one_left.mp hc)
  have hcard : Nat.card G = 3 := by
    rw [← Set.ncard_univ, hall, Set.ncard_insert_of_notMem hout, htwo z hz]
  have hdvd := (Subgroup.centralizer ({z} : Set G)).index_dvd_card
  rw [Subgroup.index_centralizer_eq_ncard, htwo z hz, hcard] at hdvd
  omega
