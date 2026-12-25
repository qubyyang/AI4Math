import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators

theorem Conjectures.Erdos.Hgt2FixedTableAvoidance : (∀ (V I J : Type) [DecidableEq V] [DecidableEq I]
  (W : Finset V) (A : Finset I) (D : Finset J) (c : V → I)
  (m : I → ℕ) (yes no : J → Finset V),
  (∀ v ∈ W, c v ∈ A) → (∀ j ∈ D, yes j ⊆ W ∧ no j ⊆ W) →
  let row := fun (X : Finset V) (i : I) => X.filter fun v => c v = i
  let good := W.powerset.filter fun X =>
    (∀ i ∈ A, (row X i).card = m i) ∧
      ∀ j ∈ D, ¬(yes j ⊆ X ∧ Disjoint (no j) X)
  let count := fun P N : Finset V => if Disjoint P N then
    ∏ i ∈ A, if (row P i).card ≤ m i then
      (row (W \ (P ∪ N)) i).card.choose (m i-(row P i).card) else 0
    else 0
  (good.card:ℤ) = ∑ L ∈ D.powerset,
    (-1:ℤ)^L.card * count (L.biUnion yes) (L.biUnion no)) := by
  intro V I J _ _ W A D c m yes no hW hD row good count
  classical
  let T := W.powerset.filter fun X => ∀ i ∈ A, (row X i).card = m i
  let hit := fun (X : Finset V) (j : J) => yes j ⊆ X ∧ Disjoint (no j) X
  have fixed (P N : Finset V) (hP : P ⊆ W) :
      (T.filter fun X => P ⊆ X ∧ Disjoint N X).card = count P N := by
    dsimp only [count]
    by_cases hd : Disjoint P N
    · rw [ite_eq_left hd]
      have hpw : P ⊆ W \ N := Finset.subset_sdiff.mpr ⟨hP, hd⟩
      let choices := fun i =>
        ((row (W \ N) i).powersetCard (m i)).filter fun Y => row P i ⊆ Y
      have spec (i : I) (Y : Finset V) :
          Y ∈ choices i ↔ (Y ⊆ row (W \ N) i ∧ Y.card = m i) ∧ row P i ⊆ Y := by
        simp only [choices, Finset.mem_filter, Finset.mem_powersetCard]
      let families := Finset.pi (β := fun _ : I => Finset V) A choices
      have part (f : ∀ i ∈ A, Finset V) (hf : f ∈ families) (i : I) (hi : i ∈ A) :=
        (spec i (f i hi)).mp (Finset.mem_pi.mp hf i hi)
      calc
        _ = families.card := by
          refine Finset.card_bij (fun X _ i _ => row X i) ?_ ?_ ?_
          · intro X hx
            obtain ⟨ht, hpx, hn⟩ := Finset.mem_filter.mp hx
            obtain ⟨hw, hm⟩ := Finset.mem_filter.mp ht
            have hxw : X ⊆ W \ N :=
              Finset.subset_sdiff.mpr ⟨Finset.mem_powerset.mp hw, hn.symm⟩
            apply Finset.mem_pi.mpr
            intro i hi
            exact (spec i _).mpr ⟨⟨Finset.filter_subset_filter _ hxw, hm i hi⟩,
              Finset.filter_subset_filter _ hpx⟩
          · intro X hx Y hy he
            have cover (Z : Finset V) (hz : Z ∈ T) :
                (A.biUnion fun i => row Z i) = Z := by
              have hzw := Finset.mem_powerset.mp (Finset.mem_filter.mp hz).1
              exact Finset.biUnion_filter_eq_of_maps_to fun v hv => hW v (hzw hv)
            calc
              X = A.biUnion (fun i => row X i) := (cover X (Finset.mem_filter.mp hx).1).symm
              _ = A.biUnion (fun i => row Y i) := by
                apply Finset.biUnion_congr rfl
                intro i hi
                exact congrFun (congrFun he i) hi
              _ = Y := cover Y (Finset.mem_filter.mp hy).1
          · intro f hf
            let X := A.attach.biUnion fun i => f i.val i.property
            have hxw : X ⊆ W \ N := by
              intro v hv
              obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
              exact (Finset.mem_filter.mp ((part f hf i.val i.property).1.1 hvi)).1
            have rows (i : I) (hi : i ∈ A) : row X i = f i hi := by
              ext v
              constructor
              · intro hv
                obtain ⟨hvx, hci⟩ := Finset.mem_filter.mp hv
                obtain ⟨⟨k, hk⟩, _, hvk⟩ := Finset.mem_biUnion.mp hvx
                have hck : c v = k :=
                  (Finset.mem_filter.mp ((part f hf k hk).1.1 hvk)).2
                have hki : k = i := hck.symm.trans hci
                cases hki
                exact hvk
              · intro hv
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, hv⟩,
                    (Finset.mem_filter.mp ((part f hf i hi).1.1 hv)).2⟩
            have hpx : P ⊆ X := by
              intro v hv
              have hi := hW v (hP hv)
              have hvf := (part f hf (c v) hi).2 (Finset.mem_filter.mpr ⟨hv, rfl⟩)
              exact Finset.mem_biUnion.mpr ⟨⟨c v, hi⟩, Finset.mem_attach _ _, hvf⟩
            obtain ⟨hw, hn⟩ := Finset.subset_sdiff.mp hxw
            refine ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr hw, ?_⟩, hpx, hn.symm⟩, ?_⟩
            · intro i hi
              rw [rows i hi]
              exact (part f hf i hi).1.2
            · funext i hi
              exact rows i hi
        _ = ∏ i ∈ A, (choices i).card := Finset.card_pi A choices
        _ = _ := by
          apply Finset.prod_congr rfl
          intro i _
          have hr : row P i ⊆ row (W \ N) i := Finset.filter_subset_filter _ hpw
          by_cases hle : (row P i).card ≤ m i
          · rw [ite_eq_left hle]
            have he : row (W \ (P ∪ N)) i = row (W \ N) i \ row P i := by
              ext v
              simp only [row, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
              tauto
            rw [he, Finset.card_sdiff_of_subset hr]
            exact Finset.card_filter_powersetCard_subset _ _ _ hr hle
          · rw [ite_eq_right hle]
            apply Finset.card_eq_zero.mpr
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro Y hy
            obtain ⟨⟨_, hcard⟩, hsub⟩ := (spec i Y).mp hy
            exact hle ((Finset.card_le_card hsub).trans_eq hcard)
    · rw [ite_eq_right hd]
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      rintro X _ ⟨hpx, hn⟩
      exact hd (hn.symm.mono_left hpx)
  have avoid : good = T.filter (fun X => ∀ j ∈ D, ¬hit X j) := by
    ext X
    simp only [good, T, hit, Finset.mem_filter, and_assoc]
  rw [avoid, Finset.natCast_card_filter]
  calc
    _ = ∑ X ∈ T, ∏ j ∈ D, (1 - (if hit X j then 1 else 0) : ℤ) := by
      apply Finset.sum_congr rfl
      intro X _
      rw [← Finset.prod_boole (p := fun j => ¬hit X j) (s := D)]
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : hit X j <;> simp [h]
    _ = ∑ X ∈ T, ∑ L ∈ D.powerset, (-1 : ℤ)^L.card *
        (if ∀ j ∈ L, hit X j then 1 else 0) := by
      simp only [Finset.prod_sub, Finset.prod_const_one, mul_one, Finset.prod_boole]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro L hL
      have hp : L.biUnion yes ⊆ W := Finset.biUnion_subset_iff_forall_subset.mpr
        fun j hj => (hD j (Finset.mem_powerset.mp hL hj)).1
      have he : (T.filter fun X => ∀ j ∈ L, hit X j) =
          T.filter (fun X => L.biUnion yes ⊆ X ∧ Disjoint (L.biUnion no) X) := by
        apply Finset.filter_congr
        intro X _
        simp only [hit, Finset.biUnion_subset_iff_forall_subset,
          Finset.disjoint_biUnion_left, forall_and]
      rw [← Finset.mul_sum, Finset.sum_boole, he, fixed _ _ hp]
