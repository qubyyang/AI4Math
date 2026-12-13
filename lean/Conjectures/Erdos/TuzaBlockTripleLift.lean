import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace TuzaBlockTripleLiftAux

private lemma k4_pack_le_one {V : Type} [DecidableEq V] {W : Finset V} {P : Finset (Finset V)}
    (hW : W.card = 4)
    (hP : ∀ t ∈ P, t ⊆ W ∧ t.card = 3)
    (hdisj : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) :
    P.card ≤ 1 := by
  by_contra h
  have h2 : 1 < P.card := by omega
  obtain ⟨t, ht, u, hu, htu⟩ := Finset.one_lt_card.mp h2
  have htu_sub : t ∪ u ⊆ W := Finset.union_subset (hP t ht).1 (hP u hu).1
  have hle : (t ∪ u).card ≤ 4 := (Finset.card_le_card htu_sub).trans hW.le
  have hint : (t ∩ u).card ≤ 1 := hdisj t ht u hu htu
  have hcard := Finset.card_union_add_card_inter t u
  have ht3 := (hP t ht).2
  have hu3 := (hP u hu).2
  omega

private lemma k4_cover_ge_two {V : Type} [DecidableEq V] {W : Finset V} {B : Finset (Finset V)}
    (hW : W.card = 4)
    (hB2 : ∀ e ∈ B, e.card = 2)
    (hcov : ∀ t ⊆ W, t.card = 3 → ∃ e ∈ B, e ⊆ t) :
    2 ≤ B.card := by
  by_contra h
  have hle1 : B.card ≤ 1 := by omega
  rcases B.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · obtain ⟨t, htW, ht3⟩ := Finset.exists_subset_card_eq (show 3 ≤ W.card by omega)
    obtain ⟨e, he, _⟩ := hcov t htW ht3
    exact Finset.notMem_empty e he
  · have hBeq : B = {e} := by
      ext f
      simp only [Finset.mem_singleton]
      exact ⟨fun hf => Finset.card_le_one.mp hle1 _ hf _ he, fun hfe => hfe ▸ he⟩
    have he2 : e.card = 2 := hB2 e he
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    by_cases huW : u ∈ W
    · have ht3 : (W.erase u).card = 3 := by rw [Finset.card_erase_of_mem huW, hW]
      obtain ⟨f, hfB, hft⟩ := hcov (W.erase u) (Finset.erase_subset u W) ht3
      rw [hBeq, Finset.mem_singleton] at hfB
      subst hfB
      exact (Finset.notMem_erase u W) (hft hu)
    · obtain ⟨t, htW, ht3⟩ := Finset.exists_subset_card_eq (show 3 ≤ W.card by omega)
      obtain ⟨f, hfB, hft⟩ := hcov t htW ht3
      rw [hBeq, Finset.mem_singleton] at hfB
      subst hfB
      exact huW (htW (hft hu))

private lemma k5_pack_le_two {V : Type} [DecidableEq V] {W : Finset V} {P : Finset (Finset V)}
    (hW : W.card = 5)
    (hP : ∀ t ∈ P, t ⊆ W ∧ t.card = 3)
    (hdisj : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) :
    P.card ≤ 2 := by
  by_contra h
  have h3 : 2 < P.card := by omega
  obtain ⟨t1, ht1, P1, hP1sub, hP1card⟩ :
      ∃ t1 ∈ P, ∃ P1 ⊆ P.erase t1, P1.card = 2 := by
    obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    have hcard : 2 ≤ (P.erase t1).card := by rw [Finset.card_erase_of_mem ht1]; omega
    obtain ⟨P1, hP1sub, hP1card⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨t1, ht1, P1, hP1sub, hP1card⟩
  obtain ⟨t2, ht2', t3, ht3', h23⟩ := Finset.one_lt_card.mp (by omega : 1 < P1.card)
  have ht2 : t2 ∈ P := Finset.mem_of_mem_erase (hP1sub ht2')
  have ht3 : t3 ∈ P := Finset.mem_of_mem_erase (hP1sub ht3')
  have h12 : t1 ≠ t2 := (Finset.mem_erase.mp (hP1sub ht2')).1.symm
  have h13 : t1 ≠ t3 := (Finset.mem_erase.mp (hP1sub ht3')).1.symm
  have h12_union : (t1 ∪ t2).card = 5 := by
    have hle : (t1 ∪ t2).card ≤ 5 :=
      (Finset.card_le_card (Finset.union_subset (hP t1 ht1).1 (hP t2 ht2).1)).trans hW.le
    have hint : (t1 ∩ t2).card ≤ 1 := hdisj t1 ht1 t2 ht2 h12
    have hcard := Finset.card_union_add_card_inter t1 t2
    have h1 := (hP t1 ht1).2
    have h2 := (hP t2 ht2).2
    omega
  have hWeq : t1 ∪ t2 = W :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset (hP t1 ht1).1 (hP t2 ht2).1)
      (by rw [h12_union, hW])
  have ht3sub : t3 ⊆ (t3 ∩ t1) ∪ (t3 ∩ t2) := by
    intro x hx
    have hxW : x ∈ t1 ∪ t2 := hWeq.symm ▸ (hP t3 ht3).1 hx
    rcases Finset.mem_union.mp hxW with hx1 | hx2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hx1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hx2⟩)
  have h3le : t3.card ≤ (t3 ∩ t1).card + (t3 ∩ t2).card :=
    (Finset.card_le_card ht3sub).trans (Finset.card_union_le _ _)
  have hi1 : (t3 ∩ t1).card ≤ 1 := hdisj t3 ht3 t1 ht1 h13.symm
  have hi2 : (t3 ∩ t2).card ≤ 1 := hdisj t3 ht3 t2 ht2 h23.symm
  have ht3c := (hP t3 ht3).2
  omega

private lemma k5_cover_ge_four {V : Type} [DecidableEq V] {W : Finset V} {B : Finset (Finset V)}
    (hW : W.card = 5)
    (hB : B ⊆ W.powersetCard 2)
    (hcov : ∀ t ⊆ W, t.card = 3 → ∃ e ∈ B, e ⊆ t) :
    4 ≤ B.card := by
  by_contra h
  have hB3 : B.card ≤ 3 := by omega
  have hsum : ∑ v ∈ W, (B.filter (fun e => v ∈ e)).card = 2 * B.card := by
    have h1 : ∑ v ∈ W, (B.filter (fun e => v ∈ e)).card =
        ∑ v ∈ W, ∑ e ∈ B, if v ∈ e then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∑ e ∈ B, ∑ v ∈ W, (if v ∈ e then 1 else 0) = ∑ _e ∈ B, 2 := by
      refine Finset.sum_congr rfl fun e he => ?_
      have heW := Finset.mem_powersetCard.mp (hB he)
      rw [← Finset.card_filter]
      have hfeq : W.filter (fun v => v ∈ e) = e := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun hv => hv.2, fun hv => ⟨heW.1 hv, hv⟩⟩
      rw [hfeq, heW.2]
    rw [h2, Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.cast_id]
  have hex_deg : ∃ v ∈ W, (B.filter (fun e => v ∈ e)).card ≤ 1 := by
    by_contra hall
    push Not at hall
    have hge : ∑ _v ∈ W, 2 ≤ ∑ v ∈ W, (B.filter (fun e => v ∈ e)).card :=
      Finset.sum_le_sum fun v hv => hall v hv
    rw [Finset.sum_const, hW, nsmul_eq_mul, hsum] at hge
    omega
  obtain ⟨v, hvW, hvdeg⟩ := hex_deg
  have hsub_of_no_inc : ∀ U ⊆ W.erase v, (∀ e ∈ B, v ∈ e → Disjoint e U) →
      U.powersetCard 2 ⊆ B := by
    intro U hUW hno e he
    have heU := Finset.mem_powersetCard.mp he
    have hvnotU : v ∉ U := fun hv => (Finset.notMem_erase v W) (hUW hv)
    have hvnote : v ∉ e := fun hv => hvnotU (heU.1 hv)
    have htW : insert v e ⊆ W :=
      Finset.insert_subset hvW (heU.1.trans (hUW.trans (Finset.erase_subset v W)))
    have ht3 : (insert v e).card = 3 := by rw [Finset.card_insert_of_notMem hvnote, heU.2]
    obtain ⟨f, hfB, hft⟩ := hcov (insert v e) htW ht3
    have hf2 : f.card = 2 := (Finset.mem_powersetCard.mp (hB hfB)).2
    have hvnf : v ∉ f := by
      intro hvf
      have hfe_sub : f.erase v ⊆ e := by
        intro x hx
        have hxf := (Finset.mem_erase.mp hx).2
        have hxv := (Finset.mem_erase.mp hx).1
        exact (Finset.mem_insert.mp (hft hxf)).resolve_left hxv
      have hpos : 0 < (f.erase v).card := by rw [Finset.card_erase_of_mem hvf, hf2]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact Finset.disjoint_left.mp (hno f hfB hvf) (Finset.mem_of_mem_erase hx) (heU.1 (hfe_sub hx))
    have hfe : f ⊆ e := by
      intro x hx
      have hxv : x ≠ v := fun h => hvnf (h ▸ hx)
      exact (Finset.mem_insert.mp (hft hx)).resolve_left hxv
    have heq : f = e := Finset.eq_of_subset_of_card_le hfe (by rw [hf2, heU.2])
    exact heq ▸ hfB
  rcases Nat.eq_zero_or_pos (B.filter (fun e => v ∈ e)).card with h0 | h1
  · have hno : ∀ e ∈ B, v ∈ e → Disjoint e (W.erase v) := fun e he hv => by
      have : e ∈ B.filter (fun e => v ∈ e) := Finset.mem_filter.mpr ⟨he, hv⟩
      rw [Finset.card_eq_zero.mp h0] at this
      exact (Finset.notMem_empty e this).elim
    have hsub : (W.erase v).powersetCard 2 ⊆ B :=
      hsub_of_no_inc (W.erase v) Finset.Subset.rfl hno
    have hcard : ((W.erase v).powersetCard 2).card ≤ B.card := Finset.card_le_card hsub
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hvW, hW] at hcard
    have hch : Nat.choose (5 - 1) 2 = 6 := by decide
    omega
  · obtain ⟨e0, he0⟩ := Finset.card_pos.mp h1
    have he0B : e0 ∈ B := (Finset.mem_filter.mp he0).1
    have hve0 : v ∈ e0 := (Finset.mem_filter.mp he0).2
    have he0eq : B.filter (fun e => v ∈ e) = {e0} := by
      ext f
      simp only [Finset.mem_singleton]
      exact ⟨fun hf => Finset.card_le_one.mp hvdeg _ hf _ he0, fun hfe => hfe ▸ he0⟩
    have he02 : e0.card = 2 := (Finset.mem_powersetCard.mp (hB he0B)).2
    have hpos : 0 < (e0.erase v).card := by rw [Finset.card_erase_of_mem hve0, he02]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    have hue0 : u ∈ e0 := (Finset.mem_erase.mp hu).2
    have huW : u ∈ W.erase v :=
      Finset.mem_erase.mpr ⟨huv, (Finset.mem_powersetCard.mp (hB he0B)).1 hue0⟩
    let U : Finset V := (W.erase v).erase u
    have hUcard : U.card = 3 := by
      rw [Finset.card_erase_of_mem huW, Finset.card_erase_of_mem hvW, hW]
    have hno : ∀ e ∈ B, v ∈ e → Disjoint e U := by
      intro e he hve
      have heq : e = e0 := Finset.mem_singleton.mp (he0eq ▸ Finset.mem_filter.mpr ⟨he, hve⟩)
      subst heq
      rw [Finset.disjoint_left]
      intro x hxe hxU
      have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxU)).1
      have hxu : x ≠ u := (Finset.mem_erase.mp hxU).1
      have hsub3 : ({v, u, x} : Finset V) ⊆ e := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hve0
        · exact hue0
        · exact hxe
      have h3 : ({v, u, x} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv.symm, hxv.symm]),
          Finset.card_insert_of_notMem (by simp [hxu.symm]), Finset.card_singleton]
      have hle := Finset.card_le_card hsub3
      omega
    have hsub : U.powersetCard 2 ⊆ B := hsub_of_no_inc U (Finset.erase_subset u _) hno
    have he0not : e0 ∉ U.powersetCard 2 := fun h => by
      have hvU : v ∈ U := (Finset.mem_powersetCard.mp h).1 hve0
      exact (Finset.notMem_erase v W) (Finset.mem_of_mem_erase hvU)
    have hsub2 : insert e0 (U.powersetCard 2) ⊆ B := Finset.insert_subset he0B hsub
    have hcard := Finset.card_le_card hsub2
    rw [Finset.card_insert_of_notMem he0not, Finset.card_powersetCard, hUcard] at hcard
    have hch : Nat.choose 3 2 = 3 := by decide
    omega

private lemma k4_exists_pack_avoid_star {V : Type} [DecidableEq V] (W : Finset V)
    (hW : W.card = 4) (v : V) :
    ∃ P : Finset (Finset V), P.card = 1 ∧ (∀ t ∈ P, t ⊆ W ∧ t.card = 3 ∧ v ∉ t) := by
  by_cases hv : v ∈ W
  · refine ⟨{W.erase v}, Finset.card_singleton _, fun t ht => ?_⟩
    rw [Finset.mem_singleton.mp ht]
    exact ⟨Finset.erase_subset v W, by rw [Finset.card_erase_of_mem hv, hW], Finset.notMem_erase v W⟩
  · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    refine ⟨{W.erase u}, Finset.card_singleton _, fun t ht => ?_⟩
    rw [Finset.mem_singleton.mp ht]
    exact ⟨Finset.erase_subset u W, by rw [Finset.card_erase_of_mem hu, hW],
      fun h => hv (Finset.mem_of_mem_erase h)⟩

private lemma k5_exists_pack_avoid_two_star {V : Type} [DecidableEq V] (W : Finset V)
    (hW : W.card = 5) (v u1 u2 : V) :
    ∃ P : Finset (Finset V), P.card = 2 ∧
      (∀ t ∈ P, t ⊆ W ∧ t.card = 3) ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ t ∈ P, ∀ e : Finset V, e.card = 2 → v ∈ e → e ⊆ {v, u1, u2} → ¬ e ⊆ t) := by
  by_cases hvW : v ∈ W
  · let W' : Finset V := W.erase v
    have hW' : W'.card = 4 := by rw [Finset.card_erase_of_mem hvW, hW]
    let S0 : Finset V := ({u1, u2} : Finset V) ∩ W'
    have hS0sub : S0 ⊆ W' := Finset.inter_subset_right
    have hS0card : S0.card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans
        ((Finset.card_insert_le u1 {u2}).trans (by simp))
    have hexAB : ∃ A ⊆ W', S0 ⊆ A ∧ A.card = 2 := by
      have hdiff : 2 - S0.card ≤ (W' \ S0).card := by
        rw [Finset.card_sdiff_of_subset hS0sub, hW']; omega
      obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hdiff
      have hdisj : Disjoint S0 R := Finset.disjoint_sdiff.mono_right hRsub
      refine ⟨S0 ∪ R, Finset.union_subset hS0sub (hRsub.trans Finset.sdiff_subset),
        Finset.subset_union_left, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega
    obtain ⟨A, hAW', hS0A, hAcard⟩ := hexAB
    let B : Finset V := W' \ A
    have hBcard : B.card = 2 := by rw [Finset.card_sdiff_of_subset hAW', hW', hAcard]
    obtain ⟨c, hcB, d, hdB, hcd⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have hcnotA : c ∉ A := (Finset.mem_sdiff.mp hcB).2
    have hdnA : d ∉ A := (Finset.mem_sdiff.mp hdB).2
    have hcW : c ∈ W := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hcB).1
    have hdW : d ∈ W := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hdB).1
    have hcv : c ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hcB).1).1
    have hdv : d ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hdB).1).1
    have hvnotA : v ∉ A := fun h => (Finset.notMem_erase v W) (hAW' h)
    let t1 : Finset V := insert c A
    let t2 : Finset V := {c, d, v}
    have ht1sub : t1 ⊆ W := Finset.insert_subset hcW (hAW'.trans (Finset.erase_subset v W))
    have ht1card : t1.card = 3 := by rw [Finset.card_insert_of_notMem hcnotA, hAcard]
    have ht2sub : t2 ⊆ W := by
      intro x hx; simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have ht2card : t2.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcd, hcv]),
        Finset.card_insert_of_notMem (by simp [hdv]), Finset.card_singleton]
    have hint : t1 ∩ t2 ⊆ {c} := by
      intro x hx
      have hx1 := (Finset.mem_inter.mp hx).1
      have hx2 := (Finset.mem_inter.mp hx).2
      simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl | rfl
      · exact Finset.mem_singleton_self x
      · rcases Finset.mem_insert.mp hx1 with h | h
        · exact (hcd h.symm).elim
        · exact (hdnA h).elim
      · rcases Finset.mem_insert.mp hx1 with h | h
        · exact (hcv h.symm).elim
        · exact (hvnotA h).elim
    have h12ne : t1 ≠ t2 := fun h => by
      have hv1 : v ∈ t1 := h ▸ by simp [t2]
      rcases Finset.mem_insert.mp hv1 with h1 | h1
      · exact hcv h1.symm
      · exact hvnotA h1
    refine ⟨{t1, t2}, by rw [Finset.card_insert_of_notMem (by simp [h12ne]), Finset.card_singleton],
      ?_, ?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨ht1sub, ht1card⟩
      · exact ⟨ht2sub, ht2card⟩
    · intro t ht u hu htu
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht hu
      rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
      · exact (htu rfl).elim
      · exact (Finset.card_le_card hint).trans (by simp)
      · rw [Finset.inter_comm]; exact (Finset.card_le_card hint).trans (by simp)
      · exact (htu rfl).elim
    · intro t ht e he2 hve hesub het
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · have hv1 : v ∈ t1 := het hve
        rcases Finset.mem_insert.mp hv1 with h1 | h1
        · exact hcv h1.symm
        · exact hvnotA h1
      · have hpos : 0 < (e.erase v).card := by rw [Finset.card_erase_of_mem hve, he2]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
        have hxe : x ∈ e := (Finset.mem_erase.mp hx).2
        have hxt2 : x ∈ t2 := het hxe
        have hx12 : x = u1 ∨ x = u2 := by
          have := hesub hxe
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h
          · exact (hxv h).elim
          · exact Or.inl h
          · exact Or.inr h
        simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hxt2
        rcases hxt2 with rfl | rfl | rfl
        · exact hcnotA (hS0A (Finset.mem_inter.mpr ⟨by simp [hx12], (Finset.mem_sdiff.mp hcB).1⟩))
        · exact hdnA (hS0A (Finset.mem_inter.mpr ⟨by simp [hx12], (Finset.mem_sdiff.mp hdB).1⟩))
        · exact hxv rfl
  · obtain ⟨v', hv'W⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    let W' : Finset V := W.erase v'
    have hW' : W'.card = 4 := by rw [Finset.card_erase_of_mem hv'W, hW]
    obtain ⟨A, hAW', hAcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ W'.card by omega)
    let B : Finset V := W' \ A
    have hBcard : B.card = 2 := by rw [Finset.card_sdiff_of_subset hAW', hW', hAcard]
    obtain ⟨c, hcB, d, hdB, hcd⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have hcnotA : c ∉ A := (Finset.mem_sdiff.mp hcB).2
    have hdnA : d ∉ A := (Finset.mem_sdiff.mp hdB).2
    have hcW : c ∈ W := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hcB).1
    have hdW : d ∈ W := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hdB).1
    have hcv : c ≠ v' := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hcB).1).1
    have hdv : d ≠ v' := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hdB).1).1
    have hvnotA : v' ∉ A := fun h => (Finset.notMem_erase v' W) (hAW' h)
    let t1 : Finset V := insert c A
    let t2 : Finset V := {c, d, v'}
    have ht1sub : t1 ⊆ W := Finset.insert_subset hcW (hAW'.trans (Finset.erase_subset v' W))
    have ht1card : t1.card = 3 := by rw [Finset.card_insert_of_notMem hcnotA, hAcard]
    have ht2sub : t2 ⊆ W := by
      intro x hx; simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have ht2card : t2.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hcd, hcv]),
        Finset.card_insert_of_notMem (by simp [hdv]), Finset.card_singleton]
    have hint : t1 ∩ t2 ⊆ {c} := by
      intro x hx
      have hx1 := (Finset.mem_inter.mp hx).1
      have hx2 := (Finset.mem_inter.mp hx).2
      simp only [t2, Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl | rfl
      · exact Finset.mem_singleton_self x
      · rcases Finset.mem_insert.mp hx1 with h | h
        · exact (hcd h.symm).elim
        · exact (hdnA h).elim
      · rcases Finset.mem_insert.mp hx1 with h | h
        · exact (hcv h.symm).elim
        · exact (hvnotA h).elim
    have h12ne : t1 ≠ t2 := fun h => by
      have hv1 : v' ∈ t1 := h ▸ by simp [t2]
      rcases Finset.mem_insert.mp hv1 with h1 | h1
      · exact hcv h1.symm
      · exact hvnotA h1
    refine ⟨{t1, t2}, by rw [Finset.card_insert_of_notMem (by simp [h12ne]), Finset.card_singleton],
      ?_, ?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨ht1sub, ht1card⟩
      · exact ⟨ht2sub, ht2card⟩
    · intro t ht u hu htu
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht hu
      rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
      · exact (htu rfl).elim
      · exact (Finset.card_le_card hint).trans (by simp)
      · rw [Finset.inter_comm]; exact (Finset.card_le_card hint).trans (by simp)
      · exact (htu rfl).elim
    · intro t ht e _ hve _ het
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hvW (ht1sub (het hve))
      · exact hvW (ht2sub (het hve))

private lemma k4_exists_cover_with_edge {V : Type} [DecidableEq V] (W : Finset V)
    (hW : W.card = 4) (e : Finset V) (he : e ∈ W.powersetCard 2) :
    ∃ B : Finset (Finset V), B ⊆ W.powersetCard 2 ∧ B.card = 2 ∧ e ∈ B ∧
      (∀ t ⊆ W, t.card = 3 → ∃ f ∈ B, f ⊆ t) := by
  have heW := Finset.mem_powersetCard.mp he
  let e' : Finset V := W \ e
  have he'card : e'.card = 2 := by rw [Finset.card_sdiff_of_subset heW.1, hW, heW.2]
  have he'mem : e' ∈ W.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, he'card⟩
  have hne : e ≠ e' := fun h => by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have hu' : u ∈ e' := h ▸ hu
    exact (Finset.mem_sdiff.mp hu').2 hu
  refine ⟨{e, e'}, ?_, by rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton],
    by simp, ?_⟩
  · intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> assumption
  · intro t htW ht3
    have hunion : (t ∩ e) ∪ (t ∩ e') = t := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, e', Finset.mem_sdiff]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hxe : x ∈ e
        · exact Or.inl ⟨hx, hxe⟩
        · exact Or.inr ⟨hx, htW hx, hxe⟩
    have hdisj : Disjoint (t ∩ e) (t ∩ e') :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hsum : (t ∩ e).card + (t ∩ e').card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, ht3]
    by_cases h2 : 2 ≤ (t ∩ e).card
    · have hEq : t ∩ e = e :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact ⟨e, by simp, hEq ▸ Finset.inter_subset_left⟩
    · have h2' : 2 ≤ (t ∩ e').card := by omega
      have hEq : t ∩ e' = e' :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact ⟨e', by simp, hEq ▸ Finset.inter_subset_left⟩

private lemma k5_exists_cover_with_edge {V : Type} [DecidableEq V] (W : Finset V)
    (hW : W.card = 5) (e : Finset V) (he : e ∈ W.powersetCard 2) :
    ∃ B : Finset (Finset V), B ⊆ W.powersetCard 2 ∧ B.card = 4 ∧ e ∈ B ∧
      (∀ t ⊆ W, t.card = 3 → ∃ f ∈ B, f ⊆ t) := by
  have heW := Finset.mem_powersetCard.mp he
  let R : Finset V := W \ e
  have hRcard : R.card = 3 := by rw [Finset.card_sdiff_of_subset heW.1, hW, heW.2]
  let B : Finset (Finset V) := insert e (R.powersetCard 2)
  have henot : e ∉ R.powersetCard 2 := fun h => by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h).1 hu)).2 hu
  have hBcard : B.card = 4 := by
    rw [Finset.card_insert_of_notMem henot, Finset.card_powersetCard, hRcard]
    decide
  refine ⟨B, ?_, hBcard, Finset.mem_insert_self _ _, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hfR
    · exact he
    · have hf' := Finset.mem_powersetCard.mp hfR
      exact Finset.mem_powersetCard.mpr ⟨hf'.1.trans Finset.sdiff_subset, hf'.2⟩
  · intro t htW ht3
    have hunion : (t ∩ e) ∪ (t ∩ R) = t := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hxe : x ∈ e
        · exact Or.inl ⟨hx, hxe⟩
        · exact Or.inr ⟨hx, htW hx, hxe⟩
    have hdisj : Disjoint (t ∩ e) (t ∩ R) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hsum : (t ∩ e).card + (t ∩ R).card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, ht3]
    by_cases h2 : 2 ≤ (t ∩ e).card
    · have hEq : t ∩ e = e :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact ⟨e, Finset.mem_insert_self _ _, hEq ▸ Finset.inter_subset_left⟩
    · have h2' : 2 ≤ (t ∩ R).card := by omega
      obtain ⟨f, hfsub, hf2⟩ := Finset.exists_subset_card_eq h2'
      refine ⟨f, Finset.mem_insert_of_mem (Finset.mem_powersetCard.mpr
        ⟨hfsub.trans Finset.inter_subset_right, hf2⟩), hfsub.trans Finset.inter_subset_left⟩

private lemma blocks_no_slack {V : Type} [Fintype V] [DecidableEq V]
    {D L : Finset (Finset V)}
    (hE2 : ∀ e ∈ D, e.card = 2)
    (hL1 : ∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ D)
    (hL2 : ∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1)
    (hL3 : ∀ t ∈ ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D),
      ∃ K ∈ L, t ⊆ K) :
    ¬ (∃ P B : Finset (Finset V),
      (P ⊆ ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D) ∧
        (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1)) ∧
      (B ⊆ D ∧ ∀ t ∈ ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D),
        ∃ e ∈ B, e ⊆ t) ∧
      B.card + 1 ≤ 2 * P.card) := by
  classical
  rintro ⟨P, B, ⟨hPsub, hPdisj⟩, ⟨hBsub, hBcov⟩, hslack⟩
  let triD := ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)
  let PW (W : Finset V) : Finset (Finset V) := P.filter (fun t => t ⊆ W)
  let BW (W : Finset V) : Finset (Finset V) := B ∩ W.powersetCard 2
  have hP_le : P.card ≤ ∑ W ∈ L, (PW W).card := by
    have hsub : P ⊆ L.biUnion PW := by
      intro t ht
      obtain ⟨W, hWL, htW⟩ := hL3 t (hPsub ht)
      exact Finset.mem_biUnion.mpr ⟨W, hWL, Finset.mem_filter.mpr ⟨ht, htW⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hB_disj : Set.PairwiseDisjoint (L : Set (Finset V)) BW := by
    intro W1 hW1 W2 hW2 hne
    show Disjoint (BW W1) (BW W2)
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := Finset.mem_powersetCard.mp (Finset.mem_inter.mp he1).2
    have h2 := Finset.mem_powersetCard.mp (Finset.mem_inter.mp he2).2
    have hsub : e ⊆ W1 ∩ W2 := Finset.subset_inter h1.1 h2.1
    have hle := (Finset.card_le_card hsub).trans (hL2 W1 hW1 W2 hW2 hne)
    omega
  have hB_ge : ∑ W ∈ L, (BW W).card ≤ B.card := by
    rw [← Finset.card_biUnion hB_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left)
  have hperW : ∀ W ∈ L, 2 * (PW W).card ≤ (BW W).card := by
    intro W hWL
    have hWprop : ∀ t ∈ PW W, t ⊆ W ∧ t.card = 3 := fun t ht => by
      have htP := (Finset.mem_filter.mp ht).1
      have htW := (Finset.mem_filter.mp ht).2
      have ht3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hPsub htP)).1).2
      exact ⟨htW, ht3⟩
    have hWdisj : ∀ t ∈ PW W, ∀ u ∈ PW W, t ≠ u → (t ∩ u).card ≤ 1 := fun t ht u hu hne =>
      hPdisj t (Finset.mem_filter.mp ht).1 u (Finset.mem_filter.mp hu).1 hne
    have hWcov : ∀ t ⊆ W, t.card = 3 → ∃ e ∈ BW W, e ⊆ t := by
      intro t htW ht3
      have httri : t ∈ triD := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht3⟩,
          (Finset.powersetCard_mono htW).trans (hL1 W hWL).2⟩
      obtain ⟨e, heB, het⟩ := hBcov t httri
      refine ⟨e, Finset.mem_inter.mpr ⟨heB,
        Finset.mem_powersetCard.mpr ⟨het.trans htW, hE2 e (hBsub heB)⟩⟩, het⟩
    rcases (hL1 W hWL).1 with h4 | h5
    · have hp1 := k4_pack_le_one h4 hWprop hWdisj
      have hc2 : 2 ≤ (BW W).card :=
        k4_cover_ge_two h4 (fun e he => hE2 e (hBsub (Finset.mem_inter.mp he).1)) hWcov
      omega
    · have hp2 := k5_pack_le_two h5 hWprop hWdisj
      have hc4 : 4 ≤ (BW W).card := k5_cover_ge_four h5 Finset.inter_subset_right hWcov
      omega
  have hsum_le : 2 * P.card ≤ B.card := by
    calc
      2 * P.card ≤ 2 * ∑ W ∈ L, (PW W).card := Nat.mul_le_mul_left 2 hP_le
      _ = ∑ W ∈ L, 2 * (PW W).card := Finset.mul_sum _ _ _
      _ ≤ ∑ W ∈ L, (BW W).card := Finset.sum_le_sum hperW
      _ ≤ B.card := hB_ge
  omega

private lemma blocks_exists_cover {V : Type} [Fintype V] [DecidableEq V]
    {Y L : Finset (Finset V)}
    (hL1 : ∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ Y)
    (hL2 : ∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1)
    (hL3 : ∀ t ∈ ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ Y),
      ∃ K ∈ L, t ⊆ K)
    (e0 : Finset V) (W0 : Finset V)
    (hopt : (W0 ∈ L ∧ e0 ∈ W0.powersetCard 2) ∨ W0 ∉ L) :
    ∃ B : Finset (Finset V),
      B ⊆ Y ∧
      B.card = 2 * ∑ W ∈ L, (if W.card = 4 then 1 else 2) ∧
      (∀ t ∈ ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ Y),
        ∃ e ∈ B, e ⊆ t) ∧
      (W0 ∈ L → e0 ∈ B) := by
  classical
  have hBW_ex : ∀ W : Finset V, ∃ BW : Finset (Finset V),
      W ∈ L →
      BW ⊆ W.powersetCard 2 ∧
      BW.card = 2 * (if W.card = 4 then 1 else 2) ∧
      (∀ t ⊆ W, t.card = 3 → ∃ f ∈ BW, f ⊆ t) ∧
      (W = W0 → e0 ∈ BW) := by
    intro W
    by_cases hWL : W ∈ L
    · have hex_e : ∃ e ∈ W.powersetCard 2, (W = W0 → e = e0) := by
        by_cases hW0 : W = W0
        · subst hW0
          rcases hopt with ⟨_, he0⟩ | hnot
          · exact ⟨e0, he0, fun _ => rfl⟩
          · exact (hnot hWL).elim
        · have h2le : 2 ≤ W.card := by rcases (hL1 W hWL).1 with h4 | h5 <;> omega
          obtain ⟨e, heW, he2⟩ := Finset.exists_subset_card_eq h2le
          exact ⟨e, Finset.mem_powersetCard.mpr ⟨heW, he2⟩, fun h => (hW0 h).elim⟩
      obtain ⟨e, heW, heEq⟩ := hex_e
      rcases (hL1 W hWL).1 with h4 | h5
      · obtain ⟨BW, hsub, hcard, heB, hcov⟩ := k4_exists_cover_with_edge W h4 e heW
        refine ⟨BW, fun _ => ⟨hsub, by rw [ite_eq_left h4]; omega, hcov, fun h => heEq h ▸ heB⟩⟩
      · obtain ⟨BW, hsub, hcard, heB, hcov⟩ := k5_exists_cover_with_edge W h5 e heW
        refine ⟨BW, fun _ => ⟨hsub, by rw [ite_eq_right (by omega)]; omega, hcov, fun h => heEq h ▸ heB⟩⟩
    · exact ⟨∅, fun h => (hWL h).elim⟩
  choose BW hBW using hBW_ex
  have hdisj : Set.PairwiseDisjoint (L : Set (Finset V)) BW := by
    intro W1 hW1 W2 hW2 hne
    show Disjoint (BW W1) (BW W2)
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := Finset.mem_powersetCard.mp ((hBW W1 hW1).1 he1)
    have h2 := Finset.mem_powersetCard.mp ((hBW W2 hW2).1 he2)
    have hle := (Finset.card_le_card (Finset.subset_inter h1.1 h2.1)).trans (hL2 W1 hW1 W2 hW2 hne)
    omega
  refine ⟨L.biUnion BW, ?_, ?_, ?_, ?_⟩
  · exact Finset.biUnion_subset.mpr fun W hW => (hBW W hW).1.trans (hL1 W hW).2
  · rw [Finset.card_biUnion hdisj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun W hW => (hBW W hW).2.1
  · intro t ht
    obtain ⟨W, hWL, htW⟩ := hL3 t ht
    have ht3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
    obtain ⟨f, hfBW, hft⟩ := (hBW W hWL).2.2.1 t htW ht3
    exact ⟨f, Finset.mem_biUnion.mpr ⟨W, hWL, hfBW⟩, hft⟩
  · intro hW0L
    exact Finset.mem_biUnion.mpr ⟨W0, hW0L, (hBW W0 hW0L).2.2.2 rfl⟩

private lemma blocks_exists_pack_avoid {V : Type} [Fintype V] [DecidableEq V]
    {Y L : Finset (Finset V)}
    (hL1 : ∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ Y)
    (hL2 : ∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1)
    (S : Finset (Finset V))
    (hS : ∀ W ∈ L, ∃ v u1 u2 : V, ∀ e ∈ S, e ⊆ W → e.card = 2 ∧ v ∈ e ∧ e ⊆ {v, u1, u2}) :
    ∃ P : Finset (Finset V),
      P ⊆ ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ Y) ∧
      P.card = ∑ W ∈ L, (if W.card = 4 then 1 else 2) ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ t ∈ P, ∀ e ∈ S, ¬ e ⊆ t) := by
  classical
  have hPW_ex : ∀ W : Finset V, ∃ PW : Finset (Finset V),
      W ∈ L →
      PW.card = (if W.card = 4 then 1 else 2) ∧
      (∀ t ∈ PW, t ⊆ W ∧ t.card = 3) ∧
      (∀ t ∈ PW, ∀ u ∈ PW, t ≠ u → (t ∩ u).card ≤ 1) ∧
      (∀ t ∈ PW, ∀ e ∈ S, ¬ e ⊆ t) := by
    intro W
    by_cases hWL : W ∈ L
    · obtain ⟨v, u1, u2, hWv⟩ := hS W hWL
      rcases (hL1 W hWL).1 with h4 | h5
      · obtain ⟨PW, hcard, hprop⟩ := k4_exists_pack_avoid_star W h4 v
        refine ⟨PW, fun _ => ⟨by rw [ite_eq_left h4]; exact hcard,
          fun t ht => ⟨(hprop t ht).1, (hprop t ht).2.1⟩,
          fun t ht u hu hne => by
            have := Finset.card_le_one.mp (by omega : PW.card ≤ 1) _ ht _ hu
            exact (hne this).elim,
          fun t ht e heS het => by
            have heW : e ⊆ W := het.trans (hprop t ht).1
            exact (hprop t ht).2.2 (het (hWv e heS heW).2.1)⟩⟩
      · obtain ⟨PW, hcard, hprop, hdisj, havoid⟩ := k5_exists_pack_avoid_two_star W h5 v u1 u2
        refine ⟨PW, fun _ => ⟨by rw [ite_eq_right (by omega)]; exact hcard, hprop, hdisj,
          fun t ht e heS het => by
            have heW : e ⊆ W := het.trans (hprop t ht).1
            obtain ⟨he2, hve, hesub⟩ := hWv e heS heW
            exact havoid t ht e he2 hve hesub het⟩⟩
    · exact ⟨∅, fun h => (hWL h).elim⟩
  choose PW hPW using hPW_ex
  have hdisj : Set.PairwiseDisjoint (L : Set (Finset V)) PW := by
    intro W1 hW1 W2 hW2 hne
    show Disjoint (PW W1) (PW W2)
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have h1 := (hPW W1 hW1).2.1 t ht1
    have h2 := (hPW W2 hW2).2.1 t ht2
    have hle := (Finset.card_le_card (Finset.subset_inter h1.1 h2.1)).trans (hL2 W1 hW1 W2 hW2 hne)
    omega
  refine ⟨L.biUnion PW, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨W, hWL, htW⟩ := Finset.mem_biUnion.mp ht
    have htprop := (hPW W hWL).2.1 t htW
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htprop.2⟩,
      (Finset.powersetCard_mono htprop.1).trans (hL1 W hWL).2⟩
  · rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun W hW => (hPW W hW).1
  · intro t ht u hu htu
    obtain ⟨W1, hW1, ht1⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨W2, hW2, hu2⟩ := Finset.mem_biUnion.mp hu
    by_cases hW : W1 = W2
    · subst hW
      exact (hPW W1 hW1).2.2.1 t ht1 u hu2 htu
    · have hsub : t ∩ u ⊆ W1 ∩ W2 :=
        Finset.inter_subset_inter ((hPW W1 hW1).2.1 t ht1).1 ((hPW W2 hW2).2.1 u hu2).1
      exact (Finset.card_le_card hsub).trans (hL2 W1 hW1 W2 hW2 hW)
  · intro t ht e heS
    obtain ⟨W, hWL, htW⟩ := Finset.mem_biUnion.mp ht
    exact (hPW W hWL).2.2.2 t htW e heS

end TuzaBlockTripleLiftAux

theorem Conjectures.Erdos.TuzaBlockTripleLift : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (Q : Finset V),
    let tri := fun D : Finset (Finset V) =>
      ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)
    let pack := fun (D P : Finset (Finset V)) =>
      P ⊆ tri D ∧ (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1)
    let cover := fun (D B : Finset (Finset V)) =>
      B ⊆ D ∧ (∀ t ∈ tri D, ∃ e ∈ B, e ⊆ t)
    let slack := fun D : Finset (Finset V) =>
      ∃ P B : Finset (Finset V), pack D P ∧ cover D B ∧ B.card + 1 ≤ 2 * P.card
    let blocks := fun (D L : Finset (Finset V)) =>
      (∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ D) ∧
      (∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1) ∧
      (∀ t ∈ tri D, ∃ K ∈ L, t ⊆ K)
    let bp := fun D : Finset (Finset V) => ∃ L, blocks D L
    let detached := fun (D : Finset (Finset V)) (K : Finset V) =>
      K.powersetCard 2 ⊆ D ∧ (∀ t ∈ tri D, 2 ≤ (t ∩ K).card → t ⊆ K)
    let Y := E \ Q.powersetCard 2
    let X := E ∪ Q.powersetCard 2
    (∀ e ∈ E, e.card = 2) → Q.card = 3 → bp Y →
    (slack X ∨ bp X) ∧
      (¬ slack X ↔ ∃ K : Finset V, K.card = 4 ∧ Q ⊆ K ∧ detached X K)) := by
  classical
  intro V _ _ E Q tri pack cover slack blocks bp detached Y X hE2 hQ3 hbpY
  obtain ⟨L, hL1, hL2, hL3⟩ := hbpY
  have hX2 : ∀ e ∈ X, e.card = 2 := by
    intro e he
    rcases Finset.mem_union.mp he with heE | heQ
    · exact hE2 e heE
    · exact (Finset.mem_powersetCard.mp heQ).2
  have hYX : Y ⊆ X := Finset.sdiff_subset.trans Finset.subset_union_left
  have hQX : Q.powersetCard 2 ⊆ X := Finset.subset_union_right
  have hXY_eq : X = Y ∪ Q.powersetCard 2 := by
    ext e
    simp only [X, Y, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have htriYX : tri Y ⊆ tri X := fun t ht => by
    have h := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨h.1, h.2.trans hYX⟩
  have hQtri : Q ∈ tri X :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ3⟩, hQX⟩
  -- Step A: detached K_4 containing Q implies bp X
  have hdet_imp_bp : (∃ K : Finset V, K.card = 4 ∧ Q ⊆ K ∧ detached X K) → bp X := by
    rintro ⟨K, hK4, hQK, hKsub, hKdet⟩
    refine ⟨insert K L, ?_, ?_, ?_⟩
    · intro W hW
      rcases Finset.mem_insert.mp hW with rfl | hWL
      · exact ⟨Or.inl hK4, hKsub⟩
      · exact ⟨(hL1 W hWL).1, (hL1 W hWL).2.trans hYX⟩
    · have hKW_le : ∀ W ∈ L, (K ∩ W).card ≤ 1 := by
        intro W hWL
        by_contra h
        have h2 : 2 ≤ (K ∩ W).card := by omega
        obtain ⟨e, hesub, he2⟩ := Finset.exists_subset_card_eq h2
        have hWsubK : W ⊆ K := by
          intro w hwW
          by_cases hwe : w ∈ e
          · exact (Finset.mem_inter.mp (hesub hwe)).1
          · have htW : insert w e ⊆ W :=
              Finset.insert_subset hwW (hesub.trans Finset.inter_subset_right)
            have ht3 : (insert w e).card = 3 := by rw [Finset.card_insert_of_notMem hwe, he2]
            have httri : insert w e ∈ tri X := Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht3⟩,
                (Finset.powersetCard_mono htW).trans ((hL1 W hWL).2.trans hYX)⟩
            have h2int : 2 ≤ (insert w e ∩ K).card := by
              have : e ⊆ insert w e ∩ K :=
                Finset.subset_inter (Finset.subset_insert w e) (hesub.trans Finset.inter_subset_left)
              exact he2 ▸ Finset.card_le_card this
            exact hKdet (insert w e) httri h2int (Finset.mem_insert_self w e)
        have hWcard : 4 ≤ W.card := by rcases (hL1 W hWL).1 with h4 | h5 <;> omega
        have hWeqK : W = K := Finset.eq_of_subset_of_card_le hWsubK (by omega)
        obtain ⟨eQ, heQ⟩ := Finset.card_pos.mp (by
          rw [Finset.card_powersetCard, hQ3]; decide : 0 < (Q.powersetCard 2).card)
        have heQ_in_Y : eQ ∈ Y := (hL1 W hWL).2 (hWeqK ▸ Finset.powersetCard_mono hQK heQ)
        exact (Finset.mem_sdiff.mp heQ_in_Y).2 heQ
      intro W1 hW1 W2 hW2 hne
      rcases Finset.mem_insert.mp hW1 with rfl | h1 <;>
        rcases Finset.mem_insert.mp hW2 with rfl | h2
      · exact (hne rfl).elim
      · exact hKW_le W2 h2
      · rw [Finset.inter_comm]; exact hKW_le W1 h1
      · exact hL2 W1 h1 W2 h2 hne
    · intro t ht
      by_cases htY : t ∈ tri Y
      · obtain ⟨W, hWL, htW⟩ := hL3 t htY
        exact ⟨W, Finset.mem_insert_of_mem hWL, htW⟩
      · have hnotY : ¬ t.powersetCard 2 ⊆ Y := fun h =>
          htY (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, h⟩)
        rw [Finset.not_subset] at hnotY
        obtain ⟨e, het, henotY⟩ := hnotY
        have heX : e ∈ X := (Finset.mem_filter.mp ht).2 het
        have heQ : e ∈ Q.powersetCard 2 := by
          rw [hXY_eq] at heX
          exact (Finset.mem_union.mp heX).resolve_left henotY
        have h2int : 2 ≤ (t ∩ K).card := by
          have hesub : e ⊆ t ∩ K :=
            Finset.subset_inter (Finset.mem_powersetCard.mp het).1
              ((Finset.mem_powersetCard.mp heQ).1.trans hQK)
          exact (Finset.mem_powersetCard.mp heQ).2 ▸ Finset.card_le_card hesub
        exact ⟨K, Finset.mem_insert_self _ _, hKdet t ht h2int⟩
  -- Step B: bp X implies ¬ slack X
  have hbp_no_slack : bp X → ¬ slack X := by
    rintro ⟨L', h1, h2, h3⟩
    exact TuzaBlockTripleLiftAux.blocks_no_slack hX2 h1 h2 h3
  -- Step C: ¬ (∃ K detached) implies slack X
  have hno_det_imp_slack : (¬ ∃ K : Finset V, K.card = 4 ∧ Q ⊆ K ∧ detached X K) → slack X := by
    intro hnodet
    let νL : ℕ := ∑ W ∈ L, (if W.card = 4 then 1 else 2)
    -- Any t ∈ tri Y has (t ∩ Q).card ≤ 1
    have htriY_inter_Q : ∀ t ∈ tri Y, (t ∩ Q).card ≤ 1 := by
      intro t ht
      by_contra h
      have h2 : 2 ≤ (t ∩ Q).card := by omega
      obtain ⟨e, hesub, he2⟩ := Finset.exists_subset_card_eq h2
      have het : e ∈ t.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hesub.trans Finset.inter_subset_left, he2⟩
      have heQ : e ∈ Q.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hesub.trans Finset.inter_subset_right, he2⟩
      exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp ht).2 het)).2 heQ
    -- Any W ∈ L has (W ∩ Q).card ≤ 1
    have hW_inter_Q : ∀ W ∈ L, (W ∩ Q).card ≤ 1 := by
      intro W hWL
      by_contra h
      have h2 : 2 ≤ (W ∩ Q).card := by omega
      obtain ⟨e, hesub, he2⟩ := Finset.exists_subset_card_eq h2
      have heW : e ∈ W.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hesub.trans Finset.inter_subset_left, he2⟩
      have heQ : e ∈ Q.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hesub.trans Finset.inter_subset_right, he2⟩
      exact (Finset.mem_sdiff.mp ((hL1 W hWL).2 heW)).2 heQ
    -- Pages: triangles in tri X \ tri Y other than Q
    let Pages : Finset (Finset V) := (tri X \ tri Y).erase Q
    -- Structure of a page: t ∩ Q has card 2, t \ Q has card 1
    have hpage_struct : ∀ t ∈ Pages, (t ∩ Q).card = 2 ∧ ∃ v, v ∉ Q ∧ t = insert v (t ∩ Q) := by
      intro t ht
      have htneQ : t ≠ Q := (Finset.mem_erase.mp ht).1
      have htsdiff := Finset.mem_sdiff.mp (Finset.mem_erase.mp ht).2
      have htX : t ∈ tri X := htsdiff.1
      have htnotY : t ∉ tri Y := htsdiff.2
      have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htX).1).2
      have hge2 : 2 ≤ (t ∩ Q).card := by
        have hnotY : ¬ t.powersetCard 2 ⊆ Y := fun h =>
          htnotY (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htX).1, h⟩)
        rw [Finset.not_subset] at hnotY
        obtain ⟨e, het, henotY⟩ := hnotY
        have heX : e ∈ X := (Finset.mem_filter.mp htX).2 het
        have heQ : e ∈ Q.powersetCard 2 := by
          rw [hXY_eq] at heX
          exact (Finset.mem_union.mp heX).resolve_left henotY
        have hesub : e ⊆ t ∩ Q :=
          Finset.subset_inter (Finset.mem_powersetCard.mp het).1 (Finset.mem_powersetCard.mp heQ).1
        exact (Finset.mem_powersetCard.mp heQ).2 ▸ Finset.card_le_card hesub
      have hle2 : (t ∩ Q).card ≤ 2 := by
        by_contra h
        have h3 : 3 ≤ (t ∩ Q).card := by omega
        have h1 : t ∩ Q = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have h2 : t ∩ Q = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact htneQ (h1.symm.trans h2)
      have hcard2 : (t ∩ Q).card = 2 := by omega
      have hdiff1 : (t \ Q).card = 1 := by
        have := Finset.card_sdiff_add_card_inter t Q
        omega
      obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hdiff1
      have hvmem : v ∈ t \ Q := hvEq ▸ Finset.mem_singleton_self v
      refine ⟨hcard2, v, (Finset.mem_sdiff.mp hvmem).2, ?_⟩
      ext z
      simp only [Finset.mem_insert, Finset.mem_inter]
      constructor
      · intro hzt
        by_cases hzQ : z ∈ Q
        · exact Or.inr ⟨hzt, hzQ⟩
        · have hzdiff : z ∈ t \ Q := Finset.mem_sdiff.mpr ⟨hzt, hzQ⟩
          rw [hvEq, Finset.mem_singleton] at hzdiff
          exact Or.inl hzdiff
      · rintro (rfl | ⟨hzt, _⟩)
        · exact (Finset.mem_sdiff.mp hvmem).1
        · exact hzt
    let UsedBases : Finset (Finset V) := (Q.powersetCard 2).filter (fun e => ∃ t ∈ Pages, e ⊆ t)
    by_cases hUB1 : UsedBases.card ≤ 1
    · -- Case 1: UsedBases.card ≤ 1
      obtain ⟨P_Y, hPY_sub, hPY_card, hPY_disj, _⟩ :=
        TuzaBlockTripleLiftAux.blocks_exists_pack_avoid hL1 hL2 ∅ (fun W _ => by
          obtain ⟨v, _⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
          exact ⟨v, v, v, fun e he => (Finset.notMem_empty e he).elim⟩)
      obtain ⟨B_Y, hBY_sub, hBY_card, hBY_cov, _⟩ :=
        TuzaBlockTripleLiftAux.blocks_exists_cover hL1 hL2 hL3 ∅ ∅
          (Or.inr fun h0 => by have := (hL1 ∅ h0).1; simp at this)
      have hex_e0 : ∃ e0 ∈ Q.powersetCard 2, ∀ t ∈ Pages, e0 ⊆ t := by
        rcases UsedBases.eq_empty_or_nonempty with hUB0 | ⟨e0, he0UB⟩
        · obtain ⟨e0, he0Q⟩ := Finset.card_pos.mp (by
            rw [Finset.card_powersetCard, hQ3]; decide : 0 < (Q.powersetCard 2).card)
          refine ⟨e0, he0Q, fun t ht => ?_⟩
          have htQ : t ∩ Q ∈ UsedBases := Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, (hpage_struct t ht).1⟩,
              t, ht, Finset.inter_subset_left⟩
          rw [hUB0] at htQ
          exact (Finset.notMem_empty _ htQ).elim
        · refine ⟨e0, (Finset.mem_filter.mp he0UB).1, fun t ht => ?_⟩
          have htQ : t ∩ Q ∈ UsedBases := Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, (hpage_struct t ht).1⟩,
              t, ht, Finset.inter_subset_left⟩
          have heq : t ∩ Q = e0 := Finset.card_le_one.mp hUB1 _ htQ _ he0UB
          exact heq ▸ Finset.inter_subset_left
      obtain ⟨e0, he0Q, he0Pages⟩ := hex_e0
      have hQnotPY : Q ∉ P_Y := fun h => by
        have hle := htriY_inter_Q Q (hPY_sub h)
        rw [Finset.inter_self, hQ3] at hle; omega
      have he0notBY : e0 ∉ B_Y := fun h => (Finset.mem_sdiff.mp (hBY_sub h)).2 he0Q
      refine ⟨insert Q P_Y, insert e0 B_Y, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · exact Finset.insert_subset hQtri (hPY_sub.trans htriYX)
      · intro t ht u hu htu
        rcases Finset.mem_insert.mp ht with rfl | htY <;>
          rcases Finset.mem_insert.mp hu with rfl | huY
        · exact (htu rfl).elim
        · rw [Finset.inter_comm]; exact htriY_inter_Q u (hPY_sub huY)
        · exact htriY_inter_Q t (hPY_sub htY)
        · exact hPY_disj t htY u huY htu
      · exact Finset.insert_subset (hQX he0Q) (hBY_sub.trans hYX)
      · intro t ht
        by_cases htY : t ∈ tri Y
        · obtain ⟨e, heB, het⟩ := hBY_cov t htY
          exact ⟨e, Finset.mem_insert_of_mem heB, het⟩
        · by_cases htQ : t = Q
          · subst htQ
            exact ⟨e0, Finset.mem_insert_self _ _, (Finset.mem_powersetCard.mp he0Q).1⟩
          · have htP : t ∈ Pages := Finset.mem_erase.mpr ⟨htQ, Finset.mem_sdiff.mpr ⟨ht, htY⟩⟩
            exact ⟨e0, Finset.mem_insert_self _ _, he0Pages t htP⟩
      · rw [Finset.card_insert_of_notMem hQnotPY, Finset.card_insert_of_notMem he0notBY,
          hPY_card, hBY_card]
        omega
    · -- UsedBases.card ≥ 2
      by_cases htwo : ∃ t1 ∈ Pages, ∃ t2 ∈ Pages, t1 ∩ Q ≠ t2 ∩ Q ∧ t1 \ Q ≠ t2 \ Q
      · -- Case 2: Two pages with distinct bases and distinct apices
        obtain ⟨t1, ht1P, t2, ht2P, hbase_ne, hapex_ne⟩ := htwo
        obtain ⟨hb1, v1, hv1Q, ht1eq⟩ := hpage_struct t1 ht1P
        obtain ⟨hb2, v2, hv2Q, ht2eq⟩ := hpage_struct t2 ht2P
        have hv12 : v1 ≠ v2 := fun h => by
          apply hapex_ne
          have h1 : t1 \ Q = {v1} := by
            ext z; rw [ht1eq]; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | ⟨_, hzQ⟩, hznQ⟩
              · rfl
              · exact (hznQ hzQ).elim
            · rintro rfl; exact ⟨Or.inl rfl, hv1Q⟩
          have h2 : t2 \ Q = {v2} := by
            ext z; rw [ht2eq]; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | ⟨_, hzQ⟩, hznQ⟩
              · rfl
              · exact (hznQ hzQ).elim
            · rintro rfl; exact ⟨Or.inl rfl, hv2Q⟩
          rw [h1, h2, h]
        -- t1 ∩ Q and t2 ∩ Q are two distinct 2-subsets of Q (card 3), so their intersection has card 1
        have hinter_bases : ((t1 ∩ Q) ∩ (t2 ∩ Q)).card = 1 := by
          have hun : ((t1 ∩ Q) ∪ (t2 ∩ Q)).card ≤ 3 :=
            (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans hQ3.le
          have hcard := Finset.card_union_add_card_inter (t1 ∩ Q) (t2 ∩ Q)
          have hlt2 : ((t1 ∩ Q) ∩ (t2 ∩ Q)).card < 2 := by
            by_contra hge
            have h2 : 2 ≤ ((t1 ∩ Q) ∩ (t2 ∩ Q)).card := by omega
            have h1 : (t1 ∩ Q) ∩ (t2 ∩ Q) = t1 ∩ Q :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have h2' : (t1 ∩ Q) ∩ (t2 ∩ Q) = t2 ∩ Q :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact hbase_ne (h1.symm.trans h2')
          omega
        obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hinter_bases
        have hu_mem : u ∈ (t1 ∩ Q) ∩ (t2 ∩ Q) := huEq ▸ Finset.mem_singleton_self u
        have hu1 : u ∈ t1 ∩ Q := (Finset.mem_inter.mp hu_mem).1
        have hu2 : u ∈ t2 ∩ Q := (Finset.mem_inter.mp hu_mem).2
        have huQ : u ∈ Q := (Finset.mem_inter.mp hu1).2
        obtain ⟨w1, hw1Eq⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_erase_of_mem hu1, hb1] : ((t1 ∩ Q).erase u).card = 1)
        obtain ⟨w2, hw2Eq⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_erase_of_mem hu2, hb2] : ((t2 ∩ Q).erase u).card = 1)
        have hw1_mem : w1 ∈ (t1 ∩ Q).erase u := hw1Eq ▸ Finset.mem_singleton_self w1
        have hw2_mem : w2 ∈ (t2 ∩ Q).erase u := hw2Eq ▸ Finset.mem_singleton_self w2
        have hw1u : w1 ≠ u := (Finset.mem_erase.mp hw1_mem).1
        have hw2u : w2 ≠ u := (Finset.mem_erase.mp hw2_mem).1
        have hw1Q : w1 ∈ Q := (Finset.mem_inter.mp (Finset.mem_erase.mp hw1_mem).2).2
        have hw2Q : w2 ∈ Q := (Finset.mem_inter.mp (Finset.mem_erase.mp hw2_mem).2).2
        have hb1_eq : t1 ∩ Q = {u, w1} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            by_cases hzu : z = u
            · exact Or.inl hzu
            · right
              have : z ∈ (t1 ∩ Q).erase u := Finset.mem_erase.mpr ⟨hzu, hz⟩
              rwa [hw1Eq, Finset.mem_singleton] at this
          · rintro (rfl | rfl)
            · exact hu1
            · exact (Finset.mem_erase.mp hw1_mem).2
        have hb2_eq : t2 ∩ Q = {u, w2} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            by_cases hzu : z = u
            · exact Or.inl hzu
            · right
              have : z ∈ (t2 ∩ Q).erase u := Finset.mem_erase.mpr ⟨hzu, hz⟩
              rwa [hw2Eq, Finset.mem_singleton] at this
          · rintro (rfl | rfl)
            · exact hu2
            · exact (Finset.mem_erase.mp hw2_mem).2
        have hw12 : w1 ≠ w2 := fun h => hbase_ne (by rw [hb1_eq, hb2_eq, h])
        have hv1u : v1 ≠ u := fun h => hv1Q (h ▸ huQ)
        have hv1w1 : v1 ≠ w1 := fun h => hv1Q (h ▸ hw1Q)
        have hv2u : v2 ≠ u := fun h => hv2Q (h ▸ huQ)
        have hv2w2 : v2 ≠ w2 := fun h => hv2Q (h ▸ hw2Q)
        have ht1_eq3 : t1 = {v1, u, w1} := by rw [ht1eq, hb1_eq]
        have ht2_eq3 : t2 = {v2, u, w2} := by rw [ht2eq, hb2_eq]
        have ht12_inter : (t1 ∩ t2).card ≤ 1 := by
          have hsub : t1 ∩ t2 ⊆ {u} := by
            intro z hz
            have hz1 := (Finset.mem_inter.mp hz).1
            have hz2 := (Finset.mem_inter.mp hz).2
            rw [ht1_eq3] at hz1; rw [ht2_eq3] at hz2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2 ⊢
            rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
            · exact (hv12 h).elim
            · exact (hv1u h).elim
            · exact (hv1Q (h ▸ hw2Q)).elim
            · exact (hv2u h.symm).elim
            · exact rfl
            · exact (hw2u h.symm).elim
            · exact (hv2Q (h.symm ▸ hw1Q)).elim
            · exact (hw1u h).elim
            · exact (hw12 h).elim
          exact (Finset.card_le_card hsub).trans (by simp)
        have ht12_ne : t1 ≠ t2 := fun h => by
          have h1 : t1.card = 3 :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht1P).2).1).1).2
          rw [h, Finset.inter_self] at ht12_inter
          rw [← h] at ht12_inter; omega
        let S : Finset (Finset V) := {{v1, u}, {v1, w1}, {v2, u}, {v2, w2}}
        have hS_star : ∀ W ∈ L, ∃ v a1 a2 : V, ∀ e ∈ S, e ⊆ W → e.card = 2 ∧ v ∈ e ∧ e ⊆ {v, a1, a2} := by
          intro W hWL
          have hWQ1 := hW_inter_Q W hWL
          have hno_pair : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → x ∈ W → y ∉ W := fun x hx y hy hne hxW hyW => by
            have hsub : ({x, y} : Finset V) ⊆ W ∩ Q := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at h2
            omega
          by_cases huW : u ∈ W
          · have hw1nW : w1 ∉ W := hno_pair u huQ w1 hw1Q hw1u.symm huW
            have hw2nW : w2 ∉ W := hno_pair u huQ w2 hw2Q hw2u.symm huW
            refine ⟨u, v1, v2, fun e heS heW => ?_⟩
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS
            rcases heS with rfl | rfl | rfl | rfl
            · exact ⟨by rw [Finset.card_insert_of_notMem (by simp [hv1u]), Finset.card_singleton],
                by simp, fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                  rcases hz with rfl | rfl <;> simp⟩
            · exact (hw1nW (heW (by simp))).elim
            · exact ⟨by rw [Finset.card_insert_of_notMem (by simp [hv2u]), Finset.card_singleton],
                by simp, fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                  rcases hz with rfl | rfl <;> simp⟩
            · exact (hw2nW (heW (by simp))).elim
          · by_cases hw1W : w1 ∈ W
            · have hw2nW : w2 ∉ W := hno_pair w1 hw1Q w2 hw2Q hw12 hw1W
              refine ⟨w1, v1, v1, fun e heS heW => ?_⟩
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS
              rcases heS with rfl | rfl | rfl | rfl
              · exact (huW (heW (by simp))).elim
              · exact ⟨by rw [Finset.card_insert_of_notMem (by simp [hv1w1]), Finset.card_singleton],
                  by simp, fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                  rcases hz with rfl | rfl <;> simp⟩
              · exact (huW (heW (by simp))).elim
              · exact (hw2nW (heW (by simp))).elim
            · by_cases hw2W : w2 ∈ W
              · refine ⟨w2, v2, v2, fun e heS heW => ?_⟩
                simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS
                rcases heS with rfl | rfl | rfl | rfl
                · exact (huW (heW (by simp))).elim
                · exact (hw1W (heW (by simp))).elim
                · exact (huW (heW (by simp))).elim
                · exact ⟨by rw [Finset.card_insert_of_notMem (by simp [hv2w2]), Finset.card_singleton],
                    by simp, fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                  rcases hz with rfl | rfl <;> simp⟩
              · refine ⟨u, u, u, fun e heS heW => ?_⟩
                simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS
                rcases heS with rfl | rfl | rfl | rfl
                · exact (huW (heW (by simp))).elim
                · exact (hw1W (heW (by simp))).elim
                · exact (huW (heW (by simp))).elim
                · exact (hw2W (heW (by simp))).elim
        obtain ⟨P_Y, hPY_sub, hPY_card, hPY_disj, hPY_avoid⟩ :=
          TuzaBlockTripleLiftAux.blocks_exists_pack_avoid hL1 hL2 S hS_star
        obtain ⟨B_Y, hBY_sub, hBY_card, hBY_cov, _⟩ :=
          TuzaBlockTripleLiftAux.blocks_exists_cover hL1 hL2 hL3 ∅ ∅
            (Or.inr fun h0 => by have := (hL1 ∅ h0).1; simp at this)
        have hPY_disj_t1 : ∀ t ∈ P_Y, (t ∩ t1).card ≤ 1 := by
          intro t ht
          by_contra h
          have h2 : 2 ≤ (t ∩ t1).card := by omega
          obtain ⟨e, hesub, he2⟩ := Finset.exists_subset_card_eq h2
          have het : e ⊆ t := hesub.trans Finset.inter_subset_left
          have het1 : e ⊆ t1 := hesub.trans Finset.inter_subset_right
          by_cases hv1e : v1 ∈ e
          · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv1e, he2]; omega : 0 < (e.erase v1).card)
            have hzv1 : z ≠ v1 := (Finset.mem_erase.mp hz).1
            have hze : z ∈ e := (Finset.mem_erase.mp hz).2
            have heEq : e = {v1, z} :=
              (Finset.eq_of_subset_of_card_le (by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
                (by rw [Finset.card_insert_of_notMem (by simp [hzv1.symm]), Finset.card_singleton, he2])).symm
            have hzt1 : z ∈ t1 := het1 hze
            rw [ht1_eq3] at hzt1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzt1
            rcases hzt1 with h | h | h
            · exact hzv1 h
            · rw [h] at heEq; exact hPY_avoid t ht {v1, u} (by simp [S]) (heEq ▸ het)
            · rw [h] at heEq; exact hPY_avoid t ht {v1, w1} (by simp [S]) (heEq ▸ het)
          · have heQ : e ⊆ Q := by
              intro z hz
              have hzt1 : z ∈ t1 := het1 hz
              rw [ht1_eq3] at hzt1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzt1
              rcases hzt1 with rfl | rfl | rfl
              · exact (hv1e hz).elim
              · exact huQ
              · exact hw1Q
            have hle := htriY_inter_Q t (hPY_sub ht)
            have h2' := Finset.card_le_card (Finset.subset_inter het heQ)
            omega
        have hPY_disj_t2 : ∀ t ∈ P_Y, (t ∩ t2).card ≤ 1 := by
          intro t ht
          by_contra h
          have h2 : 2 ≤ (t ∩ t2).card := by omega
          obtain ⟨e, hesub, he2⟩ := Finset.exists_subset_card_eq h2
          have het : e ⊆ t := hesub.trans Finset.inter_subset_left
          have het2 : e ⊆ t2 := hesub.trans Finset.inter_subset_right
          by_cases hv2e : v2 ∈ e
          · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv2e, he2]; omega : 0 < (e.erase v2).card)
            have hzv2 : z ≠ v2 := (Finset.mem_erase.mp hz).1
            have hze : z ∈ e := (Finset.mem_erase.mp hz).2
            have heEq : e = {v2, z} :=
              (Finset.eq_of_subset_of_card_le (by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
                (by rw [Finset.card_insert_of_notMem (by simp [hzv2.symm]), Finset.card_singleton, he2])).symm
            have hzt2 : z ∈ t2 := het2 hze
            rw [ht2_eq3] at hzt2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzt2
            rcases hzt2 with h | h | h
            · exact hzv2 h
            · rw [h] at heEq; exact hPY_avoid t ht {v2, u} (by simp [S]) (heEq ▸ het)
            · rw [h] at heEq; exact hPY_avoid t ht {v2, w2} (by simp [S]) (heEq ▸ het)
          · have heQ : e ⊆ Q := by
              intro z hz
              have hzt2 : z ∈ t2 := het2 hz
              rw [ht2_eq3] at hzt2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzt2
              rcases hzt2 with rfl | rfl | rfl
              · exact (hv2e hz).elim
              · exact huQ
              · exact hw2Q
            have hle := htriY_inter_Q t (hPY_sub ht)
            have h2' := Finset.card_le_card (Finset.subset_inter het heQ)
            omega
        have ht1X : t1 ∈ tri X := (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht1P).2).1
        have ht2X : t2 ∈ tri X := (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht2P).2).1
        have ht1notPY : t1 ∉ P_Y := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht1P).2).2 (hPY_sub h)
        have ht2notPY : t2 ∉ P_Y := fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht2P).2).2 (hPY_sub h)
        have hdisj_BQ : Disjoint B_Y (Q.powersetCard 2) :=
          Finset.disjoint_left.mpr fun e heB heQ => (Finset.mem_sdiff.mp (hBY_sub heB)).2 heQ
        refine ⟨insert t1 (insert t2 P_Y), B_Y ∪ Q.powersetCard 2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
        · exact Finset.insert_subset ht1X (Finset.insert_subset ht2X (hPY_sub.trans htriYX))
        · intro t ht u hu htu
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact (htu rfl).elim
            · rcases Finset.mem_insert.mp hu' with rfl | huY
              · exact ht12_inter
              · rw [Finset.inter_comm]; exact hPY_disj_t1 u huY
          · rcases Finset.mem_insert.mp ht' with rfl | htY
            · rcases Finset.mem_insert.mp hu with rfl | hu'
              · rw [Finset.inter_comm]; exact ht12_inter
              · rcases Finset.mem_insert.mp hu' with rfl | huY
                · exact (htu rfl).elim
                · rw [Finset.inter_comm]; exact hPY_disj_t2 u huY
            · rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact hPY_disj_t1 t htY
              · rcases Finset.mem_insert.mp hu' with rfl | huY
                · exact hPY_disj_t2 t htY
                · exact hPY_disj t htY u huY htu
        · exact Finset.union_subset (hBY_sub.trans hYX) hQX
        · intro t ht
          by_cases htY : t ∈ tri Y
          · obtain ⟨e, heB, het⟩ := hBY_cov t htY
            exact ⟨e, Finset.mem_union_left _ heB, het⟩
          · have hnotY : ¬ t.powersetCard 2 ⊆ Y := fun h =>
              htY (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, h⟩)
            rw [Finset.not_subset] at hnotY
            obtain ⟨e, het, henotY⟩ := hnotY
            have heX : e ∈ X := (Finset.mem_filter.mp ht).2 het
            have heQ : e ∈ Q.powersetCard 2 := by
              rw [hXY_eq] at heX
              exact (Finset.mem_union.mp heX).resolve_left henotY
            exact ⟨e, Finset.mem_union_right _ heQ, (Finset.mem_powersetCard.mp het).1⟩
        · rw [Finset.card_insert_of_notMem (by simp [ht12_ne, ht1notPY]),
            Finset.card_insert_of_notMem ht2notPY,
            Finset.card_union_of_disjoint hdisj_BQ,
            Finset.card_powersetCard, hQ3, hPY_card, hBY_card]
          have hch : Nat.choose 3 2 = 3 := by decide
          omega
      · -- Case 3: UsedBases.card ≥ 2 and all pages share a common apex v
        push Not at htwo
        obtain ⟨e1, he1UB, e2, he2UB, he12⟩ := Finset.one_lt_card.mp (by omega : 1 < UsedBases.card)
        obtain ⟨t1, ht1P, he1t1⟩ := (Finset.mem_filter.mp he1UB).2
        obtain ⟨t2, ht2P, he2t2⟩ := (Finset.mem_filter.mp he2UB).2
        have he1Q : e1 ∈ Q.powersetCard 2 := (Finset.mem_filter.mp he1UB).1
        have he2Q : e2 ∈ Q.powersetCard 2 := (Finset.mem_filter.mp he2UB).1
        have ht1b : t1 ∩ Q = e1 :=
          (Finset.eq_of_subset_of_card_le
            (Finset.subset_inter he1t1 (Finset.mem_powersetCard.mp he1Q).1)
            (by rw [(Finset.mem_powersetCard.mp he1Q).2, (hpage_struct t1 ht1P).1])).symm
        have ht2b : t2 ∩ Q = e2 :=
          (Finset.eq_of_subset_of_card_le
            (Finset.subset_inter he2t2 (Finset.mem_powersetCard.mp he2Q).1)
            (by rw [(Finset.mem_powersetCard.mp he2Q).2, (hpage_struct t2 ht2P).1])).symm
        obtain ⟨_, v, hvQ, ht1eq⟩ := hpage_struct t1 ht1P
        have ht1diff : t1 \ Q = {v} := by
          ext z; rw [ht1eq]; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter,
            Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | ⟨_, hzQ⟩, hznQ⟩
            · rfl
            · exact (hznQ hzQ).elim
          · rintro rfl; exact ⟨Or.inl rfl, hvQ⟩
        have ht2diff : t2 \ Q = {v} := (htwo t1 ht1P t2 ht2P (by rw [ht1b, ht2b]; exact he12)).symm.trans ht1diff
        have hall_apex : ∀ t ∈ Pages, t \ Q = {v} := by
          intro t ht
          by_cases hbase : t ∩ Q = e1
          · exact (htwo t ht t2 ht2P (by rw [hbase, ht2b]; exact he12)).trans ht2diff
          · exact (htwo t ht t1 ht1P (by rw [ht1b]; exact hbase)).trans ht1diff
        have hall_v_in : ∀ t ∈ Pages, v ∈ t := fun t ht =>
          (Finset.mem_sdiff.mp (hall_apex t ht ▸ Finset.mem_singleton_self v)).1
        -- K = insert v Q is a K_4 in X
        let K : Finset V := insert v Q
        have hK4 : K.card = 4 := by rw [Finset.card_insert_of_notMem hvQ, hQ3]
        have hQK : Q ⊆ K := Finset.subset_insert v Q
        have he12_union : e1 ∪ e2 = Q := by
          have hsub : e1 ∪ e2 ⊆ Q :=
            Finset.union_subset (Finset.mem_powersetCard.mp he1Q).1 (Finset.mem_powersetCard.mp he2Q).1
          have hcard : 3 ≤ (e1 ∪ e2).card := by
            by_contra hlt
            have hle2 : (e1 ∪ e2).card ≤ 2 := by omega
            have h1 := Finset.eq_of_subset_of_card_le Finset.subset_union_left
              (by rw [(Finset.mem_powersetCard.mp he1Q).2]; omega)
            have h2 := Finset.eq_of_subset_of_card_le Finset.subset_union_right
              (by rw [(Finset.mem_powersetCard.mp he2Q).2]; omega)
            exact he12 (h1.trans h2.symm)
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        have hKsub : K.powersetCard 2 ⊆ X := by
          intro e he
          have heK := Finset.mem_powersetCard.mp he
          by_cases hve : v ∈ e
          · obtain ⟨x, hx⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hve, heK.2]; omega : 0 < (e.erase v).card)
            have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
            have hxe : x ∈ e := (Finset.mem_erase.mp hx).2
            have hxQ : x ∈ Q := (Finset.mem_insert.mp (heK.1 hxe)).resolve_left hxv
            have heEq : e = {v, x} :=
              (Finset.eq_of_subset_of_card_le (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption)
                (by rw [Finset.card_insert_of_notMem (by simp [hxv.symm]), Finset.card_singleton, heK.2])).symm
            have hx12 : x ∈ e1 ∪ e2 := he12_union.symm ▸ hxQ
            rcases Finset.mem_union.mp hx12 with hx1 | hx2
            · have het1 : e ∈ t1.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨by
                rw [heEq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hall_v_in t1 ht1P
                · exact he1t1 hx1, heK.2⟩
              exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht1P).2).1).2 het1
            · have het2 : e ∈ t2.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨by
                rw [heEq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hall_v_in t2 ht2P
                · exact he2t2 hx2, heK.2⟩
              exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp ht2P).2).1).2 het2
          · have heQ : e ⊆ Q := fun z hz =>
              (Finset.mem_insert.mp (heK.1 hz)).resolve_left (fun h => hve (h ▸ hz))
            exact hQX (Finset.mem_powersetCard.mpr ⟨heQ, heK.2⟩)
        -- Since K is not detached, there is an outside triangle t0 ∈ tri X sharing an edge with K
        have hnotdetK : ¬ detached X K := fun h => hnodet ⟨K, hK4, hQK, h⟩
        have hex_out : ∃ t0 ∈ tri X, 2 ≤ (t0 ∩ K).card ∧ ¬ t0 ⊆ K := by
          by_contra hall
          push Not at hall
          exact hnotdetK ⟨hKsub, hall⟩
        obtain ⟨t0, ht0X, ht0K2, ht0nsubK⟩ := hex_out
        -- t0 cannot be in Pages or equal to Q, so t0 ∈ tri Y
        have ht0Y : t0 ∈ tri Y := by
          by_contra ht0notY
          by_cases ht0Q : t0 = Q
          · exact ht0nsubK (ht0Q ▸ hQK)
          · have ht0P : t0 ∈ Pages := Finset.mem_erase.mpr ⟨ht0Q, Finset.mem_sdiff.mpr ⟨ht0X, ht0notY⟩⟩
            have hsubK : t0 ⊆ K := by
              intro z hz
              by_cases hzQ : z ∈ Q
              · exact Finset.mem_insert_of_mem hzQ
              · have hzdiff : z ∈ t0 \ Q := Finset.mem_sdiff.mpr ⟨hz, hzQ⟩
                rw [hall_apex t0 ht0P, Finset.mem_singleton] at hzdiff
                exact hzdiff ▸ Finset.mem_insert_self v Q
            exact ht0nsubK hsubK
        -- Since t0 ∈ tri Y, (t0 ∩ Q).card ≤ 1, while (t0 ∩ K).card ≥ 2, so v ∈ t0 and ∃ x ∈ t0 ∩ Q
        have hvt0 : v ∈ t0 := by
          by_contra hvn
          have hsub : t0 ∩ K ⊆ t0 ∩ Q := fun z hz => by
            have hzt := (Finset.mem_inter.mp hz).1
            have hzK := (Finset.mem_inter.mp hz).2
            exact Finset.mem_inter.mpr ⟨hzt, (Finset.mem_insert.mp hzK).resolve_left (fun h => hvn (h ▸ hzt))⟩
          have hle := (Finset.card_le_card hsub).trans (htriY_inter_Q t0 ht0Y)
          omega
        have hex_x : ∃ x ∈ t0 ∩ Q, True := by
          have hpos : 0 < ((t0 ∩ K).erase v).card := by
            have h1 := Finset.card_erase_of_mem (s := t0 ∩ K) (a := v)
              (Finset.mem_inter.mpr ⟨hvt0, Finset.mem_insert_self v Q⟩)
            omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          have hxK := Finset.mem_inter.mp (Finset.mem_erase.mp hx).2
          exact ⟨x, Finset.mem_inter.mpr ⟨hxK.1, (Finset.mem_insert.mp hxK.2).resolve_left hxv⟩, trivial⟩
        obtain ⟨x, hx, _⟩ := hex_x
        have hxt0 : x ∈ t0 := (Finset.mem_inter.mp hx).1
        have hxQ : x ∈ Q := (Finset.mem_inter.mp hx).2
        have hxv : x ≠ v := fun h => hvQ (h ▸ hxQ)
        obtain ⟨W0, hW0L, ht0W0⟩ := hL3 t0 ht0Y
        let e_spoke : Finset V := {v, x}
        have he_spoke_W0 : e_spoke ∈ W0.powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨by
            intro z hz; simp only [e_spoke, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact ht0W0 hvt0
            · exact ht0W0 hxt0,
            by rw [Finset.card_insert_of_notMem (by simp [hxv.symm]), Finset.card_singleton]⟩
        obtain ⟨B_Y, hBY_sub, hBY_card, hBY_cov, hspoke_in_BY⟩ :=
          TuzaBlockTripleLiftAux.blocks_exists_cover hL1 hL2 hL3 e_spoke W0
            (Or.inl ⟨hW0L, he_spoke_W0⟩)
        obtain ⟨P_Y, hPY_sub, hPY_card, hPY_disj, _⟩ :=
          TuzaBlockTripleLiftAux.blocks_exists_pack_avoid hL1 hL2 ∅ (fun _ _ =>
            ⟨v, v, v, fun e he => (Finset.notMem_empty e he).elim⟩)
        let e_opp : Finset V := Q.erase x
        have he_opp_Q : e_opp ∈ Q.powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨Finset.erase_subset x Q, by rw [Finset.card_erase_of_mem hxQ, hQ3]⟩
        have hQnotPY : Q ∉ P_Y := fun h => by
          have hle := htriY_inter_Q Q (hPY_sub h)
          rw [Finset.inter_self, hQ3] at hle; omega
        have he_opp_not_BY : e_opp ∉ B_Y := fun h => (Finset.mem_sdiff.mp (hBY_sub h)).2 he_opp_Q
        refine ⟨insert Q P_Y, insert e_opp B_Y, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
        · exact Finset.insert_subset hQtri (hPY_sub.trans htriYX)
        · intro t ht u hu htu
          rcases Finset.mem_insert.mp ht with rfl | htY <;>
            rcases Finset.mem_insert.mp hu with rfl | huY
          · exact (htu rfl).elim
          · rw [Finset.inter_comm]; exact htriY_inter_Q u (hPY_sub huY)
          · exact htriY_inter_Q t (hPY_sub htY)
          · exact hPY_disj t htY u huY htu
        · exact Finset.insert_subset (hQX he_opp_Q) (hBY_sub.trans hYX)
        · intro t ht
          by_cases htY : t ∈ tri Y
          · obtain ⟨e, heB, het⟩ := hBY_cov t htY
            exact ⟨e, Finset.mem_insert_of_mem heB, het⟩
          · by_cases htQ : t = Q
            · subst htQ
              exact ⟨e_opp, Finset.mem_insert_self _ _, Finset.erase_subset x _⟩
            · have htP : t ∈ Pages := Finset.mem_erase.mpr ⟨htQ, Finset.mem_sdiff.mpr ⟨ht, htY⟩⟩
              by_cases hxt : x ∈ t
              · refine ⟨e_spoke, Finset.mem_insert_of_mem (hspoke_in_BY hW0L), ?_⟩
                intro z hz; simp only [e_spoke, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hall_v_in t htP
                · exact hxt
              · refine ⟨e_opp, Finset.mem_insert_self _ _, ?_⟩
                have hsub : t ∩ Q ⊆ e_opp := fun z hz =>
                  Finset.mem_erase.mpr ⟨fun h => hxt (h ▸ (Finset.mem_inter.mp hz).1),
                    (Finset.mem_inter.mp hz).2⟩
                have hEq : t ∩ Q = e_opp := Finset.eq_of_subset_of_card_le hsub
                  (by rw [(hpage_struct t htP).1, Finset.card_erase_of_mem hxQ, hQ3])
                exact hEq ▸ Finset.inter_subset_left
        · rw [Finset.card_insert_of_notMem hQnotPY, Finset.card_insert_of_notMem he_opp_not_BY,
            hPY_card, hBY_card]
          omega
  -- Combine Steps A, B, C
  by_cases hdet : ∃ K : Finset V, K.card = 4 ∧ Q ⊆ K ∧ detached X K
  · have hbpX : bp X := hdet_imp_bp hdet
    have hns : ¬ slack X := hbp_no_slack hbpX
    exact ⟨Or.inr hbpX, ⟨fun _ => hdet, fun _ => hns⟩⟩
  · have hs : slack X := hno_det_imp_slack hdet
    exact ⟨Or.inl hs, ⟨fun hns => (hns hs).elim, fun h => (hdet h).elim⟩⟩
