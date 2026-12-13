import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace EightRowsStaticAux

private lemma ten_bool_ge_five (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Bool) :
    5 ≤ (if p0 then 1 else 0) +
        (if p4 || p7 || (!p0 && !p3) then 1 else 0) +
        (if p3 || p9 || (!p0 && !p1 && !p2) then 1 else 0) +
        (if p8 || p6 || (!p0 && !p1 && !p5) then 1 else 0) +
        (if p1 || p2 || p8 || !p4 then 1 else 0) +
        (if p1 || p3 || p5 || !p9 then 1 else 0) +
        (if p1 || p9 || p5 || !p6 then 1 else 0) +
        (if p1 || p4 || p6 || !p8 then 1 else 0) := by
  revert p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  decide

private lemma card_take {V : Type} [DecidableEq V] {r : ℕ}
    (block : Fin r → Finset V)
    (hdisj : ∀ j k : Fin r, j ≠ k → Disjoint (block j) (block k))
    (x y : Fin r → V)
    (hx : ∀ j, x j ∈ block j) (hy : ∀ j, y j ∈ block j)
    (hxy : ∀ j, x j ≠ y j) :
    (Finset.univ.biUnion fun j : Fin r => ({x j, y j} : Finset V)).card = 2 * r := by
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin r)) : Set (Fin r))
      (fun j => ({x j, y j} : Finset V)) := by
    intro j _ k _ hjk
    show Disjoint ({x j, y j} : Finset V) ({x k, y k} : Finset V)
    rw [Finset.disjoint_left]
    intro z hzj hzk
    have h1 : z ∈ block j := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzj
      rcases hzj with rfl | rfl
      · exact hx j
      · exact hy j
    have h2 : z ∈ block k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzk
      rcases hzk with rfl | rfl
      · exact hx k
      · exact hy k
    exact Finset.disjoint_left.mp (hdisj j k hjk) h1 h2
  rw [Finset.card_biUnion hpw]
  have h2 : ∀ j : Fin r, ({x j, y j} : Finset V).card = 2 := fun j => by
    rw [Finset.card_insert_of_notMem (by simp [hxy j]), Finset.card_singleton]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

end EightRowsStaticAux

theorem Conjectures.Vizing.EightRowsForSharedEdgeStaticBounds : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∀ (r : ℕ), 0 < r →
    ∀ (p q : V) (A B T : Fin r → Finset V) (c d : Fin r → V)
        (e : Fin r → V → Finset V),
    let block (j : Fin r) := A j ∪ {c j,d j} ∪ B j
    let free (x y : V) :=
      ∃ j k, j ≠ k ∧ x ∈ B j \ T j ∧ y ∈ B k \ T k
    let arc (x y : V) := (x = p ∧ y = q) ∨ ∃ j : Fin r,
      (x = q ∧ y ∈ B j \ T j) ∨ (x ∈ A j ∧ (y = c j ∨ y = d j)) ∨
      (x ∈ A j ∧ y ∈ B j ∧ x ∉ e j y) ∨ (x ∈ B j ∧ y ∈ B j ∧ x ≠ y)
    let meets (j : Fin r) (F : Finset V) := ∀ i ∈ A j, ∃ b ∈ F, i ∈ e j b
    p ≠ q → (∀ x, x = p ∨ x = q ∨ ∃ j, x ∈ block j) →
    (∀ j, 3 ≤ (A j).card ∧ Disjoint (A j) (B j) ∧ T j ⊆ B j ∧
      c j ≠ d j ∧ c j ∉ A j ∪ B j ∧ d j ∉ A j ∪ B j ∧
      p ∉ block j ∧ q ∉ block j ∧ (∀ k, j ≠ k → Disjoint (block j) (block k)) ∧
      (∀ b ∈ B j, e j b ⊆ A j ∧ (e j b).card = 2) ∧
      (∀ Z : Finset V, Z ⊆ A j → Z.card = 2 → ∃! b, b ∈ B j ∧ e j b = Z) ∧
      meets j (T j) ∧ (∀ b ∈ T j, ¬ meets j ((T j).erase b))) →
    (∀ x y, ¬ free x y → (G.Adj x y ↔ arc x y ∨ arc y x)) →
    ∀ (u v w a b h : Fin r → V),
    (∀ j, u j ∈ A j ∧ v j ∈ A j ∧ w j ∈ A j ∧
      u j ≠ v j ∧ v j ≠ w j ∧ u j ≠ w j ∧
      a j ∈ B j ∧ e j (a j) = {v j,w j} ∧
      b j ∈ T j ∧ e j (b j) = {u j,w j} ∧
      h j ∈ T j ∧ e j (h j) = {u j,v j} ∧
      (∀ z ∈ T j, v j ∈ e j z → z = h j) ∧
      (∀ z ∈ T j, w j ∈ e j z → z = b j)) →
    let take (x y : Fin r → V) := Finset.univ.biUnion fun j => ({x j,y j} : Finset V)
    let rows : Fin 8 → Finset V :=
      ![{p},take w a,take v h,take b d,insert q (take u b),insert q (take v c),
        insert q (take h c),insert q (take w d)]
    let covered (X : Finset V) (v : V) := ∃ u ∈ X, u = v ∨ G.Adj u v
    let covers (X T : Finset V) := ∀ v ∈ T, covered X v
    let hit (X T : Finset V) := ∃ v ∈ T, v ∈ X
    let recv (X T : Finset V) := hit X T ∨ covers X T
    let tests := (Finset.univ : Finset (Finset V)).filter fun T => T.Nonempty
    let feasible (w : Finset V → ℝ) :=
      (∀ T ∈ tests, 0 ≤ w T) ∧ ∀ X : Finset V,
        (∑ T ∈ tests, if recv X T then w T else 0) ≤ (X.card : ℝ)
    (∑ i, (rows i).card) = 5 + 14*r ∧
    (∀ Z ∈ tests, 5 ≤ (Finset.univ.filter fun i => recv (rows i) Z).card) ∧
    ∀ f, feasible f → 5 * (∑ Z ∈ tests, f Z) ≤ (5 : ℝ) + 14*r) := by
  classical
  intro V _ G r hr p q A B T c d e block free arc meets hpq hpart hblk hadj
    u v w a b h hsel take rows covered covers hit recv tests feasible
  -- Extract block properties cleanly
  have hdisjAB : ∀ j, Disjoint (A j) (B j) := fun j => (hblk j).2.1
  have hTB : ∀ j, T j ⊆ B j := fun j => (hblk j).2.2.1
  have hcnotAB : ∀ j, c j ∉ A j ∪ B j := fun j => (hblk j).2.2.2.2.1
  have hdnotAB : ∀ j, d j ∉ A j ∪ B j := fun j => (hblk j).2.2.2.2.2.1
  have hqnotblk : ∀ j, q ∉ block j := fun j => (hblk j).2.2.2.2.2.2.2.1
  have hblk_disj : ∀ j k, j ≠ k → Disjoint (block j) (block k) :=
    fun j k hjk => (hblk j).2.2.2.2.2.2.2.2.1 k hjk
  have hmemA_blk : ∀ j x, x ∈ A j → x ∈ block j := fun j x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hmemB_blk : ∀ j x, x ∈ B j → x ∈ block j := fun j x hx =>
    Finset.mem_union_right _ hx
  have hmemc_blk : ∀ j, c j ∈ block j := fun j =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
  have hmemd_blk : ∀ j, d j ∈ block j := fun j =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
  -- Core vertex memberships
  have huA : ∀ j, u j ∈ A j := fun j => (hsel j).1
  have hvA : ∀ j, v j ∈ A j := fun j => (hsel j).2.1
  have hwA : ∀ j, w j ∈ A j := fun j => (hsel j).2.2.1
  have huv : ∀ j, u j ≠ v j := fun j => (hsel j).2.2.2.1
  have hvw : ∀ j, v j ≠ w j := fun j => (hsel j).2.2.2.2.1
  have huw : ∀ j, u j ≠ w j := fun j => (hsel j).2.2.2.2.2.1
  have haB : ∀ j, a j ∈ B j := fun j => (hsel j).2.2.2.2.2.2.1
  have hea : ∀ j, e j (a j) = {v j, w j} := fun j => (hsel j).2.2.2.2.2.2.2.1
  have hbT : ∀ j, b j ∈ T j := fun j => (hsel j).2.2.2.2.2.2.2.2.1
  have heb : ∀ j, e j (b j) = {u j, w j} := fun j => (hsel j).2.2.2.2.2.2.2.2.2.1
  have hhT : ∀ j, h j ∈ T j := fun j => (hsel j).2.2.2.2.2.2.2.2.2.2.1
  have heh : ∀ j, e j (h j) = {u j, v j} := fun j => (hsel j).2.2.2.2.2.2.2.2.2.2.2.1
  have hv_uniq : ∀ j z, z ∈ T j → v j ∈ e j z → z = h j :=
    fun j z hz hvz => (hsel j).2.2.2.2.2.2.2.2.2.2.2.2.1 z hz hvz
  have hw_uniq : ∀ j z, z ∈ T j → w j ∈ e j z → z = b j :=
    fun j z hz hwz => (hsel j).2.2.2.2.2.2.2.2.2.2.2.2.2 z hz hwz
  have hbB : ∀ j, b j ∈ B j := fun j => hTB j (hbT j)
  have hhB : ∀ j, h j ∈ B j := fun j => hTB j (hhT j)
  have haNotT : ∀ j, a j ∉ T j := fun j haT => by
    have hEq : a j = h j := hv_uniq j (a j) haT (by rw [hea j]; simp)
    have heEq : ({v j, w j} : Finset V) = {u j, v j} := by rw [← hea j, hEq, heh j]
    have hw_in : w j ∈ ({u j, v j} : Finset V) := heEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with h1 | h1
    · exact huw j h1.symm
    · exact hvw j h1.symm
  -- Adjacency helper: if ¬ free x y and arc x y, then G.Adj x y (and G.Adj y x)
  have hnotfree_of_notB : ∀ x y, (∀ j, x ∉ B j) → ¬ free x y := fun x y hx ⟨j, _, _, hxj, _⟩ =>
    hx j (Finset.mem_sdiff.mp hxj).1
  have hnotfree_same_blk : ∀ j x y, x ∈ block j → y ∈ block j → ¬ free x y :=
    fun j x y hx hy ⟨j1, j2, hne, hx1, hy2⟩ => by
      have h1 : j = j1 := by
        by_contra h
        exact Finset.disjoint_left.mp (hblk_disj j j1 h) hx (hmemB_blk j1 x (Finset.mem_sdiff.mp hx1).1)
      have h2 : j = j2 := by
        by_contra h
        exact Finset.disjoint_left.mp (hblk_disj j j2 h) hy (hmemB_blk j2 y (Finset.mem_sdiff.mp hy2).1)
      exact hne (h1.symm.trans h2)
  have hqnotB : ∀ j, q ∉ B j := fun j hq => hqnotblk j (hmemB_blk j q hq)
  have hAnotB : ∀ j x, x ∈ A j → ∀ k, x ∉ B k := fun j x hx k hxk => by
    by_cases hjk : j = k
    · subst hjk; exact Finset.disjoint_left.mp (hdisjAB j) hx hxk
    · exact Finset.disjoint_left.mp (hblk_disj j k hjk) (hmemA_blk j x hx) (hmemB_blk k x hxk)
  have hadj_qp : G.Adj q p := by
    have hnf : ¬ free p q := fun ⟨j, _, _, hp1, _⟩ =>
      (hblk j).2.2.2.2.2.2.1 (hmemB_blk j p (Finset.mem_sdiff.mp hp1).1)
    exact ((hadj p q hnf).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))).symm
  have hadj_q_BT : ∀ j x, x ∈ B j \ T j → G.Adj q x := fun j x hx =>
    (hadj q x (hnotfree_of_notB q x hqnotB)).mpr (Or.inl (Or.inr ⟨j, Or.inl ⟨rfl, hx⟩⟩))
  have hadj_A_cd : ∀ j x, x ∈ A j → G.Adj x (c j) ∧ G.Adj x (d j) := fun j x hx =>
    ⟨(hadj x (c j) (hnotfree_of_notB x (c j) (hAnotB j x hx))).mpr
        (Or.inl (Or.inr ⟨j, Or.inr (Or.inl ⟨hx, Or.inl rfl⟩)⟩)),
     (hadj x (d j) (hnotfree_of_notB x (d j) (hAnotB j x hx))).mpr
        (Or.inl (Or.inr ⟨j, Or.inr (Or.inl ⟨hx, Or.inr rfl⟩)⟩))⟩
  have hadj_A_B : ∀ j x y, x ∈ A j → y ∈ B j → x ∉ e j y → G.Adj x y := fun j x y hx hy hne =>
    (hadj x y (hnotfree_of_notB x y (hAnotB j x hx))).mpr
      (Or.inl (Or.inr ⟨j, Or.inr (Or.inr (Or.inl ⟨hx, hy, hne⟩))⟩))
  have hadj_B_B : ∀ j x y, x ∈ B j → y ∈ B j → x ≠ y → G.Adj x y := fun j x y hx hy hne =>
    (hadj x y (hnotfree_same_blk j x y (hmemB_blk j x hx) (hmemB_blk j y hy))).mpr
      (Or.inl (Or.inr ⟨j, Or.inr (Or.inr (Or.inr ⟨hx, hy, hne⟩))⟩))
  -- Part 1: Sum of row sizes = 5 + 14 * r
  have htake_not_q : ∀ x y : Fin r → V, (∀ j, x j ∈ block j) → (∀ j, y j ∈ block j) →
      q ∉ take x y := fun x y hx hy hq => by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hqnotblk j (hx j)
    · exact hqnotblk j (hy j)
  have hsum_rows : (∑ i, (rows i).card) = 5 + 14 * r := by
    have h1 : (take w a).card = 2 * r :=
      EightRowsStaticAux.card_take block hblk_disj w a
        (fun j => hmemA_blk j _ (hwA j)) (fun j => hmemB_blk j _ (haB j))
        (fun j heq => Finset.disjoint_left.mp (hdisjAB j) (hwA j) (heq ▸ haB j))
    have h2 : (take v h).card = 2 * r :=
      EightRowsStaticAux.card_take block hblk_disj v h
        (fun j => hmemA_blk j _ (hvA j)) (fun j => hmemB_blk j _ (hhB j))
        (fun j heq => Finset.disjoint_left.mp (hdisjAB j) (hvA j) (heq ▸ hhB j))
    have h3 : (take b d).card = 2 * r :=
      EightRowsStaticAux.card_take block hblk_disj b d
        (fun j => hmemB_blk j _ (hbB j)) hmemd_blk
        (fun j heq => hdnotAB j (Finset.mem_union_right _ (heq ▸ hbB j)))
    have h4 : (insert q (take u b)).card = 1 + 2 * r := by
      rw [Finset.card_insert_of_notMem (htake_not_q u b
        (fun j => hmemA_blk j _ (huA j)) (fun j => hmemB_blk j _ (hbB j))),
        EightRowsStaticAux.card_take block hblk_disj u b
          (fun j => hmemA_blk j _ (huA j)) (fun j => hmemB_blk j _ (hbB j))
          (fun j heq => Finset.disjoint_left.mp (hdisjAB j) (huA j) (heq ▸ hbB j))]
      omega
    have h5 : (insert q (take v c)).card = 1 + 2 * r := by
      rw [Finset.card_insert_of_notMem (htake_not_q v c
        (fun j => hmemA_blk j _ (hvA j)) hmemc_blk),
        EightRowsStaticAux.card_take block hblk_disj v c
          (fun j => hmemA_blk j _ (hvA j)) hmemc_blk
          (fun j heq => hcnotAB j (Finset.mem_union_left _ (heq ▸ hvA j)))]
      omega
    have h6 : (insert q (take h c)).card = 1 + 2 * r := by
      rw [Finset.card_insert_of_notMem (htake_not_q h c
        (fun j => hmemB_blk j _ (hhB j)) hmemc_blk),
        EightRowsStaticAux.card_take block hblk_disj h c
          (fun j => hmemB_blk j _ (hhB j)) hmemc_blk
          (fun j heq => hcnotAB j (Finset.mem_union_right _ (heq ▸ hhB j)))]
      omega
    have h7 : (insert q (take w d)).card = 1 + 2 * r := by
      rw [Finset.card_insert_of_notMem (htake_not_q w d
        (fun j => hmemA_blk j _ (hwA j)) hmemd_blk),
        EightRowsStaticAux.card_take block hblk_disj w d
          (fun j => hmemA_blk j _ (hwA j)) hmemd_blk
          (fun j heq => hdnotAB j (Finset.mem_union_left _ (heq ▸ hwA j)))]
      omega
    rw [Fin.sum_univ_eight]
    simp only [rows, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Finset.card_singleton, h1, h2, h3, h4, h5, h6, h7]
    omega
  -- Helper: membership in `take x y`
  have hmem_take_l : ∀ (x y : Fin r → V) (j : Fin r), x j ∈ take x y := fun x y j =>
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩
  have hmem_take_r : ∀ (x y : Fin r → V) (j : Fin r), y j ∈ take x y := fun x y j =>
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩
  -- Part 2: Every nonempty Z ∈ tests is received by at least 5 of the 8 rows
  have hge5 : ∀ Z ∈ tests, 5 ≤ (Finset.univ.filter fun i => recv (rows i) Z).card := by
    intro Z _hZ
    let p0 : Bool := decide (p ∈ Z)
    let p1 : Bool := decide (q ∈ Z)
    let p2 : Bool := decide (∃ j, u j ∈ Z)
    let p3 : Bool := decide (∃ j, v j ∈ Z)
    let p4 : Bool := decide (∃ j, w j ∈ Z)
    let p5 : Bool := decide (∃ j, c j ∈ Z)
    let p6 : Bool := decide (∃ j, d j ∈ Z)
    let p7 : Bool := decide (∃ j, a j ∈ Z)
    let p8 : Bool := decide (∃ j, b j ∈ Z)
    let p9 : Bool := decide (∃ j, h j ∈ Z)
    have hr0 : p0 = true → recv (rows 0) Z := fun hp0 =>
      Or.inl ⟨p, of_decide_eq_true hp0, by simp [rows]⟩
    have hr1 : (p4 || p7 || (!p0 && !p3)) = true → recv (rows 1) Z := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        p0, p3, p4, p7, decide_eq_true_eq, decide_eq_false_iff_not]
      rintro ((⟨j, hwZ⟩ | ⟨j, haZ⟩) | ⟨hpZ, hvZ⟩)
      · exact Or.inl ⟨w j, hwZ, hmem_take_l w a j⟩
      · exact Or.inl ⟨a j, haZ, hmem_take_r w a j⟩
      · right
        intro z hz
        rcases hpart z with rfl | rfl | ⟨j, hzblk⟩
        · exact (hpZ hz).elim
        · exact ⟨a ⟨0, hr⟩, hmem_take_r w a ⟨0, hr⟩, Or.inr
            (hadj_q_BT ⟨0, hr⟩ _ (Finset.mem_sdiff.mpr ⟨haB _, haNotT _⟩)).symm⟩
        · simp only [block, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzblk
          rcases hzblk with (hzA | rfl | rfl) | hzB
          · by_cases hzw : z = w j
            · exact ⟨w j, hmem_take_l w a j, Or.inl hzw.symm⟩
            · have hzv : z ≠ v j := fun h => hvZ ⟨j, h ▸ hz⟩
              have hzne : z ∉ e j (a j) := by rw [hea j]; simp [hzv, hzw]
              exact ⟨a j, hmem_take_r w a j, Or.inr (hadj_A_B j z (a j) hzA (haB j) hzne).symm⟩
          · exact ⟨w j, hmem_take_l w a j, Or.inr (hadj_A_cd j (w j) (hwA j)).1⟩
          · exact ⟨w j, hmem_take_l w a j, Or.inr (hadj_A_cd j (w j) (hwA j)).2⟩
          · by_cases hza : z = a j
            · exact ⟨a j, hmem_take_r w a j, Or.inl hza.symm⟩
            · exact ⟨a j, hmem_take_r w a j, Or.inr (hadj_B_B j (a j) z (haB j) hzB (Ne.symm hza))⟩
    have hr2 : (p3 || p9 || (!p0 && !p1 && !p2)) = true → recv (rows 2) Z := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        p0, p1, p2, p3, p9, decide_eq_true_eq, decide_eq_false_iff_not]
      rintro ((⟨j, hvZ⟩ | ⟨j, hhZ⟩) | ⟨⟨hpZ, hqZ⟩, huZ⟩)
      · exact Or.inl ⟨v j, hvZ, hmem_take_l v h j⟩
      · exact Or.inl ⟨h j, hhZ, hmem_take_r v h j⟩
      · right
        intro z hz
        rcases hpart z with rfl | rfl | ⟨j, hzblk⟩
        · exact (hpZ hz).elim
        · exact (hqZ hz).elim
        · simp only [block, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzblk
          rcases hzblk with (hzA | rfl | rfl) | hzB
          · by_cases hzv : z = v j
            · exact ⟨v j, hmem_take_l v h j, Or.inl hzv.symm⟩
            · have hzu : z ≠ u j := fun h => huZ ⟨j, h ▸ hz⟩
              have hzne : z ∉ e j (h j) := by rw [heh j]; simp [hzu, hzv]
              exact ⟨h j, hmem_take_r v h j, Or.inr (hadj_A_B j z (h j) hzA (hhB j) hzne).symm⟩
          · exact ⟨v j, hmem_take_l v h j, Or.inr (hadj_A_cd j (v j) (hvA j)).1⟩
          · exact ⟨v j, hmem_take_l v h j, Or.inr (hadj_A_cd j (v j) (hvA j)).2⟩
          · by_cases hzh : z = h j
            · exact ⟨h j, hmem_take_r v h j, Or.inl hzh.symm⟩
            · exact ⟨h j, hmem_take_r v h j, Or.inr (hadj_B_B j (h j) z (hhB j) hzB (Ne.symm hzh))⟩
    have hr3 : (p8 || p6 || (!p0 && !p1 && !p5)) = true → recv (rows 3) Z := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        p0, p1, p5, p6, p8, decide_eq_true_eq, decide_eq_false_iff_not]
      rintro ((⟨j, hbZ⟩ | ⟨j, hdZ⟩) | ⟨⟨hpZ, hqZ⟩, hcZ⟩)
      · exact Or.inl ⟨b j, hbZ, hmem_take_l b d j⟩
      · exact Or.inl ⟨d j, hdZ, hmem_take_r b d j⟩
      · right
        intro z hz
        rcases hpart z with rfl | rfl | ⟨j, hzblk⟩
        · exact (hpZ hz).elim
        · exact (hqZ hz).elim
        · simp only [block, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzblk
          rcases hzblk with (hzA | rfl | rfl) | hzB
          · exact ⟨d j, hmem_take_r b d j, Or.inr (hadj_A_cd j z hzA).2.symm⟩
          · exact (hcZ ⟨j, hz⟩).elim
          · exact ⟨d j, hmem_take_r b d j, Or.inl rfl⟩
          · by_cases hzb : z = b j
            · exact ⟨b j, hmem_take_l b d j, Or.inl hzb.symm⟩
            · exact ⟨b j, hmem_take_l b d j, Or.inr (hadj_B_B j (b j) z (hbB j) hzB (Ne.symm hzb))⟩
    have hr4 : (p1 || p2 || p8 || !p4) = true → recv (rows 4) Z := by
      simp only [Bool.or_eq_true, Bool.not_eq_true',
        p1, p2, p4, p8, decide_eq_true_eq, decide_eq_false_iff_not]
      rintro (((hqZ | ⟨j, huZ⟩) | ⟨j, hbZ⟩) | hwZ)
      · exact Or.inl ⟨q, hqZ, Finset.mem_insert_self _ _⟩
      · exact Or.inl ⟨u j, huZ, Finset.mem_insert_of_mem (hmem_take_l u b j)⟩
      · exact Or.inl ⟨b j, hbZ, Finset.mem_insert_of_mem (hmem_take_r u b j)⟩
      · right
        intro z hz
        rcases hpart z with rfl | rfl | ⟨j, hzblk⟩
        · exact ⟨q, Finset.mem_insert_self _ _, Or.inr hadj_qp⟩
        · exact ⟨z, Finset.mem_insert_self _ _, Or.inl rfl⟩
        · simp only [block, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzblk
          rcases hzblk with (hzA | rfl | rfl) | hzB
          · by_cases hzu : z = u j
            · exact ⟨u j, Finset.mem_insert_of_mem (hmem_take_l u b j), Or.inl hzu.symm⟩
            · have hzw : z ≠ w j := fun h => hwZ ⟨j, h ▸ hz⟩
              have hzne : z ∉ e j (b j) := by rw [heb j]; simp [hzu, hzw]
              exact ⟨b j, Finset.mem_insert_of_mem (hmem_take_r u b j),
                Or.inr (hadj_A_B j z (b j) hzA (hbB j) hzne).symm⟩
          · exact ⟨u j, Finset.mem_insert_of_mem (hmem_take_l u b j), Or.inr (hadj_A_cd j (u j) (huA j)).1⟩
          · exact ⟨u j, Finset.mem_insert_of_mem (hmem_take_l u b j), Or.inr (hadj_A_cd j (u j) (huA j)).2⟩
          · by_cases hzb : z = b j
            · exact ⟨b j, Finset.mem_insert_of_mem (hmem_take_r u b j), Or.inl hzb.symm⟩
            · exact ⟨b j, Finset.mem_insert_of_mem (hmem_take_r u b j),
                Or.inr (hadj_B_B j (b j) z (hbB j) hzB (Ne.symm hzb))⟩
    have hr5 : (p1 || p3 || p5 || !p9) = true → recv (rows 5) Z := by
      simp only [Bool.or_eq_true, Bool.not_eq_true',
        p1, p3, p5, p9, decide_eq_true_eq, decide_eq_false_iff_not]
      rintro (((hqZ | ⟨j, hvZ⟩) | ⟨j, hcZ⟩) | hhZ)
      · exact Or.inl ⟨q, hqZ, Finset.mem_insert_self _ _⟩
      · exact Or.inl ⟨v j, hvZ, Finset.mem_insert_of_mem (hmem_take_l v c j)⟩
      · exact Or.inl ⟨c j, hcZ, Finset.mem_insert_of_mem (hmem_take_r v c j)⟩
      · right
        intro z hz
        rcases hpart z with rfl | rfl | ⟨j, hzblk⟩
        · exact ⟨q, Finset.mem_insert_self _ _, Or.inr hadj_qp⟩
        · exact ⟨z, Finset.mem_insert_self _ _, Or.inl rfl⟩
        · simp only [block, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzblk
          rcases hzblk with (hzA | rfl | rfl) | hzB
          · exact ⟨c j, Finset.mem_insert_of_mem (hmem_take_r v c j), Or.inr (hadj_A_cd j z hzA).1.symm⟩
          · exact ⟨c j, Finset.mem_insert_of_mem (hmem_take_r v c j), Or.inl rfl⟩
          · exact ⟨v j, Finset.mem_insert_of_mem (hmem_take_l v c j), Or.inr (hadj_A_cd j (v j) (hvA j)).2⟩
          · by_cases hzT : z ∈ T j
            · have hzh : z ≠ h j := fun h1 => hhZ ⟨j, h1 ▸ hz⟩
              have hvne : v j ∉ e j z := fun hvz => hzh (hv_uniq j z hzT hvz)
              exact ⟨v j, Finset.mem_insert_of_mem (hmem_take_l v c j),
                Or.inr (hadj_A_B j (v j) z (hvA j) hzB hvne)⟩
            · exact ⟨q, Finset.mem_insert_self _ _,
                Or.inr (hadj_q_BT j z (Finset.mem_sdiff.mpr ⟨hzB, hzT⟩))⟩
    have hr6 : (p1 || p9 || p5 || !p6) = true → recv (rows 6) Z := by
      simp only [Bool.or_eq_true, Bool.not_eq_true',
        p1, p5, p6, p9, decide_eq_true_eq, decide_eq_false_iff_not]
      rintro (((hqZ | ⟨j, hhZ⟩) | ⟨j, hcZ⟩) | hdZ)
      · exact Or.inl ⟨q, hqZ, Finset.mem_insert_self _ _⟩
      · exact Or.inl ⟨h j, hhZ, Finset.mem_insert_of_mem (hmem_take_l h c j)⟩
      · exact Or.inl ⟨c j, hcZ, Finset.mem_insert_of_mem (hmem_take_r h c j)⟩
      · right
        intro z hz
        rcases hpart z with rfl | rfl | ⟨j, hzblk⟩
        · exact ⟨q, Finset.mem_insert_self _ _, Or.inr hadj_qp⟩
        · exact ⟨z, Finset.mem_insert_self _ _, Or.inl rfl⟩
        · simp only [block, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzblk
          rcases hzblk with (hzA | rfl | rfl) | hzB
          · exact ⟨c j, Finset.mem_insert_of_mem (hmem_take_r h c j), Or.inr (hadj_A_cd j z hzA).1.symm⟩
          · exact ⟨c j, Finset.mem_insert_of_mem (hmem_take_r h c j), Or.inl rfl⟩
          · exact (hdZ ⟨j, hz⟩).elim
          · by_cases hzh : z = h j
            · exact ⟨h j, Finset.mem_insert_of_mem (hmem_take_l h c j), Or.inl hzh.symm⟩
            · exact ⟨h j, Finset.mem_insert_of_mem (hmem_take_l h c j),
                Or.inr (hadj_B_B j (h j) z (hhB j) hzB (Ne.symm hzh))⟩
    have hr7 : (p1 || p4 || p6 || !p8) = true → recv (rows 7) Z := by
      simp only [Bool.or_eq_true, Bool.not_eq_true',
        p1, p4, p6, p8, decide_eq_true_eq, decide_eq_false_iff_not]
      rintro (((hqZ | ⟨j, hwZ⟩) | ⟨j, hdZ⟩) | hbZ)
      · exact Or.inl ⟨q, hqZ, Finset.mem_insert_self _ _⟩
      · exact Or.inl ⟨w j, hwZ, Finset.mem_insert_of_mem (hmem_take_l w d j)⟩
      · exact Or.inl ⟨d j, hdZ, Finset.mem_insert_of_mem (hmem_take_r w d j)⟩
      · right
        intro z hz
        rcases hpart z with rfl | rfl | ⟨j, hzblk⟩
        · exact ⟨q, Finset.mem_insert_self _ _, Or.inr hadj_qp⟩
        · exact ⟨z, Finset.mem_insert_self _ _, Or.inl rfl⟩
        · simp only [block, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzblk
          rcases hzblk with (hzA | rfl | rfl) | hzB
          · exact ⟨d j, Finset.mem_insert_of_mem (hmem_take_r w d j), Or.inr (hadj_A_cd j z hzA).2.symm⟩
          · exact ⟨w j, Finset.mem_insert_of_mem (hmem_take_l w d j), Or.inr (hadj_A_cd j (w j) (hwA j)).1⟩
          · exact ⟨d j, Finset.mem_insert_of_mem (hmem_take_r w d j), Or.inl rfl⟩
          · by_cases hzT : z ∈ T j
            · have hzb : z ≠ b j := fun h1 => hbZ ⟨j, h1 ▸ hz⟩
              have hwne : w j ∉ e j z := fun hwz => hzb (hw_uniq j z hzT hwz)
              exact ⟨w j, Finset.mem_insert_of_mem (hmem_take_l w d j),
                Or.inr (hadj_A_B j (w j) z (hwA j) hzB hwne)⟩
            · exact ⟨q, Finset.mem_insert_self _ _,
                Or.inr (hadj_q_BT j z (Finset.mem_sdiff.mpr ⟨hzB, hzT⟩))⟩
    have hsum_card : (Finset.univ.filter fun i : Fin 8 => recv (rows i) Z).card =
        ∑ i : Fin 8, if recv (rows i) Z then 1 else 0 := by
      rw [Finset.card_filter]
    rw [hsum_card, Fin.sum_univ_eight]
    have hle_ite : ∀ (b : Bool) (P : Prop) [Decidable P], (b = true → P) →
        (if b then 1 else 0) ≤ (if P then 1 else 0) := fun b P _ h => by
      cases b
      · simp
      · simp [h rfl]
    have h5 := EightRowsStaticAux.ten_bool_ge_five p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
    have h0' := hle_ite _ _ hr0
    have h1' := hle_ite _ _ hr1
    have h2' := hle_ite _ _ hr2
    have h3' := hle_ite _ _ hr3
    have h4' := hle_ite _ _ hr4
    have h5' := hle_ite _ _ hr5
    have h6' := hle_ite _ _ hr6
    have h7' := hle_ite _ _ hr7
    omega
  -- Part 3: Weight bound from Parts 1 and 2
  refine ⟨hsum_rows, hge5, ?_⟩
  intro f ⟨hf_nonneg, hf_row⟩
  have h1 : 5 * (∑ Z ∈ tests, f Z) ≤
      ∑ Z ∈ tests, ((Finset.univ.filter fun i : Fin 8 => recv (rows i) Z).card : ℝ) * f Z := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Z hZ => ?_
    have h5Z : (5 : ℝ) ≤ ((Finset.univ.filter fun i : Fin 8 => recv (rows i) Z).card : ℝ) := by
      exact_mod_cast hge5 Z hZ
    exact mul_le_mul_of_nonneg_right h5Z (hf_nonneg Z hZ)
  have h2 : (∑ Z ∈ tests, ((Finset.univ.filter fun i : Fin 8 => recv (rows i) Z).card : ℝ) * f Z) =
      ∑ i : Fin 8, ∑ Z ∈ tests, if recv (rows i) Z then f Z else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have h3 : (∑ i : Fin 8, ∑ Z ∈ tests, if recv (rows i) Z then f Z else 0) ≤
      ∑ i : Fin 8, ((rows i).card : ℝ) :=
    Finset.sum_le_sum fun i _ => hf_row (rows i)
  have h4 : (∑ i : Fin 8, ((rows i).card : ℝ)) = (5 : ℝ) + 14 * (r : ℝ) := by
    rw [← Nat.cast_sum, hsum_rows]
    push_cast
    rfl
  exact h1.trans (h2 ▸ h3.trans h4.le)
