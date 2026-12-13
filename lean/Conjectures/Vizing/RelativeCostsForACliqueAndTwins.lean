import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fin.VecNotation

private theorem relativeIndependentLayers {W : Type} [Fintype W]
    (H : SimpleGraph W) (P : W → Prop) :
    ∃ I : Finset W, (∀ y ∈ I, P y) ∧ (∀ y ∈ I, ∀ z ∈ I, ¬ H.Adj y z) ∧
      ∀ y, P y → y ∉ I → ∃ z ∈ I, H.Adj z y := by
  classical
  let good (J : Finset W) :=
    (∀ y ∈ J, P y) ∧ ∀ y ∈ J, ∀ z ∈ J, ¬ H.Adj y z
  obtain ⟨I, hI, hMax⟩ :=
    Finset.exists_max_image (Finset.univ.filter good) Finset.card ⟨∅, by simp [good]⟩
  have hGood : good I := (Finset.mem_filter.mp hI).2
  refine ⟨I, hGood.1, hGood.2, ?_⟩
  intro y hy hyI
  by_contra hn
  have hNo (z : W) (hz : z ∈ I) : ¬ H.Adj z y := fun ha => hn ⟨z, hz, ha⟩
  have hInsert : good (insert y I) := by
    simp only [good, Finset.mem_insert]
    constructor
    · rintro z (rfl | hz)
      · exact hy
      · exact hGood.1 z hz
    · rintro z (rfl | hz) w (rfl | hw)
      · exact H.irrefl
      · exact fun ha => hNo w hw ha.symm
      · exact hNo z hz
      · exact hGood.2 z hz w hw
  have hle := hMax (insert y I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInsert⟩)
  rw [Finset.card_insert_of_notMem hyI] at hle
  omega

private theorem relativeAllocateLayers {V W ι : Type} [DecidableEq V] [DecidableEq W]
    (D : Finset (V × W)) (U : Finset V) (layer : W → Finset V) (L : W → Finset ι)
    (inLayer : ∀ v y, v ∈ layer y ↔ (v,y) ∈ D)
    (cap : ∀ y, (L y).card ≤ (layer y ∩ U).card) :
    ∃ B : ι → Finset (V × W),
      (∀ i, B i ⊆ D ∧ (∀ j, i ≠ j → Disjoint (B i) (B j))) ∧
      (∀ i y, y ∈ (B i).image Prod.snd ↔ i ∈ L y) ∧
      (∀ i, ∀ z ∈ B i, z.1 ∈ U) := by
  classical
  have existsEmb (y : W) : Nonempty (↥(L y) ↪ ↥(layer y ∩ U)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using cap y)
  let emb (y : W) : ↥(L y) ↪ ↥(layer y ∩ U) := Classical.choice (existsEmb y)
  let B (i : ι) := D.filter fun z =>
    ∃ hi : i ∈ L z.2, (emb z.2 ⟨i, hi⟩).val = z.1
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro j hij
    refine Finset.disjoint_left.mpr ?_
    intro z hi hj
    obtain ⟨hLi, ei⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hLj, ej⟩ := (Finset.mem_filter.mp hj).2
    apply hij
    exact congrArg Subtype.val ((emb z.2).injective (Subtype.ext (ei.trans ej.symm)))
  · intro i y
    constructor
    · intro hy
      obtain ⟨⟨v,z⟩, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hi, _⟩ := (Finset.mem_filter.mp hz).2
      exact hi
    · intro hi
      let u := emb y ⟨i, hi⟩
      have hu : u.val ∈ layer y := (Finset.mem_inter.mp u.property).1
      exact Finset.mem_image.mpr
        ⟨(u.val,y), Finset.mem_filter.mpr ⟨(inLayer _ _).mp hu, hi, rfl⟩, rfl⟩
  · intro i z hz
    obtain ⟨hi, he⟩ := (Finset.mem_filter.mp hz).2
    exact he ▸ (Finset.mem_inter.mp (emb z.2 ⟨i, hi⟩).property).2

private theorem relativeMemLabel (p : Prop) [Decidable p] (i j : Fin 3) :
    i ∈ (if p then ({j} : Finset (Fin 3)) else ∅) ↔ i = j ∧ p := by
  by_cases h : p <;> simp [h]

theorem Conjectures.Vizing.RelativeCostsForACliqueAndTwins : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∀ (A K : Finset V) (c d : V),
    A.Nonempty → K.Nonempty → Disjoint A K → c ≠ d →
    c ∉ A ∪ K → d ∉ A ∪ K →
    (∀ x, G.Adj c x ↔ x ∈ A) → (∀ x, G.Adj d x ↔ x ∈ A) →
    (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) →
    let covered (X : Finset V) (v : V) := ∃ u ∈ X, u = v ∨ G.Adj u v
    let covers (X T : Finset V) := ∀ v ∈ T, covered X v
    let hit (X T : Finset V) := ∃ v ∈ T, v ∈ X
    let recv (X T : Finset V) := hit X T ∨ covers X T
    let minD (F : SimpleGraph V) (T : Finset V) (n : ℕ) :=
      IsLeast {k : ℕ | ∃ X : Finset V, X.card = k ∧ ∀ v ∈ T, ∃ u ∈ X, u = v ∨ F.Adj u v} n
    let S := A ∪ K ∪ {c,d}
    let U := Finset.univ.filter fun v => covered S v
    let Λ := Fin 3
    let T : Λ → Finset V := ![K,{c},{d}]
    let a (X : Finset V) : ℕ := if recv X K then 1 else 0
    let save (X : Finset V) :=
      recv X {c} ∧ recv X {d} ∧ c ∉ X ∧ d ∉ X ∧
      ∃ v, (covers {v} {c} ∨ covers {v} {d}) ∧ ¬ covered X v
    let b (X : Finset V) : ℕ :=
      (if recv X {c} then 1 else 0) + (if recv X {d} then 1 else 0) -
        (if save X then 1 else 0)
    minD G S 3 →
    (∀ X, a X = a (X ∩ U) ∧ b X = b (X ∩ U) ∧
      (1 ≤ a X ↔ covers X K) ∧ (1 ≤ b X ↔ covered X c ∨ covered X d) ∧
      (2 ≤ b X ↔ covers X (A ∪ {c,d})) ∧ a X + b X ≤ (X ∩ U).card) ∧
    (∀ s t : ℕ, s ≤ 1 → t ≤ 2 →
      IsLeast {n : ℕ | ∃ X, a X ≥ s ∧ b X ≥ t ∧ X.card = n} (s+t)) ∧
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (D : Finset (V × W)),
    let layer (y : W) := Finset.univ.filter fun x : V => (x,y) ∈ D
    let domH (Q : Finset W) := ∀ y : W, ∃ z ∈ Q, z = y ∨ H.Adj z y
    (∀ z : V × W, z.1 ∈ S → ∃ u ∈ D, u = z ∨ (G.boxProd H).Adj u z) →
    let anchors (A : Λ → Finset (V × W)) :=
      (∀ i, A i ⊆ D ∧ (∀ j, i ≠ j → Disjoint (A i) (A j)) ∧
        domH ((A i).image Prod.snd) ∧
        (∀ y, hit (layer y) (T i) → y ∈ (A i).image Prod.snd))
    ∃ B, anchors B ∧ ∀ i, ∀ z ∈ B i, z.1 ∈ U) := by
  classical
  intro V _ G A K c d hA hK hAK hcd hc hd hcAdj hdAdj hClique covered covers hit recv minD S U Λ T a save b hmin
  obtain ⟨k, hk⟩ := hK
  have hcK : c ∉ K := fun h => hc (Finset.mem_union_right _ h)
  have hdK : d ∉ K := fun h => hd (Finset.mem_union_right _ h)
  have memS (v : V) : v ∈ S ↔ v ∈ A ∨ v ∈ K ∨ v = c ∨ v = d := by
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have mono {X Y : Finset V} (h : X ⊆ Y) {v : V} :
      covered X v → covered Y v := by
    rintro ⟨u, hu, huv⟩
    exact ⟨u, h hu, huv⟩
  have self {X : Finset V} {v : V} (h : v ∈ X) : covered X v := ⟨v, h, Or.inl rfl⟩
  have endpoint {X : Finset V} {e : V} (he : e = c ∨ e = d) :
      covered X e ↔ e ∈ X ∨ hit X A := by
    have adj (u : V) : G.Adj u e ↔ u ∈ A := by
      rw [G.adj_comm]
      rcases he with rfl | rfl
      · exact hcAdj u
      · exact hdAdj u
    constructor
    · rintro ⟨u, hu, rfl | huv⟩
      · exact Or.inl hu
      · exact Or.inr ⟨u, (adj u).mp huv, hu⟩
    · rintro (heX | ⟨u, huA, huX⟩)
      · exact self heX
      · exact ⟨u, huX, Or.inr ((adj u).mpr huA)⟩
  have endA {X : Finset V} (h : c ∈ X ∨ d ∈ X) : covers X A := by
    intro v hv
    rcases h with hcX | hdX
    · exact ⟨c, hcX, Or.inr ((hcAdj v).mpr hv)⟩
    · exact ⟨d, hdX, Or.inr ((hdAdj v).mpr hv)⟩
  have recv_one (X : Finset V) (v : V) : recv X {v} ↔ covered X v := by
    change (∃ u ∈ ({v} : Finset V), u ∈ X) ∨
      (∀ u ∈ ({v} : Finset V), covered X u) ↔ covered X v
    simp only [Finset.mem_singleton, exists_eq_left, forall_eq]
    exact or_iff_right_of_imp self
  have clique_cover {X : Finset V} (h : hit X K) : covers X K := by
    obtain ⟨u, huK, huX⟩ := h
    intro v hv
    by_cases hEq : u = v
    · exact ⟨u, huX, Or.inl hEq⟩
    · exact ⟨u, huX, Or.inr (hClique u huK v hv hEq)⟩
  have recvK (X : Finset V) : recv X K ↔ covers X K :=
    or_iff_right_of_imp clique_cover
  have both_cover (X : Finset V) :
      covers X (A ∪ {c,d}) ↔ covered X c ∧ covered X d ∧ covers X A := by
    change (∀ v ∈ A ∪ ({c,d} : Finset V), covered X v) ↔ _
    simp [covers]
  have save_iff (X : Finset V) :
      save X ↔ covered X c ∧ covered X d ∧ ¬ covers X A := by
    have singleton (v : V) :
        (covers {v} {c} ∨ covers {v} {d}) ↔ v = c ∨ v = d ∨ v ∈ A := by
      change ((∀ u ∈ ({c} : Finset V), covered {v} u) ∨
        (∀ u ∈ ({d} : Finset V), covered {v} u)) ↔ _
      simp only [Finset.mem_singleton, forall_eq, endpoint (Or.inl rfl),
        endpoint (Or.inr rfl)]
      change (c = v ∨ (∃ u ∈ A, u ∈ ({v} : Finset V))) ∨
        (d = v ∨ (∃ u ∈ A, u ∈ ({v} : Finset V))) ↔ _
      simp only [Finset.mem_singleton, exists_eq_right]
      aesop
    change (recv X {c} ∧ recv X {d} ∧ c ∉ X ∧ d ∉ X ∧
      ∃ v, (covers {v} {c} ∨ covers {v} {d}) ∧ ¬ covered X v) ↔ _
    simp only [recv_one, singleton]
    constructor
    · rintro ⟨hcc, hdd, _, _, v, hv, hmiss⟩
      refine ⟨hcc, hdd, fun hXA => hmiss ?_⟩
      rcases hv with rfl | rfl | hvA
      · exact hcc
      · exact hdd
      · exact hXA v hvA
    · rintro ⟨hcc, hdd, hmiss⟩
      obtain ⟨v, hvA, hv⟩ : ∃ v ∈ A, ¬ covered X v := by
        simpa only [covers, not_forall, exists_prop] using hmiss
      exact ⟨hcc, hdd, fun h => hmiss (endA (Or.inl h)),
        fun h => hmiss (endA (Or.inr h)), v, Or.inr (Or.inr hvA), hv⟩
  have a_formula (X : Finset V) : a X = if covers X K then 1 else 0 := by
    simp only [a, recvK]
  have b_formula (X : Finset V) :
      b X = (if covered X c then 1 else 0) + (if covered X d then 1 else 0) -
        (if save X then 1 else 0) := by
    simp only [b, recv_one]
  have a_one (X : Finset V) : 1 ≤ a X ↔ covers X K := by
    by_cases h : covers X K <;> simp [a_formula, h]
  have b_levels (X : Finset V) :
      (1 ≤ b X ↔ covered X c ∨ covered X d) ∧
      (2 ≤ b X ↔ covers X (A ∪ {c,d})) ∧ b X ≤ 2 := by
    simp only [b_formula, save_iff, both_cover]
    by_cases h1 : covered X c <;> by_cases h2 : covered X d <;>
      by_cases h3 : covers X A <;> simp [h1, h2, h3]
  have a_bound (X : Finset V) : a X ≤ 1 := by
    rw [a_formula]
    split <;> decide
  have memU {v : V} : v ∈ U ↔ covered S v := by
    simp [U]
  have local_cover (X : Finset V) {v : V} (hv : v ∈ S) :
      covered X v ↔ covered (X ∩ U) v := by
    constructor
    · rintro ⟨u, hu, rfl | huv⟩
      · exact self (Finset.mem_inter.mpr ⟨hu, memU.mpr (self hv)⟩)
      · exact ⟨u, Finset.mem_inter.mpr ⟨hu, memU.mpr ⟨v, hv, Or.inr huv.symm⟩⟩,
          Or.inr huv⟩
    · exact mono Finset.inter_subset_left
  have kS {v : V} (hv : v ∈ K) : v ∈ S := (memS v).mpr (Or.inr (Or.inl hv))
  have cS : c ∈ S := (memS c).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have dS : d ∈ S := (memS d).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have locality (X : Finset V) : a X = a (X ∩ U) ∧ b X = b (X ∩ U) := by
    have hK' : covers X K ↔ covers (X ∩ U) K :=
      forall₂_congr fun _ hv => local_cover X (kS hv)
    have hA' : covers X A ↔ covers (X ∩ U) A :=
      forall₂_congr fun v hv => local_cover X ((memS v).mpr (Or.inl hv))
    constructor
    · simp only [a_formula, hK']
    · simp only [b_formula, save_iff, local_cover X cS, local_cover X dS, hA']
  -- Complete the clique and twin demands separately, then apply the minimum for S.
  have lower (X : Finset V) (s t : ℕ) (hs : s ≤ 1) (ht : t ≤ 2)
      (hx : s ≤ a X) (hy : t ≤ b X) : s + t ≤ X.card := by
    obtain ⟨Y, hYs, hY⟩ : ∃ Y : Finset V, Y.card ≤ 1 - s ∧ covers (X ∪ Y) K := by
      by_cases hz : s = 0
      · refine ⟨{k}, by simp [hz], clique_cover ⟨k, hk, ?_⟩⟩
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · have hcov := (a_one X).mp (show 1 ≤ a X by omega)
        exact ⟨∅, Nat.zero_le _, fun v hv => mono Finset.subset_union_left (hcov v hv)⟩
    obtain ⟨Z, hZt, hZ⟩ :
        ∃ Z : Finset V, Z.card ≤ 2 - t ∧ covers (X ∪ Z) (A ∪ {c,d}) := by
      have inserted (u : V) : u ∈ X ∪ ({u} : Finset V) :=
        Finset.mem_union_right _ (Finset.mem_singleton_self _)
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · have hce : c ∈ X ∪ ({c,d} : Finset V) := by simp
        have hde : d ∈ X ∪ ({c,d} : Finset V) := by simp
        exact ⟨{c,d}, by simp [hcd], (both_cover _).mpr
          ⟨self hce, self hde, endA (Or.inl hce)⟩⟩
      · rcases (b_levels X).1.mp hy with hcc | hdd
        · exact ⟨{d}, by simp, (both_cover _).mpr
            ⟨mono Finset.subset_union_left hcc, self (inserted d), endA (Or.inr (inserted d))⟩⟩
        · exact ⟨{c}, by simp, (both_cover _).mpr
            ⟨self (inserted c), mono Finset.subset_union_left hdd, endA (Or.inl (inserted c))⟩⟩
      · exact ⟨∅, by simp, by simpa using (b_levels X).2.1.mp hy⟩
    have hXY : X ∪ Y ⊆ (X ∪ Y) ∪ Z := Finset.subset_union_left
    have hXZ : X ∪ Z ⊆ (X ∪ Y) ∪ Z :=
      Finset.union_subset (Finset.subset_union_left.trans hXY) Finset.subset_union_right
    obtain ⟨hcc, hdd, hAc⟩ := (both_cover _).mp hZ
    have hAll : covers ((X ∪ Y) ∪ Z) S := by
      intro v hv
      rcases (memS v).mp hv with h | h | rfl | rfl
      · exact mono hXZ (hAc v h)
      · exact mono hXY (hY v h)
      · exact mono hXZ hcc
      · exact mono hXZ hdd
    have hThree : 3 ≤ ((X ∪ Y) ∪ Z).card := hmin.2 ⟨_, rfl, hAll⟩
    have hXYcard := Finset.card_union_le X Y
    have hXYZcard := Finset.card_union_le (X ∪ Y) Z
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro X
    obtain ⟨ha, hb⟩ := locality X
    refine ⟨ha, hb, a_one X, (b_levels X).1, (b_levels X).2.1, ?_⟩
    exact lower (X ∩ U) (a X) (b X) (a_bound X) (b_levels X).2.2 ha.le hb.le
  · intro s t hs ht
    refine ⟨?_, ?_⟩
    · let Y : Finset V := if s = 0 then ∅ else {k}
      let Z : Finset V := if t = 0 then ∅ else if t = 1 then {c} else {c,d}
      have hY : Y.card = s := by
        rcases (show s = 0 ∨ s = 1 by omega) with h | h <;> simp [Y, h]
      have hZ : Z.card = t := by
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with h | h | h <;>
          simp [Z, h, hcd]
      have hDisj : Disjoint Y Z := by
        have hkc : k ≠ c := fun h => hcK (h ▸ hk)
        have hkd : k ≠ d := fun h => hdK (h ▸ hk)
        by_cases hs' : s = 0 <;> by_cases ht' : t = 0 <;> by_cases ht'' : t = 1 <;>
          simp [Y, Z, hs', ht', ht'', hkc, hkd]
      have hZc (h : t ≠ 0) : c ∈ Z := by
        by_cases ht' : t = 1 <;> simp [Z, h, ht']
      have hZd (h : t = 2) : d ∈ Z := by simp [Z, h]
      refine ⟨Y ∪ Z, ?_, ?_, by rw [Finset.card_union_of_disjoint hDisj, hY, hZ]⟩
      · rcases (show s = 0 ∨ s = 1 by omega) with h | h
        · simp [h]
        · rw [h]
          exact (a_one _).mpr (clique_cover
            ⟨k, hk, Finset.mem_union_left _ (by simp [Y, h])⟩)
      · rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with h | h | h
        · simp [h]
        · rw [h]
          exact (b_levels _).1.mpr
            (Or.inl (self (Finset.mem_union_right _ (hZc (by omega)))))
        · rw [h]
          have hce := Finset.mem_union_right Y (hZc (by omega))
          have hde := Finset.mem_union_right Y (hZd h)
          exact (b_levels _).2.1.mpr ((both_cover _).mpr
            ⟨self hce, self hde, endA (Or.inl hce)⟩)
    · rintro n ⟨X, hx, hy, rfl⟩
      exact lower X s t hs ht hx hy
  · intro W _ H D layer domH hD anchors
    have inLayer {v : V} {y : W} : v ∈ layer y ↔ (v,y) ∈ D := by
      simp [layer]
    have vertical (v : V) (y : W) (hv : v ∈ S) (hm : ¬ covered (layer y) v) :
        ∃ z, H.Adj z y ∧ v ∈ layer z := by
      obtain ⟨⟨u,z⟩, huz, heq | hadj⟩ := hD (v,y) hv
      · cases heq
        exact False.elim (hm (self (inLayer.mpr huz)))
      · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨hG, rfl⟩ | ⟨hH, rfl⟩
        · exact False.elim (hm ⟨u, inLayer.mpr huz, Or.inr hG⟩)
        · exact ⟨z, hH, inLayer.mpr huz⟩
    -- Saving layers in I retain c. Other saving layers retain d.
    obtain ⟨I, hSaved, hIndependent, nearI⟩ :=
      relativeIndependentLayers H (fun y => save (layer y))
    let C (y : W) := covered (layer y) c ∧ (¬ save (layer y) ∨ y ∈ I)
    let E (y : W) := covered (layer y) d ∧ (¬ save (layer y) ∨ y ∉ I)
    have cKeep {y : W} (hy : c ∈ layer y) : C y :=
      ⟨self hy, Or.inl fun hs => (save_iff _).mp hs |>.2.2 (endA (Or.inl hy))⟩
    have dKeep {y : W} (hy : d ∈ layer y) : E y :=
      ⟨self hy, Or.inl fun hs => (save_iff _).mp hs |>.2.2 (endA (Or.inr hy))⟩
    have nearE (y : W) (hs : save (layer y)) (hy : y ∈ I) :
        ∃ z, H.Adj z y ∧ E z := by
      by_cases hn : ∃ z, H.Adj z y ∧ save (layer z)
      · obtain ⟨z, hzy, hz⟩ := hn
        exact ⟨z, hzy, (save_iff _).mp hz |>.2.1,
          Or.inr fun hzi => hIndependent z hzi y hy hzy⟩
      -- Without a saving neighbor, a missed vertex of A supplies a neighbor retaining d.
      · obtain ⟨v, hvA, hv⟩ : ∃ v ∈ A, ¬ covered (layer y) v := by
          simpa only [covers, not_forall, exists_prop] using (save_iff _).mp hs |>.2.2
        obtain ⟨z, hzy, hvz⟩ := vertical v y ((memS v).mpr (Or.inl hvA)) hv
        exact ⟨z, hzy, (endpoint (Or.inr rfl)).mpr (Or.inr ⟨v, hvA, hvz⟩),
          Or.inl fun hsz => hn ⟨z, hzy, hsz⟩⟩
    let L (y : W) : Finset (Fin 3) :=
      (if covers (layer y) K then {0} else ∅) ∪
      (if C y then {1} else ∅) ∪ (if E y then {2} else ∅)
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have L0 (y : W) : (0 : Fin 3) ∈ L y ↔ covers (layer y) K := by
      simp [L, relativeMemLabel, h01, h02]
    have L1 (y : W) : (1 : Fin 3) ∈ L y ↔ C y := by
      simp [L, relativeMemLabel, Ne.symm h01, h12]
    have L2 (y : W) : (2 : Fin 3) ∈ L y ↔ E y := by
      simp [L, relativeMemLabel, Ne.symm h02, Ne.symm h12]
    have bCount (y : W) : b (layer y) = (if C y then 1 else 0) + (if E y then 1 else 0) := by
      rw [b_formula]
      by_cases hs : save (layer y)
      · obtain ⟨hcc, hdd, _⟩ := (save_iff _).mp hs
        by_cases hi : y ∈ I <;> simp [C, E, hs, hcc, hdd, hi]
      · simp [C, E, hs]
    have cap (y : W) : (L y).card ≤ (layer y ∩ U).card := by
      obtain ⟨ha, hb⟩ := locality (layer y)
      have hCost := lower (layer y ∩ U) (a (layer y)) (b (layer y))
        (a_bound _) (b_levels _).2.2 ha.le hb.le
      have countOne (p : Prop) [Decidable p] (i : Λ) :
          (if p then ({i} : Finset Λ) else ∅).card = if p then 1 else 0 := by
        split <;> simp_all
      let F : Finset Λ := if covers (layer y) K then {0} else ∅
      let J : Finset Λ := if C y then {1} else ∅
      let N : Finset Λ := if E y then {2} else ∅
      calc
        (L y).card = ((F ∪ J) ∪ N).card := rfl
        _ ≤ (F ∪ J).card + N.card := Finset.card_union_le _ _
        _ ≤ F.card + J.card + N.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ = a (layer y) + b (layer y) := by
          simp only [F, J, N, countOne, a_formula, bCount, Nat.add_assoc]
        _ ≤ (layer y ∩ U).card := hCost
    obtain ⟨B, hParts, proj, hSupport⟩ := relativeAllocateLayers D U layer L
      (fun _ _ => inLayer) cap
    have dom0 (y : W) : ∃ z, (0 : Λ) ∈ L z ∧ (z = y ∨ H.Adj z y) := by
      by_cases h : covers (layer y) K
      · exact ⟨y, (L0 y).mpr h, Or.inl rfl⟩
      · obtain ⟨v, hvK, hv⟩ : ∃ v ∈ K, ¬ covered (layer y) v := by
          simpa only [covers, not_forall, exists_prop] using h
        obtain ⟨z, hzy, hvz⟩ := vertical v y (kS hvK) hv
        exact ⟨z, (L0 z).mpr (clique_cover ⟨v, hvK, hvz⟩), Or.inr hzy⟩
    have dom1 (y : W) : ∃ z, (1 : Λ) ∈ L z ∧ (z = y ∨ H.Adj z y) := by
      by_cases h : covered (layer y) c
      · by_cases hs : save (layer y)
        · by_cases hi : y ∈ I
          · exact ⟨y, (L1 y).mpr ⟨h, Or.inr hi⟩, Or.inl rfl⟩
          · obtain ⟨z, hz, hzy⟩ := nearI y hs hi
            exact ⟨z, (L1 z).mpr ⟨((save_iff _).mp (hSaved z hz)).1, Or.inr hz⟩,
              Or.inr hzy⟩
        · exact ⟨y, (L1 y).mpr ⟨h, Or.inl hs⟩, Or.inl rfl⟩
      · obtain ⟨z, hzy, hcz⟩ := vertical c y cS h
        exact ⟨z, (L1 z).mpr (cKeep hcz), Or.inr hzy⟩
    have dom2 (y : W) : ∃ z, (2 : Λ) ∈ L z ∧ (z = y ∨ H.Adj z y) := by
      by_cases h : covered (layer y) d
      · by_cases hs : save (layer y)
        · by_cases hi : y ∈ I
          · obtain ⟨z, hzy, hz⟩ := nearE y hs hi
            exact ⟨z, (L2 z).mpr hz, Or.inr hzy⟩
          · exact ⟨y, (L2 y).mpr ⟨h, Or.inr hi⟩, Or.inl rfl⟩
        · exact ⟨y, (L2 y).mpr ⟨h, Or.inl hs⟩, Or.inl rfl⟩
      · obtain ⟨z, hzy, hdz⟩ := vertical d y dS h
        exact ⟨z, (L2 z).mpr (dKeep hdz), Or.inr hzy⟩
    have three (i : Λ) : i = 0 ∨ i = 1 ∨ i = 2 := by
      have hi : i.val < 3 := i.isLt
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    refine ⟨B, ?_, hSupport⟩
    · intro i
      refine ⟨(hParts i).1, (hParts i).2, ?_, ?_⟩
      · intro y
        obtain ⟨z, hz, hzy⟩ : ∃ z, i ∈ L z ∧ (z = y ∨ H.Adj z y) := by
          rcases three i with rfl | rfl | rfl
          · exact dom0 y
          · exact dom1 y
          · exact dom2 y
        exact ⟨z, (proj i z).mpr hz, hzy⟩
      · intro y hh
        apply (proj i y).mpr
        rcases three i with rfl | rfl | rfl
        · exact (L0 y).mpr (clique_cover hh)
        · obtain ⟨v, hv, hvL⟩ := hh
          have he : v = c := Finset.mem_singleton.mp hv
          exact (L1 y).mpr (cKeep (he ▸ hvL))
        · obtain ⟨v, hv, hvL⟩ := hh
          have he : v = d := Finset.mem_singleton.mp hv
          exact (L2 y).mpr (dKeep (he ▸ hvL))
