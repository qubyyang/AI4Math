import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open Finset

namespace TruncatedIncidenceProof

variable {V W : Type} [Fintype V] [Fintype W]

-- The partition budget uses the finite counting argument from the companion
-- proof of PointwiseLimitedBoundAndTrimming.
private def near (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

omit [Fintype V] in
private theorem near_symm {G : SimpleGraph V} {x y : V} (h : near G x y) : near G y x :=
  h.imp Eq.symm SimpleGraph.Adj.symm

private noncomputable def nb (G : SimpleGraph V) (x : V) : Finset V :=
  by
    classical
    exact univ.filter (fun y => y = x ∨ G.Adj y x)

private theorem mem_nb {G : SimpleGraph V} {x y : V} : y ∈ nb G x ↔ near G y x := by
  classical
  simp [nb, near]

private def covers (G : SimpleGraph V) (A T : Finset V) : Prop :=
  ∀ x ∈ T, ∃ a ∈ A, near G a x

private def packing (G : SimpleGraph V) (P : Finset V) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (nb G a) (nb G b)

private def domMin (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsLeast {m : ℕ | ∃ A : Finset V, A.card = m ∧ covers G A univ} k

private def packMax (G : SimpleGraph V) (u : ℕ) : Prop :=
  IsGreatest {m : ℕ | ∃ A : Finset V, A.card = m ∧ packing G A} u

private def placement (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)) : Prop :=
  ∀ x, ∃ y ∈ D, near (G.boxProd H) y x

omit [Fintype V] [Fintype W] in
private theorem product_near {G : SimpleGraph V} {H : SimpleGraph W} {a x : V} {b y : W} :
    near (G.boxProd H) (a,b) (x,y) ↔
      (near G a x ∧ b = y) ∨ (near H b y ∧ a = x) := by
  simp only [near, Prod.mk.injEq, SimpleGraph.boxProd_adj]
  aesop

private theorem dom_pos [Nonempty V] {G : SimpleGraph V} {k : ℕ} (hk : domMin G k) : 0 < k := by
  obtain ⟨A, ha, hA⟩ := hk.1
  obtain ⟨a, ham, _⟩ := hA (Classical.choice (inferInstance : Nonempty V)) (mem_univ _)
  exact ha ▸ card_pos.mpr ⟨a, ham⟩

private noncomputable def row (D : Finset (V × W)) (g : V) : Finset W :=
  by
    classical
    exact univ.filter (fun h => (g,h) ∈ D)

private theorem pack_le_dom {G : SimpleGraph V} {k u : ℕ} (hk : domMin G k) (hu : packMax G u) :
    u ≤ k := by
  classical
  obtain ⟨A, ha, hA⟩ := hk.1
  obtain ⟨P, hp, hP⟩ := hu.1
  have h (x : V) : ∃ a ∈ A, near G a x := hA x (mem_univ _)
  let f (x : V) := (h x).choose
  have hf (x : V) := (h x).choose_spec
  rw [← ha, ← hp]
  apply card_le_card_of_injOn f
  · intro x _
    exact (hf x).1
  · intro a ha b hb he
    by_contra hn
    have hb' : near G (f a) b := by rw [he]; exact (hf b).2
    exact disjoint_left.mp (hP a ha b hb hn) (mem_nb.mpr (hf a).2) (mem_nb.mpr hb')

omit [Fintype V] [Fintype W] in
private theorem swap_placement {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
    (hD : placement G H D) :
    placement H G (D.map (Equiv.prodComm V W).toEmbedding) := by
  rintro ⟨y,x⟩
  obtain ⟨⟨a,b⟩, hab, hr⟩ := hD (x,y)
  exact ⟨(b,a), mem_map.mpr ⟨_,hab,rfl⟩,
    product_near.mpr (product_near.mp hr).symm⟩

private theorem pair_cover (G : SimpleGraph V) (S : Finset V) :
    ∃ C P : Finset V, covers G C S ∧ packing G P ∧ 2*C.card ≤ S.card + P.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hp : packing G S
    · exact ⟨S,S,fun x hx => ⟨x,hx,Or.inl rfl⟩,hp,by omega⟩
    have hex : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ x, near G x a ∧ near G x b := by
      unfold packing at hp
      simp only [Finset.disjoint_left, mem_nb] at hp
      push Not at hp
      exact hp
    obtain ⟨a,ha,b,hb,hab,x,hxa,hxb⟩ := hex
    have hb' := mem_erase.mpr ⟨hab.symm,hb⟩
    have hss : (S.erase a).erase b ⊂ S :=
      ⟨(erase_subset _ _).trans (erase_subset _ _), fun h => (mem_erase.mp (h hb)).1 rfl⟩
    obtain ⟨C,P,hC,hP,hcard⟩ := ih _ hss
    refine ⟨insert x C,P,?_,hP,?_⟩
    · intro y hy
      by_cases ea : y = a
      · exact ⟨x,mem_insert_self _ _,ea.symm ▸ hxa⟩
      by_cases eb : y = b
      · exact ⟨x,mem_insert_self _ _,eb.symm ▸ hxb⟩
      obtain ⟨z,hz,hzy⟩ := hC y (mem_erase.mpr ⟨eb,mem_erase.mpr ⟨ea,hy⟩⟩)
      exact ⟨z,mem_insert_of_mem hz,hzy⟩
    · have h₁ := card_erase_add_one ha
      have h₂ := card_erase_add_one hb'
      have h₃ := card_insert_le x C
      omega


private theorem least_cover (G : SimpleGraph V) (Z : Finset V) :
    ∃ j, IsLeast {m : ℕ | ∃ C : Finset V, C.card = m ∧ covers G C Z} j := by
  classical
  have hex : ∃ m : ℕ, ∃ C : Finset V, C.card = m ∧ covers G C Z :=
    ⟨Z.card, Z, rfl, fun x hx => ⟨x, hx, Or.inl rfl⟩⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hm => Nat.find_min' hex hm⟩

private theorem cover_partition (G : SimpleGraph V) (Z : Finset V) :
    ∃ (I : Finset V) (part : V → Finset V),
      IsLeast {m : ℕ | ∃ C : Finset V, C.card = m ∧ covers G C Z} I.card ∧
      (by classical exact I.biUnion part = Z) ∧ (∀ i ∈ I, part i ⊆ nb G i) ∧
      Set.PairwiseDisjoint (↑I : Set V) part := by
  classical
  obtain ⟨j, hj⟩ := least_cover G Z
  obtain ⟨I, hI, hcov⟩ := hj.1
  have hchoose (z : V) : ∃ i, z ∈ Z → i ∈ I ∧ z ∈ nb G i := by
    by_cases hz : z ∈ Z
    · obtain ⟨i, hi, hiz⟩ := hcov z hz
      exact ⟨i, fun _ => ⟨hi, mem_nb.mpr (near_symm hiz)⟩⟩
    · exact ⟨z, fun h => (hz h).elim⟩
  choose f hf using hchoose
  let part (i : V) := Z.filter (fun z => f z = i)
  refine ⟨I, part, hI ▸ hj, ?_, ?_, ?_⟩
  · ext z
    simp only [mem_biUnion, part, mem_filter]
    exact ⟨fun ⟨_, _, hz, _⟩ => hz, fun hz => ⟨f z, (hf z hz).1, hz, rfl⟩⟩
  · intro i _ z hz
    obtain ⟨hm, he⟩ := mem_filter.mp hz
    exact he ▸ (hf z hm).2
  · intro i _ j _ hij
    exact disjoint_left.mpr fun z hz hw => hij ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hw).2)

private theorem ledger_count {α β : Type} [Fintype β]
    (U : Finset α) (R : α → Finset β) (x : β → ℝ) :
    (by classical exact (∑ a ∈ U, ∑ b ∈ R a, x b) =
        ∑ b, ((U.filter fun a => b ∈ R a).card : ℝ) * x b) := by
  classical
  calc
    _ = ∑ a ∈ U, ∑ b : β, if b ∈ R a then x b else 0 := by
      apply sum_congr rfl
      intro a _
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [← sum_filter,sum_const,nsmul_eq_mul]

private theorem ledger_both {α β : Type} [Fintype α]
    (I : Finset β) (F : β → Finset α) :
    (by classical exact (∑ a : α, ((I.filter fun i => a ∈ F i).card : ℝ)) =
        ∑ i ∈ I, ((F i).card : ℝ)) := by
  classical
  simpa using (ledger_count I F fun _ => 1).symm

private theorem row_total (D : Finset (V × W)) :
    (∑ g : V, ((row D g).card : ℝ)) = (D.card : ℝ) := by
  classical
  have h : ∑ g : V, (row D g).card = D.card := by
    calc
      _ = ∑ p : V × W, if p ∈ D then (1 : ℕ) else 0 := by
        simp only [row, Finset.card_filter,Fintype.sum_prod_type]
      _ = _ := by rw [← sum_filter]; simp
  exact_mod_cast h

private abbrev swapped (D : Finset (V × W)) := D.map (Equiv.prodComm V W).toEmbedding

omit [Fintype V] [Fintype W] in
private theorem mem_swapped (D : Finset (V × W)) (g : V) (h : W) :
    (h,g) ∈ swapped D ↔ (g,h) ∈ D := by
  simp [swapped]

private theorem row_inter (D : Finset (V × W)) (R : Finset V) :
    (by classical exact (∑ h : W, ((row (swapped D) h ∩ R).card : ℝ)) =
        ∑ i ∈ R, ((row D i).card : ℝ)) := by
  classical
  have he (h : W) : row (swapped D) h ∩ R = R.filter fun i => h ∈ row D i := by
    ext i
    simp [row, and_comm]
  simp only [he]
  exact ledger_both R (row D)

private theorem miss_cover {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} (hD : placement G H D) (P : Finset V)
    {I : Finset V} {part : V → Finset V} (hpart : (by
      classical
      exact I.biUnion part = univ \ P.biUnion (nb G))) (hsub : ∀ i ∈ I, part i ⊆ nb G i)
    (hI : (by classical exact IsLeast {m : ℕ | ∃ C : Finset V,
      C.card = m ∧ covers G C (univ \ P.biUnion (nb G))} I.card)) (h : W) :
    (by
      classical
      exact (I.filter (fun i => h ∈ univ \ ((part i).biUnion (row D)).biUnion (nb H))).card
        ≤ (row (swapped D) h \ P).card) := by
  classical
  let J := I.filter (fun i => h ∈ univ \ ((part i).biUnion (row D)).biUnion (nb H))
  let R := row (swapped D) h \ P
  have hJ : J ⊆ I := filter_subset _ _
  have hc : covers G ((I \ J) ∪ R) (univ \ P.biUnion (nb G)) := by
    intro g hg
    obtain ⟨i,hi,hgi⟩ := mem_biUnion.mp (hpart.symm ▸ hg)
    by_cases hj : i ∈ J
    · obtain ⟨⟨a,b⟩,hab,hr⟩ := hD (g,h)
      rcases product_near.mp hr with ⟨hag,he⟩|⟨hbh,he⟩
      · subst b
        have ha : a ∈ R := by
          refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_swapped D a h).2 hab⟩, ?_⟩
          intro ha
          exact (mem_sdiff.mp hg).2 (mem_biUnion.mpr ⟨a,ha,mem_nb.mpr (near_symm hag)⟩)
        exact ⟨a,mem_union_right _ ha,hag⟩
      · subst a
        have hb : b ∈ (part i).biUnion (row D) :=
          mem_biUnion.mpr ⟨g,hgi,mem_filter.mpr ⟨mem_univ _,hab⟩⟩
        exact ((mem_sdiff.mp ((mem_filter.mp hj).2)).2
          (mem_biUnion.mpr ⟨b,hb,mem_nb.mpr (near_symm hbh)⟩)).elim
    · exact ⟨i,mem_union_left _ (mem_sdiff.mpr ⟨hi,hj⟩),near_symm (mem_nb.mp (hsub i hi hgi))⟩
  have hm := (hI.2 ⟨_, rfl, hc⟩).trans (card_union_le (I \ J) R)
  rw [card_sdiff_of_subset hJ] at hm
  have := card_le_card hJ
  change J.card ≤ R.card
  omega

private theorem block_pair {H : SimpleGraph W} {l v : ℕ}
    (hl : domMin H l) (hv : packMax H v) (X : Finset W) :
    (by classical exact (2 : ℝ) * l - v ≤ 2 * (X.card : ℝ) +
      ((univ \ X.biUnion (nb H)).card : ℝ)) := by
  classical
  let F := univ \ X.biUnion (nb H)
  obtain ⟨C,P,hC,hP,hcp⟩ := pair_cover H F
  have hCov : covers H (X ∪ C) univ := by
    intro h _
    by_cases hm : h ∈ X.biUnion (nb H)
    · obtain ⟨i,hi,hih⟩ := mem_biUnion.mp hm
      exact ⟨i,mem_union_left _ hi,near_symm (mem_nb.mp hih)⟩
    · obtain ⟨i,hi,hih⟩ := hC h (mem_sdiff.mpr ⟨mem_univ _,hm⟩)
      exact ⟨i,mem_union_right _ hi,hih⟩
  have h₁ := (hl.2 ⟨_,rfl,hCov⟩).trans (card_union_le X C)
  have h₂ : P.card ≤ v := hv.2 ⟨_,rfl,hP⟩
  have h₃ : 2*l ≤ 2*X.card+ F.card + v := by omega
  have h₄ : (2:ℝ)*l ≤ 2*(X.card:ℝ) + F.card + v := by exact_mod_cast h₃
  linarith only [h₄]

private theorem remainder_min {G : SimpleGraph V} {k j : ℕ}
    (hk : domMin G k) (P : Finset V)
    (hI : (by classical exact IsLeast {m : ℕ | ∃ C : Finset V,
      C.card = m ∧ covers G C (univ \ P.biUnion (nb G))} j)) :
    (k : ℝ) ≤ (P.card : ℝ) + j := by
  classical
  obtain ⟨C,hC,hcov⟩ := hI.1
  have hc : covers G (P ∪ C) univ := by
    intro g _
    by_cases hg : g ∈ P.biUnion (nb G)
    · obtain ⟨i,hi,hgi⟩ := mem_biUnion.mp hg
      exact ⟨i,mem_union_left _ hi,near_symm (mem_nb.mp hgi)⟩
    · obtain ⟨i,hi,hgi⟩ := hcov g (mem_sdiff.mpr ⟨mem_univ _,hg⟩)
      exact ⟨i,mem_union_right _ hi,hgi⟩
  rw [← hC]
  exact_mod_cast (hk.2 ⟨_,rfl,hc⟩).trans (card_union_le P C)

private theorem partition_budget {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {k l v : ℕ} (hD : placement G H D)
    (hk : domMin G k) (hl : domMin H l) (hv : packMax H v) (P : Finset V) :
    (by classical exact (∑ i ∈ P, ((row D i).card : ℝ)) +
      2 * (∑ i ∈ P.biUnion (nb G), ((row D i).card : ℝ)) -
      (P.card : ℝ) * (2 * (l : ℝ) - v) ≤
      3 * (D.card : ℝ) - (k : ℝ) * (2 * (l : ℝ) - v)) := by
  classical
  let Z := univ \ P.biUnion (nb G)
  let y (g : V) := ((row D g).card : ℝ)
  obtain ⟨I,part,hI,hpart,hsub,hdis⟩ := cover_partition G Z
  let X (i : V) := (part i).biUnion (row D)
  let F (i : V) := univ \ (X i).biUnion (nb H)
  have hX : ∑ i ∈ I, ((X i).card : ℝ) ≤ ∑ g ∈ Z, y g := by
    rw [← hpart, sum_biUnion hdis]
    refine sum_le_sum fun i _ => ?_
    dsimp only [X,y]
    exact_mod_cast (card_biUnion_le (s := part i) (t := row D))
  have hF : ∑ i ∈ I, ((F i).card : ℝ) ≤ (D.card : ℝ) - ∑ i ∈ P, y i := by
    rw [← ledger_both I F, ← row_inter D P, ← show
      (∑ h : W, ((row (swapped D) h).card : ℝ)) = (D.card : ℝ) by
        rw [row_total]; simp [swapped], ← sum_sub_distrib]
    refine sum_le_sum fun h _ => ?_
    have he : (row (swapped D) h \ P).card + (row (swapped D) h ∩ P).card =
        (row (swapped D) h).card := card_sdiff_add_card_inter _ _
    have hm := miss_cover hD P hpart hsub hI h
    have hr : ((I.filter fun i => h ∈ F i).card : ℝ) + (row (swapped D) h ∩ P).card
        ≤ (row (swapped D) h).card := by
      exact_mod_cast (show (I.filter fun i => h ∈ F i).card + (row (swapped D) h ∩ P).card
        ≤ (row (swapped D) h).card by change (I.filter fun i => h ∈ F i).card ≤ _ at hm; omega)
    linarith only [hr]
  have hbig : (I.card : ℝ) * (2 * (l : ℝ) - v) ≤
      2 * (∑ i ∈ I, ((X i).card : ℝ)) + ∑ i ∈ I, ((F i).card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, sum_add_distrib, mul_sum] using
      (sum_le_sum fun i (_ : i ∈ I) => block_pair hl hv (X i))
  have hmin := remainder_min hk P hI
  have hvle : (v : ℝ) ≤ l := by exact_mod_cast pack_le_dom hl hv
  have hmul := mul_le_mul_of_nonneg_right hmin (show 0 ≤ 2 * (l : ℝ) - v by
    linarith only [hvle, Nat.cast_nonneg (α := ℝ) l])
  have hsplit : (∑ g ∈ Z, y g) + ∑ g ∈ P.biUnion (nb G), y g = (D.card : ℝ) :=
    (sum_sdiff (subset_univ _) : _).trans (row_total D)
  dsimp only [y] at hsplit hX hF
  linarith only [hX,hF,hbig,hmul,hsplit]

private noncomputable def excess (G : SimpleGraph V) (D : Finset (V × W)) (l : ℕ)
    (g : V) : ℝ := ∑ i ∈ nb G g, ((row D i).card : ℝ) - (l : ℝ)

private noncomputable def slack (G : SimpleGraph V) (D : Finset (V × W)) (l v : ℕ)
    (g : V) : ℝ := 2 * excess G D l g + (row D g).card - (l : ℝ) + (v : ℝ)

private theorem row_nonneg {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {l v : ℕ} (hD : placement G H D)
    (hl : domMin H l) (hv : packMax H v) (g : V) :
    0 ≤ excess G D l g ∧
      0 ≤ excess G D l g + (row D g).card - (l : ℝ) + (v : ℝ) := by
  classical
  let T := row D g
  let F := univ \ T.biUnion (nb H)
  let N := (nb G g).erase g
  have hgg : g ∈ nb G g := mem_nb.mpr (Or.inl rfl)
  have hF : F ⊆ N.biUnion (row D) := by
    intro h hh
    obtain ⟨⟨i,j⟩,hij,hr⟩ := hD (g,h)
    rcases product_near.mp hr with ⟨hig,hjh⟩ | ⟨hjh,hig⟩
    · subst j
      rcases hig with he | ha
      · subst i
        exact ((mem_sdiff.mp hh).2 (mem_biUnion.mpr
          ⟨h, mem_filter.mpr ⟨mem_univ _,hij⟩, mem_nb.mpr (Or.inl rfl)⟩)).elim
      · exact mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨ha.ne,mem_nb.mpr (Or.inr ha)⟩,
          mem_filter.mpr ⟨mem_univ _,hij⟩⟩
    · subst i
      exact ((mem_sdiff.mp hh).2 (mem_biUnion.mpr
        ⟨j, mem_filter.mpr ⟨mem_univ _,hij⟩, mem_nb.mpr (near_symm hjh)⟩)).elim
  have hcover : covers H (T ∪ F) univ := by
    intro h _
    by_cases hh : h ∈ T.biUnion (nb H)
    · obtain ⟨j,hj,hjh⟩ := mem_biUnion.mp hh
      exact ⟨j,mem_union_left _ hj,near_symm (mem_nb.mp hjh)⟩
    · exact ⟨h,mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hh⟩),Or.inl rfl⟩
  have hmin : (l : ℝ) ≤ (T.card : ℝ) + F.card := by
    exact_mod_cast (hl.2 ⟨_,rfl,hcover⟩).trans (card_union_le T F)
  have hbound : (F.card : ℝ) ≤ ∑ i ∈ N, ((row D i).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (card_le_card hF).trans card_biUnion_le
  have hsplit : (∑ i ∈ N, ((row D i).card : ℝ)) + (T.card : ℝ) =
      ∑ i ∈ nb G g, ((row D i).card : ℝ) :=
    sum_erase_add _ _ hgg
  have hp : 2 * (l : ℝ) - (v : ℝ) ≤ 2 * (T.card : ℝ) + (F.card : ℝ) :=
    block_pair hl hv T
  change 0 ≤ (∑ i ∈ nb G g, ((row D i).card : ℝ)) - (l : ℝ) ∧
    0 ≤ (∑ i ∈ nb G g, ((row D i).card : ℝ)) - (l : ℝ) + T.card - (l : ℝ) + v
  constructor <;> linarith only [hmin,hbound,hsplit,hp]

private theorem packing_slack {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {k l v : ℕ} (hD : placement G H D)
    (hk : domMin G k) (hl : domMin H l) (hv : packMax H v) (P : Finset V)
    (hP : packing G P) :
    (∑ g ∈ P, slack G D l v g) ≤
      3 * (D.card : ℝ) - (k : ℝ) * (2 * (l : ℝ) - v) - (l : ℝ) * P.card := by
  classical
  have hp : (P : Set V).PairwiseDisjoint (nb G) := hP
  have h := partition_budget hD hk hl hv P
  rw [sum_biUnion hp] at h
  simp only [slack, excess, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul]
  linarith only [h]

private theorem off_center_mass {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {k l v : ℕ} (hD : placement G H D)
    (hk : domMin G k) (hl : domMin H l) (hv : packMax H v) (P : Finset V)
    (hP : packing G P) :
    (by classical exact (∑ g ∈ univ \ P, ((row D g).card : ℝ)) ≤
      (D.card : ℝ) + (3 * (D.card : ℝ) - (k : ℝ) * (2 * (l : ℝ) - v)) -
        (P.card : ℝ) * (2 * (l : ℝ) - v)) := by
  classical
  have hpoint (g : V) :
      (l : ℝ) - (v : ℝ) ≤ (row D g).card + slack G D l v g := by
    obtain ⟨he,hj⟩ := row_nonneg hD hl hv g
    dsimp only [slack]
    linarith only [he,hj]
  have hlow := sum_le_sum (s := P) (fun g _ => hpoint g)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hlow
  have hsplit : (∑ g ∈ univ \ P, ((row D g).card : ℝ)) +
      (∑ g ∈ P, ((row D g).card : ℝ)) = D.card :=
    (sum_sdiff (subset_univ P)).trans (row_total D)
  have hb := packing_slack hD hk hl hv P hP
  linarith only [hlow,hsplit,hb]

private theorem weighted_charge {f y S : V → ℝ} {c s Δ : ℝ} (A : Finset V)
    (hc : 0 ≤ c) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ Δ)
    (hy : ∀ g, 0 ≤ y g) (hS : ∀ g, 0 ≤ S g)
    (hlocal : ∀ g, s ≤ S g + c * y g) :
    s * (∑ g ∈ A, f g) ≤ (∑ g : V, f g * S g) + c * (∑ g ∈ A, y g) * Δ := by
  classical
  have hsum : s * (∑ g ∈ A, f g) ≤
      (∑ g ∈ A, f g * S g) + c * (∑ g ∈ A, y g) * Δ := by
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    calc
      s * f g ≤ (S g + c * y g) * f g := mul_le_mul_of_nonneg_right (hlocal g) (hf g).1
      _ = f g * S g + (c * y g) * f g := by ring1
      _ ≤ f g * S g + (c * y g) * Δ :=
        by exact add_le_add_right (mul_le_mul_of_nonneg_left (hf g).2 (mul_nonneg hc (hy g))) _
  have hmono := sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (f := fun g => f g * S g) (fun g _ _ => mul_nonneg (hf g).1 (hS g))
  linarith only [hsum,hmono]

end TruncatedIncidenceProof

-- Elaborate the frozen statement verbatim as a proposition. The public
-- declaration unfolds this definition at buildoration time, retaining its type.
open TruncatedIncidenceProof in
theorem Conjectures.Vizing.TruncatedIncidenceChargeInequalities : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)),
    (∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) →
    let NG := fun g : V => Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)
    let NH := fun h : W => Finset.univ.filter (fun y : W => y = h ∨ H.Adj y h)
    let covG := fun (S T : Finset V) => ∀ x ∈ T, ∃ g ∈ S, g = x ∨ G.Adj g x
    let covH := fun (S T : Finset W) => ∀ y ∈ T, ∃ h ∈ S, h = y ∨ H.Adj h y
    let packG := fun P : Finset V => ∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (NG g) (NG x)
    let packH := fun Q : Finset W => ∀ h ∈ Q, ∀ y ∈ Q, h ≠ y → Disjoint (NH h) (NH y)
    ∀ (k l u v : ℕ),
    IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covG S Finset.univ} k →
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Finset.univ} l →
    IsGreatest {m : ℕ | ∃ S : Finset V, S.card = m ∧ packG S} u →
    IsGreatest {m : ℕ | ∃ S : Finset W, S.card = m ∧ packH S} v →
    let n := (k : ℝ) * (l : ℝ)
    let M := (D.card : ℝ)
    let d := M / n
    let p := (u : ℝ) / (k : ℝ)
    let q := (v : ℝ) / (l : ℝ)
    let t := 3 * d - 2
    let A := fun h : W => Finset.univ.filter (fun g : V => (g,h) ∈ D)
    let T := fun g : V => Finset.univ.filter (fun h : W => (g,h) ∈ D)
    let x := fun h : W => ((A h).card : ℝ)
    let y := fun g : V => ((T g).card : ℝ)
    let U := fun h : W => Finset.univ \ (A h).biUnion NG
    let E := fun h : W => (∑ j ∈ NH h, x j) - (k : ℝ)
    let J := fun h : W => E h + x h - (k : ℝ) + (u : ℝ)
    let Est := fun g : V => (∑ i ∈ NG g, y i) - (l : ℝ)
    let Sst := fun g : V => 2 * Est g + y g - (l : ℝ) + (v : ℝ)
    ∀ Q : Finset W,
    let B := Q.biUnion NH \ Q
    let Z := Finset.univ \ Q.biUnion NH
    ∀ (I : Finset W) (π : W → Finset W),
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Z} I.card →
    I.biUnion π = Z → (∀ i ∈ I, π i ⊆ NH i) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (π i) (π j)) →
    let Δ := (Q.card : ℝ) + (I.card : ℝ) - (l : ℝ)
    let X := fun i : W => (π i).biUnion A
    let F := fun i : W => Finset.univ \ (X i).biUnion NG
    let m := fun g : V => ((I.filter (fun i => g ∈ F i)).card : ℝ)
    let c := fun g : V => ((I.filter (fun i => g ∈ X i)).card : ℝ)
    let a := fun g : V => ((T g ∩ Q).card : ℝ)
    let b := fun g : V => ((T g ∩ B).card : ℝ)
    let z := fun g : V => ((T g ∩ Z).card : ℝ)
    let K := fun g : V => y g - a g - m g
    let L := fun g : V => z g - c g
    packH Q → Q.card = v →
    ∀ P : Finset V, packG P → P.card = u →
    let B' := P.biUnion NG \ P
    let Z' := Finset.univ \ P.biUnion NG
    ∀ R : W → Finset V,
    (∀ h ∈ Q, R h ⊆ U h ∧ packG (R h) ∧
      (∀ g ∈ R h, (∀ g' : V, G.Adj g g' → Disjoint (T g') (NH h)) ∧ covH (T g) (NH h))) →
    let f := fun g : V => ((Q.filter (fun h => g ∈ R h)).card : ℝ)
    let f₀ := fun g : V => min (f g) Δ
    let z₀ := ∑ h ∈ Q, ((u : ℝ) - ((R h).card : ℝ))
    let j₀ := ∑ g : V, f₀ g * Sst g
    (∑ g : V, f g * Sst g) ≤ (l : ℝ) * z₀ + (v : ℝ)*n*(t+q-p) ∧
    ∀ c s : ℝ, 0 ≤ c → 0 ≤ s →
      (∀ g, s*(l : ℝ) ≤ Sst g + c*y g) →
      s*(l : ℝ)*(∑ g : V, f₀ g) ≤ j₀ + c*M*Δ ∧
      s*(l : ℝ)*(∑ g ∈ (Finset.univ \ P), f₀ g) ≤
        j₀ + c*n*(d+t+q-p*(2-q))*Δ) := by
  classical
  intro V W _ _ _ _ G H D hD NG NH covG covH packG packH k l u v hk hl hu hv
    n M d p q t A T x y U E J Est Sst Q B Z I π hI _ _ _
    Δ X F m c a b z K L hQ hQcard P hP hPcard B' Z' R hR f f₀ z₀ j₀
  have hn : (0 : ℝ) < n := mul_pos (by exact_mod_cast dom_pos hk) (by exact_mod_cast dom_pos hl)
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast dom_pos hk
  have hl₀ : (0 : ℝ) < l := by exact_mod_cast dom_pos hl
  have hd : d * n = M := div_mul_cancel₀ _ hn.ne'
  have hp : p * (k : ℝ) = u := div_mul_cancel₀ _ hk₀.ne'
  have hq : q * (l : ℝ) = v := div_mul_cancel₀ _ hl₀.ne'
  let budget := 3 * M - (k : ℝ) * (2 * (l : ℝ) - (v : ℝ))
  have hn₁ : n * (t + q - p) = budget - (l : ℝ) * (u : ℝ) := by
    change n * (3 * d - 2 + q - p) =
      3 * M - (k : ℝ) * (2 * (l : ℝ) - (v : ℝ)) - (l : ℝ) * (u : ℝ)
    rw [← hd, ← hp, ← hq]
    dsimp only [n]
    ring1
  have hn₂ : n * (d + t + q - p * (2 - q)) =
      M + budget - (u : ℝ) * (2 * (l : ℝ) - (v : ℝ)) := by
    change n * (d + (3 * d - 2) + q - p * (2 - q)) =
      M + (3 * M - (k : ℝ) * (2 * (l : ℝ) - (v : ℝ))) -
        (u : ℝ) * (2 * (l : ℝ) - (v : ℝ))
    rw [← hd, ← hp, ← hq]
    dsimp only [n]
    ring1
  have hS : ∀ g, 0 ≤ Sst g := by
    intro g
    obtain ⟨he,hj⟩ := row_nonneg hD hl hv g
    change 0 ≤ slack G D l v g
    dsimp only [slack]
    linarith only [he,hj]
  have hΔ : 0 ≤ Δ := by
    have hlI : (l : ℝ) ≤ (Q.card : ℝ) + I.card := remainder_min hl Q hI
    exact sub_nonneg.mpr hlI
  have hmass : (∑ g ∈ univ \ P, y g) ≤ n * (d + t + q - p * (2 - q)) := by
    rw [hn₂]
    have h := off_center_mass hD hk hl hv P hP
    rw [hPcard] at h
    exact h
  constructor
  · have hpoint (h : W) (hh : h ∈ Q) :
        (∑ g ∈ R h, Sst g) ≤
          (l : ℝ) * ((u : ℝ) - ((R h).card : ℝ)) + n * (t + q - p) := by
      rw [hn₁]
      have hbound := packing_slack hD hk hl hv (R h) (hR h hh).2.1
      change (∑ g ∈ R h, Sst g) ≤ budget - (l : ℝ) * (R h).card at hbound
      linarith only [hbound]
    have hsum := sum_le_sum (s := Q) hpoint
    change (∑ h ∈ Q, ∑ g ∈ R h, Sst g) ≤ _ at hsum
    rw [ledger_count Q R Sst] at hsum
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hQcard] at hsum
    change (∑ g : V, f g * Sst g) ≤
      (l : ℝ) * z₀ + n * ((v : ℝ) * (t + q - p)) at hsum
    simpa only [mul_left_comm, mul_assoc] using hsum
  · intro c s hc _ hlocal
    have hf (g : V) : 0 ≤ f₀ g ∧ f₀ g ≤ Δ :=
      ⟨le_min (Nat.cast_nonneg _) hΔ, min_le_right _ _⟩
    have hy (g : V) : 0 ≤ y g := Nat.cast_nonneg _
    have htotal : (∑ g : V, y g) = M := row_total D
    constructor
    · have h := weighted_charge (V := V) univ hc hf hy hS hlocal
      rwa [htotal] at h
    · refine (weighted_charge (univ \ P) hc hf hy hS hlocal).trans ?_
      have h := add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmass hc) hΔ) j₀
      simpa only [mul_assoc] using h
