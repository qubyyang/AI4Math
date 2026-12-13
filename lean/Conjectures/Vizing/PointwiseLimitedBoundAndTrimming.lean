import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring.RingNF

open Finset

namespace Conjectures.Vizing
namespace PointwiseProof

-- The reservation construction follows the companion ReservationAndExactDensitySlice proof.

variable {V W : Type} [Fintype V] [Fintype W]

private def near (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

omit [Fintype V] in
private theorem near_symm {G : SimpleGraph V} {x y : V} (h : near G x y) : near G y x :=
  h.imp Eq.symm SimpleGraph.Adj.symm

private noncomputable def nb (G : SimpleGraph V) (x : V) : Finset V :=
  by
    classical
    exact univ.filter (fun y => near G y x)

private theorem mem_nb {G : SimpleGraph V} {x y : V} : y ∈ nb G x ↔ near G y x := by
  classical
  simp [nb]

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

private theorem independent_cover (H : SimpleGraph W) (T : Finset W) :
    ∃ I ⊆ T, (∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y) ∧ covers H I T := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ht : T.Nonempty
    · obtain ⟨x,hx⟩ := ht
      let U := T \ nb H x
      have hxU : x ∉ U := fun h => (mem_sdiff.mp h).2 (mem_nb.mpr (Or.inl rfl))
      have hU : U ⊂ T := ⟨sdiff_subset, fun h => hxU (h hx)⟩
      obtain ⟨I,hI,hi,hc⟩ := ih U hU
      refine ⟨insert x I, insert_subset hx (hI.trans sdiff_subset), ?_, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl|ha
        · rcases mem_insert.mp hb with rfl|hb
          · exact H.irrefl hab
          · exact (mem_sdiff.mp (hI hb)).2 (mem_nb.mpr (Or.inr hab.symm))
        · rcases mem_insert.mp hb with he|hb
          · subst b
            exact (mem_sdiff.mp (hI ha)).2 (mem_nb.mpr (Or.inr hab))
          · exact hi a ha b hb hab
      · intro y hy
        by_cases hn : y ∈ nb H x
        · exact ⟨x,mem_insert_self _ _,near_symm (mem_nb.mp hn)⟩
        · obtain ⟨b,hb,hby⟩ := hc y (mem_sdiff.mpr ⟨hy,hn⟩)
          exact ⟨b,mem_insert_of_mem hb,hby⟩
    · rw [not_nonempty_iff_eq_empty.mp ht]
      exact ⟨∅,Subset.rfl,by simp,by simp [covers]⟩

private theorem reserve_one {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
    (hD : placement G H D) (g : V) :
    (by
      classical
      exact ∃ R : Finset (V × W), R ⊆ D ∧ (∀ z ∈ R, z.1 ∈ nb G g) ∧
        covers H (R.image Prod.snd) univ ∧
        ∀ h : W, ∃ a : V, ∀ z ∈ R, ∀ x : V,
          near (G.boxProd H) z (x,h) → near G a x) := by
  classical
  let A := D.filter (fun z => z.1 = g)
  let T := univ.filter (fun y : W => ¬ ∃ b ∈ A.image Prod.snd, near H b y)
  obtain ⟨I,hI,hind,hcov⟩ := independent_cover H T
  have miss (y : W) (hy : y ∈ I) : ¬ ∃ b ∈ A.image Prod.snd, near H b y :=
    (mem_filter.mp (hI hy)).2
  have shell (y : W) : ∃ a : V, y ∈ I → (a,y) ∈ D ∧ near G a g := by
    by_cases hy : y ∈ I
    · obtain ⟨⟨a,b⟩,hab,hrel⟩ := hD (g,y)
      rcases product_near.mp hrel with ⟨hag,rfl⟩|⟨hby,rfl⟩
      · exact ⟨a, fun _ => ⟨hab,hag⟩⟩
      · exact (miss y hy ⟨b,mem_image.mpr ⟨(_,b),mem_filter.mpr ⟨hab,rfl⟩,rfl⟩,hby⟩).elim
    · exact ⟨g,fun hy' => (hy hy').elim⟩
  choose f hf using shell
  let B := I.image (fun y => (f y,y))
  let R := A ∪ B
  have inA {z : V × W} (hz : z ∈ A) : z ∈ D ∧ z.1 = g := mem_filter.mp hz
  have inB {z : V × W} (hz : z ∈ B) : ∃ y ∈ I, (f y,y) = z := mem_image.mp hz
  have subA : A ⊆ R := subset_union_left
  have subB : B ⊆ R := subset_union_right
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases mem_union.mp hz with ha|hb
    · exact (inA ha).1
    · obtain ⟨y,hy,rfl⟩ := inB hb
      exact (hf y hy).1
  · intro z hz
    rcases mem_union.mp hz with ha|hb
    · exact mem_nb.mpr (Or.inl (inA ha).2)
    · obtain ⟨y,hy,rfl⟩ := inB hb
      exact mem_nb.mpr (hf y hy).2
  · intro y _
    by_cases hy : y ∈ T
    · obtain ⟨b,hb,hby⟩ := hcov y hy
      exact ⟨b,mem_image.mpr ⟨(f b,b),subB (mem_image.mpr ⟨b,hb,rfl⟩),rfl⟩,hby⟩
    · have he : ∃ b ∈ A.image Prod.snd, near H b y := by
        by_contra hn
        exact hy (mem_filter.mpr ⟨mem_univ _,hn⟩)
      obtain ⟨b,hb,hby⟩ := he
      exact ⟨b,image_subset_image subA hb,hby⟩
  · intro h
    by_cases hh : h ∈ I
    · refine ⟨f h,?_⟩
      rintro ⟨a,b⟩ hz x hr
      rcases mem_union.mp hz with ha|hb
      · have hag := (inA ha).2
        change a = g at hag
        subst a
        have hbh : near H b h := by
          rcases product_near.mp hr with ⟨_,e⟩|⟨e,_⟩
          · exact Or.inl e
          · exact e
        exact (miss h hh ⟨b,mem_image.mpr ⟨_,ha,rfl⟩,hbh⟩).elim
      · obtain ⟨y,hy,he⟩ := inB hb
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        rcases product_near.mp hr with ⟨rel,e⟩|⟨e,rfl⟩
        · exact e ▸ rel
        · rcases e with e|e
          · rw [e]
            exact Or.inl rfl
          · exact (hind _ hy _ hh e).elim
    · refine ⟨g,?_⟩
      rintro ⟨a,b⟩ hz x hr
      rcases mem_union.mp hz with ha|hb
      · have hag := (inA ha).2
        change a = g at hag
        subst a
        rcases product_near.mp hr with ⟨rel,_⟩|⟨_,e⟩
        · exact rel
        · exact Or.inl e
      · obtain ⟨y,hy,he⟩ := inB hb
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        rcases product_near.mp hr with ⟨_,e⟩|⟨_,rfl⟩
        · exact (hh (e ▸ hy)).elim
        · exact hf y hy |>.2 |> near_symm

private theorem reservations {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
    {k l u : ℕ} (hD : placement G H D) (hk : domMin G k) (hl : domMin H l)
    {P : Finset V} (hP : packing G P) (hp : P.card = u) :
    (by classical exact ∃ F : Finset (V × W), F ⊆ D ∧ u*l + F.card ≤ D.card ∧
      ∀ h : W, k ≤ u + (F.filter (fun z => z.2 ∈ nb H h)).card) := by
  classical
  choose R hRsub hRblock hRcov hRreplace using fun g : V => reserve_one hD g
  let U := P.biUnion R
  let F := D \ U
  have hU : U ⊆ D := biUnion_subset.mpr fun g _ => hRsub g
  have hdis : Set.PairwiseDisjoint (↑P : Set V) R := by
    intro g hg a ha hne
    exact disjoint_left.mpr fun z hz hw =>
      disjoint_left.mp (hP g hg a ha hne) (hRblock g z hz) (hRblock a z hw)
  have hcard : u*l ≤ U.card := by
    rw [card_biUnion hdis]
    calc
      u * l = ∑ _g ∈ P, l := by simp [hp]
      _ ≤ ∑ g ∈ P, (R g).card :=
        sum_le_sum fun g _ => (hl.2 ⟨_,rfl,hRcov g⟩).trans card_image_le
  refine ⟨F,sdiff_subset,by
    change u*l + (D \ U).card ≤ D.card
    have := card_sdiff_add_card_eq_card hU
    omega,?_⟩
  intro h
  choose f hf using fun g : V => hRreplace g h
  let B := F.filter (fun z => z.2 ∈ nb H h)
  have hc : covers G (P.image f ∪ B.image Prod.fst) univ := by
    intro x _
    obtain ⟨⟨a,b⟩,hab,hr⟩ := hD (x,h)
    by_cases hmem : (a,b) ∈ U
    · obtain ⟨g,hg,hz⟩ := mem_biUnion.mp hmem
      exact ⟨f g,mem_union_left _ (mem_image_of_mem f hg),hf g (a,b) hz x hr⟩
    · have hb : (a,b) ∈ B := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hab,hmem⟩,mem_nb.mpr (by
        rcases product_near.mp hr with ⟨_,he⟩|⟨he,_⟩
        · exact Or.inl he
        · exact he)⟩
      refine ⟨a,mem_union_right _ (mem_image_of_mem Prod.fst hb),?_⟩
      rcases product_near.mp hr with ⟨ha,_⟩|⟨_,ha⟩
      · exact ha
      · exact Or.inl ha
  have h₁ := hk.2 ⟨_,rfl,hc⟩
  have h₂ := card_union_le (P.image f) (B.image Prod.fst)
  have h₃ : (P.image f).card ≤ u := hp ▸ card_image_le
  have h₄ : (B.image Prod.fst).card ≤ B.card := card_image_le
  change k ≤ u + B.card
  omega

omit [Fintype V] in
private theorem limited_count {H : SimpleGraph W} {F : Finset (V × W)} {S : Finset W}
    {i j : ℕ} (hS : (by classical exact ∀ h : W, (S ∩ nb H h).card ≤ i))
    (hF : (by classical exact ∀ h : W, j ≤ (F.filter (fun z => z.2 ∈ nb H h)).card)) :
    S.card*j ≤ i*F.card := by
  classical
  calc
    S.card*j = ∑ _h ∈ S, j := by simp
    _ ≤ ∑ h ∈ S, (F.filter (fun z => z.2 ∈ nb H h)).card :=
      sum_le_sum (fun h _ => hF h)
    _ = ∑ z ∈ F, (S ∩ nb H z.2).card := by
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [show S ∩ nb H z.2 = S.filter (fun h => z.2 ∈ nb H h) by
        ext h
        simp only [mem_inter, mem_filter, mem_nb]
        exact and_congr_right (fun _ => ⟨near_symm,near_symm⟩), card_filter]
    _ ≤ ∑ _z ∈ F, i := sum_le_sum fun z _ => hS z.2
    _ = i*F.card := by simp [Nat.mul_comm]

private def limited (H : SimpleGraph W) (j : ℕ) (S : Finset W) : Prop :=
  by
    classical
    exact ∀ h : W, (S ∩ nb H h).card ≤ j

private theorem limited_packing {H : SimpleGraph W} {S : Finset W}
    (hS : limited H 1 S) : packing H S := by
  classical
  intro a ha b hb hab
  apply disjoint_left.mpr
  intro h hha hhb
  apply hab
  exact card_le_one.mp (hS h) a
    (mem_inter.mpr ⟨ha, mem_nb.mpr (near_symm (mem_nb.mp hha))⟩) b
    (mem_inter.mpr ⟨hb, mem_nb.mpr (near_symm (mem_nb.mp hhb))⟩)

private theorem reserved_limit {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {k l u : ℕ} (hk : domMin G k) (hl : domMin H l)
    (hu : packMax G u) (hD : placement G H D) (hku : (u : ℝ) < k) :
    ∀ j S, limited H j S →
      (S.card : ℝ) ≤ (j : ℝ) *
        (((D.card : ℝ) - (u : ℝ) * l) / ((k : ℝ) - u)) := by
  classical
  obtain ⟨P, hp, hP⟩ := hu.1
  obtain ⟨F, _, hFcard, hF⟩ := reservations hD hk hl hP hp
  intro j S hS
  have hcount := limited_count hS (fun h => Nat.sub_le_of_le_add (by
    have := hF h
    omega) : ∀ h : W, k - u ≤ (F.filter (fun z => z.2 ∈ nb H h)).card)
  have hku' : u ≤ k := by exact_mod_cast hku.le
  have hcount' : (S.card : ℝ) * ((k : ℝ) - u) ≤ (j : ℝ) * F.card := by
    rw [← Nat.cast_sub hku']
    exact_mod_cast hcount
  have hbalance : (u : ℝ) * l + F.card ≤ D.card := by exact_mod_cast hFcard
  rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hku)]
  exact hcount'.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j))

private theorem cover_stage (H : SimpleGraph W) (c : ℕ) (S : Finset W) :
    (by
      classical
      exact ∃ C R : Finset W, R ⊆ S ∧ covers H C (S \ R) ∧
        limited H c R ∧ (c + 1) * C.card + R.card ≤ S.card) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : limited H c S
    · exact ⟨∅, S, Subset.rfl, by simp [covers], hs, by simp⟩
    obtain ⟨h, hh⟩ : ∃ h : W, c < (S ∩ nb H h).card := by
      simpa only [limited, not_forall, not_le] using hs
    obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq (n := c + 1) hh
    have hBS : B ⊆ S := fun _ hb => (mem_inter.mp (hB hb)).1
    have hBN : B ⊆ nb H h := fun _ hb => (mem_inter.mp (hB hb)).2
    have hsmall : S \ B ⊂ S := by
      obtain ⟨b, hb⟩ := card_pos.mp (show 0 < B.card by omega)
      exact ⟨sdiff_subset, fun hsub => (mem_sdiff.mp (hsub (hBS hb))).2 hb⟩
    obtain ⟨C,R,hR,hC,hLim,hCost⟩ := ih (S \ B) hsmall
    refine ⟨insert h C, R, hR.trans sdiff_subset, ?_, hLim, ?_⟩
    · intro x hx
      obtain ⟨hxs, hxr⟩ := mem_sdiff.mp hx
      by_cases hb : x ∈ B
      · exact ⟨h, mem_insert_self _ _, near_symm (mem_nb.mp (hBN hb))⟩
      · obtain ⟨a,ha,hax⟩ := hC x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxs,hb⟩,hxr⟩)
        exact ⟨a, mem_insert_of_mem ha, hax⟩
    · have hins := Nat.mul_le_mul_left (c + 1) (card_insert_le h C)
      rw [Nat.mul_succ] at hins
      have hsplit := card_sdiff_add_card_eq_card hBS
      omega

private noncomputable def charge (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | c + 1 => charge b c + b (c + 1) / (((c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ))

private theorem descending_cover (H : SimpleGraph W) (b : ℕ → ℝ) (c : ℕ)
    (hcap : ∀ j, 1 ≤ j → j ≤ c → ∀ S, limited H j S → (S.card : ℝ) ≤ b j)
    (S : Finset W) :
    ∃ C : Finset W, covers H C S ∧
      (C.card : ℝ) ≤ (S.card : ℝ) / (c + 1 : ℕ) + charge b c := by
  classical
  induction c generalizing S with
  | zero =>
    exact ⟨S, fun x hx => ⟨x,hx,Or.inl rfl⟩, by simp [charge]⟩
  | succ c ih =>
    obtain ⟨A,R,_,hA,hR,hCost⟩ := cover_stage H (c + 1) S
    obtain ⟨B,hB,hBcost⟩ := ih
      (fun j hj hjc => hcap j hj (Nat.le_succ_of_le hjc)) R
    refine ⟨A ∪ B, ?_, ?_⟩
    · intro x hx
      by_cases hr : x ∈ R
      · obtain ⟨a,ha,hax⟩ := hB x hr
        exact ⟨a,mem_union_right _ ha,hax⟩
      · obtain ⟨a,ha,hax⟩ := hA x (mem_sdiff.mpr ⟨hx,hr⟩)
        exact ⟨a,mem_union_left _ ha,hax⟩
    · have hSum : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + B.card := by
        exact_mod_cast card_union_le A B
      have hStage : (A.card : ℝ) + (R.card : ℝ) / (c + 2 : ℕ) ≤
          (S.card : ℝ) / (c + 2 : ℕ) := by
        have hh : 0 < ((c + 2 : ℕ) : ℝ) := by positivity
        apply (le_div_iff₀ hh).2
        rw [add_mul, div_mul_cancel₀ _ hh.ne']
        exact_mod_cast (show A.card * (c + 2) + R.card ≤ S.card by
          simpa only [Nat.mul_comm A.card] using hCost)
      have hcapR := hcap (c + 1) (by omega) (by omega) R hR
      have hdiv := div_le_div_of_nonneg_right hcapR
        (show 0 ≤ ((c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ) by positivity)
      have htel : (R.card : ℝ) / (c + 1 : ℕ) =
          (R.card : ℝ) / (c + 2 : ℕ) +
            (R.card : ℝ) / (((c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [htel] at hBcost
      change ((A ∪ B).card : ℝ) ≤ (S.card : ℝ) / (c + 2 : ℕ) +
        (charge b c + b (c + 1) / (((c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ)))
      linarith

private noncomputable def row (D : Finset (V × W)) (g : V) : Finset W :=
  by
    classical
    exact univ.filter (fun h => (g,h) ∈ D)

omit [Fintype V] in
private theorem row_card (D : Finset (V × W)) (g : V) :
    (by classical exact (row D g).card = (D.filter (fun z => z.1 = g)).card) := by
  classical
  have he : (row D g).image (fun h => (g,h)) = D.filter (fun z => z.1 = g) := by
    ext z
    rcases z with ⟨a,b⟩
    simp only [mem_image, row, mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h,hh,rfl,rfl⟩
      exact ⟨hh,rfl⟩
    · rintro ⟨hh,rfl⟩
      exact ⟨b,hh,rfl,rfl⟩
  rw [← he, card_image_of_injective]
  exact fun _ _ h => congrArg Prod.snd h

private theorem row_bound {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
    (hD : placement G H D) {l : ℕ} (hl : domMin H l) (g : V) (b : ℕ → ℝ) (c : ℕ)
    (hcap : ∀ j, 1 ≤ j → j ≤ c → ∀ S, limited H j S → (S.card : ℝ) ≤ b j) :
    (c : ℝ) * l - ((c + 1 : ℕ) : ℝ) * charge b c ≤
      (∑ i ∈ nb G g, ((row D i).card : ℝ)) - l + (c : ℝ) * (row D g).card := by
  classical
  let T := row D g
  let S := univ \ T.biUnion (nb H)
  let Z := D.filter (fun z => z.1 ∈ nb G g)
  let A := D.filter (fun z => z.1 = g)
  have hAZ : A ⊆ Z := by
    intro z hz
    obtain ⟨hd,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hd,mem_nb.mpr (Or.inl he)⟩
  have hS : S ⊆ (Z \ A).image Prod.snd := by
    intro h hh
    have hn := (mem_sdiff.mp hh).2
    obtain ⟨⟨a,j⟩,hd,hr⟩ := hD (g,h)
    rcases product_near.mp hr with ⟨ha,hjh⟩|⟨hj,rfl⟩
    · subst j
      have he : a ≠ g := by
        rintro rfl
        exact hn (mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,hd⟩,mem_nb.mpr (Or.inl rfl)⟩)
      exact mem_image.mpr ⟨(a,h),mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨hd,mem_nb.mpr ha⟩,fun hm => he (mem_filter.mp hm).2⟩,rfl⟩
    · exact (hn (mem_biUnion.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,hd⟩,mem_nb.mpr (near_symm hj)⟩)).elim
  have hScard := (card_le_card hS).trans card_image_le
  have hsplit := card_sdiff_add_card_eq_card hAZ
  have hZA : Z.card = ∑ i ∈ nb G g, (row D i).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := Z) (t := nb G g)
      (fun z hz => (mem_filter.mp hz).2)]
    apply sum_congr rfl
    intro i hi
    rw [row_card]
    congr 1
    ext z
    simp only [Z, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hi⟩,h.2⟩⟩
  have hRow : (S.card : ℝ) + T.card ≤ ∑ i ∈ nb G g, ((row D i).card : ℝ) := by
    have h : S.card + T.card ≤ ∑ i ∈ nb G g, (row D i).card := by
      rw [← hZA]
      have he : T.card = A.card := row_card D g
      omega
    exact_mod_cast h
  obtain ⟨C,hC,hCost⟩ := descending_cover H b c hcap S
  have hCov : covers H (T ∪ C) univ := by
    intro h _
    by_cases hm : h ∈ T.biUnion (nb H)
    · obtain ⟨j,hj,hjh⟩ := mem_biUnion.mp hm
      exact ⟨j,mem_union_left _ hj,near_symm (mem_nb.mp hjh)⟩
    · obtain ⟨j,hj,hjh⟩ := hC h (mem_sdiff.mpr ⟨mem_univ _,hm⟩)
      exact ⟨j,mem_union_right _ hj,hjh⟩
  have hMin : (l : ℝ) ≤ (T.card : ℝ) + C.card := by
    exact_mod_cast (hl.2 ⟨_,rfl,hCov⟩).trans (card_union_le T C)
  have hFactor : 0 < ((c + 1 : ℕ) : ℝ) := by positivity
  have hMul := mul_le_mul_of_nonneg_right hCost hFactor.le
  rw [add_mul, div_mul_cancel₀ _ hFactor.ne'] at hMul
  have hMinMul := mul_le_mul_of_nonneg_right hMin hFactor.le
  push_cast at hMinMul hMul
  change (c : ℝ) * l - ((c + 1 : ℕ) : ℝ) * charge b c ≤
      (∑ i ∈ nb G g, ((row D i).card : ℝ)) - l + (c : ℝ) * T.card
  push_cast
  linarith only [hRow, hMul, hMinMul]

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
  have hmin : (k : ℝ) ≤ (P.card : ℝ) + I.card := by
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
  have hvle : (v : ℝ) ≤ l := by exact_mod_cast pack_le_dom hl hv
  have hmul := mul_le_mul_of_nonneg_right hmin (show 0 ≤ 2 * (l : ℝ) - v by
    linarith only [hvle, Nat.cast_nonneg (α := ℝ) l])
  have hsplit : (∑ g ∈ Z, y g) + ∑ g ∈ P.biUnion (nb G), y g = (D.card : ℝ) :=
    (sum_sdiff (subset_univ _) : _).trans (row_total D)
  dsimp only [y] at hsplit hX hF
  linarith only [hX,hF,hbig,hmul,hsplit]

private noncomputable def mark (a : V) (R : Finset V) : ℝ := by
  classical exact if a ∈ R then 1 else 0

private structure Sampler (G : SimpleGraph V) (S : Finset V) (θ : ℝ) where
  avg : (Finset V → ℝ) → ℝ
  mono : ∀ {f g}, (∀ R ⊆ S, f R ≤ g R) → avg f ≤ avg g
  const : ∀ r, avg (fun _ => r) = r
  add : ∀ f g, avg (fun R => f R + g R) = avg f + avg g
  scale : ∀ r f, avg (fun R => r * f R) = r * avg f
  one : ∀ a ∈ S, avg (mark a) = θ
  two : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    avg (fun R => mark a R * mark b R) = (by classical exact if G.Adj a b then 2*θ-1 else θ^2)

omit [Fintype V] in
private theorem Sampler.congrAvg {G : SimpleGraph V} {S : Finset V} {θ : ℝ}
    (e : Sampler G S θ) {f g : Finset V → ℝ} (h : ∀ R ⊆ S, f R = g R) :
    e.avg f = e.avg g :=
  le_antisymm (e.mono fun R hR => (h R hR).le) (e.mono fun R hR => (h R hR).ge)

omit [Fintype V] in
private theorem Sampler.sumAvg {G : SimpleGraph V} {S : Finset V} {θ : ℝ}
    (e : Sampler G S θ) {α : Type} (s : Finset α) (f : α → Finset V → ℝ) :
    e.avg (fun R => ∑ a ∈ s, f a R) = ∑ a ∈ s, e.avg (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using e.const 0
  | insert a s h ih =>
    simp only [sum_insert h, e.add, ih]

omit [Fintype V] in
private theorem sampler_empty (G : SimpleGraph V) (θ : ℝ) : Nonempty (Sampler G ∅ θ) :=
  ⟨⟨fun f => f ∅, fun h => h ∅ (empty_subset _), fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ h => (notMem_empty _ h).elim,
    fun _ h => (notMem_empty _ h).elim⟩⟩

omit [Fintype V] in
private theorem sampler_single (G : SimpleGraph V) (a : V) {θ : ℝ} (h₀ : 0 ≤ θ)
    (h₁ : θ ≤ 1) : Nonempty (Sampler G {a} θ) := by
  classical
  refine ⟨⟨fun f => θ * f {a} + (1-θ) * f ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f g h
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ (Subset.refl _)) h₀)
      (mul_le_mul_of_nonneg_left (h _ (empty_subset _)) (sub_nonneg.mpr h₁))
  · intro r
    ring
  · intro f g
    ring
  · intro r f
    ring
  · intro b hb
    rw [mem_singleton.mp hb]
    simp [mark]
  · intro x hx y hy hxy
    exact (hxy ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim

omit [Fintype V] in
private theorem sampler_edge {G : SimpleGraph V} {a b : V} (hab : G.Adj a b)
    {θ : ℝ} (h₀ : 1/2 ≤ θ) (h₁ : θ ≤ 1) : (by classical exact Nonempty (Sampler G {a,b} θ)) := by
  classical
  have hba := hab.ne.symm
  have ha := hab.ne
  refine ⟨⟨fun f => (2*θ-1)*f {a,b} + (1-θ)*f {a} + (1-θ)*f {b},
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f g h
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h _ (Subset.refl _)) (by linarith))
      (mul_le_mul_of_nonneg_left (h _ (singleton_subset_iff.mpr (by simp))) (by linarith)))
      (mul_le_mul_of_nonneg_left (h _ (singleton_subset_iff.mpr (by simp))) (by linarith))
  · intro r
    ring
  · intro f g
    ring
  · intro r f
    ring
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · simp [mark,ha]
      ring
    · obtain rfl := mem_singleton.mp hx
      simp [mark,hba]
      ring
  · intro x hx y hy hxy
    rcases mem_insert.mp hx with ex|hx <;> rcases mem_insert.mp hy with ey|hy
    · exact (hxy (ex.trans ey.symm)).elim
    · rw [ex, mem_singleton.mp hy]
      simp [mark,hab,ha,hba]
    · rw [mem_singleton.mp hx, ey]
      simp [mark,hab.symm,ha,hba]
    · exact (hxy ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim

omit [Fintype V] in
private theorem Sampler.unionAvg {G : SimpleGraph V} {A B : Finset V} {θ : ℝ}
    (ea : Sampler G A θ) (eb : Sampler G B θ) (hd : Disjoint A B)
    (hn : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : (by classical exact Nonempty (Sampler G (A ∪ B) θ)) := by
  classical
  have ha (a : V) (h : a ∈ A) (R T : Finset V) (_ : R ⊆ A) (hT : T ⊆ B) :
      mark a (R ∪ T) = mark a R := by
    have ht : a ∉ T := fun hm => disjoint_left.mp hd h (hT hm)
    simp [mark, ht]
  have hb (b : V) (h : b ∈ B) (R T : Finset V) (hR : R ⊆ A) (_ : T ⊆ B) :
      mark b (R ∪ T) = mark b T := by
    have hr : b ∉ R := fun hm => disjoint_left.mp hd (hR hm) h
    simp [mark, hr]
  refine ⟨⟨fun f => ea.avg (fun R => eb.avg (fun T => f (R ∪ T))), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f g h
    exact ea.mono fun R hR => eb.mono fun T hT => h _ (union_subset
      (hR.trans subset_union_left) (hT.trans subset_union_right))
  · intro r
    simp only [eb.const, ea.const]
  · intro f g
    simp only [eb.add, ea.add]
  · intro r f
    simp only [eb.scale, ea.scale]
  · intro a hm
    rcases mem_union.mp hm with h|h
    · rw [ea.congrAvg (g := mark a) (fun R hR =>
        (eb.congrAvg (fun T hT => ha a h R T hR hT)).trans (eb.const _)), ea.one a h]
    · rw [ea.congrAvg (g := fun _ => θ) (fun R hR =>
        (eb.congrAvg (fun T hT => hb a h R T hR hT)).trans (eb.one a h)), ea.const]
  · intro a ham b hbm hab
    rcases mem_union.mp ham with hA|hA <;> rcases mem_union.mp hbm with hB|hB
    · rw [ea.congrAvg (g := fun R => mark a R * mark b R) (fun R hR =>
        (eb.congrAvg (fun T hT => by simp only [ha a hA R T hR hT, ha b hB R T hR hT])).trans
          (eb.const _)), ea.two a hA b hB hab]
    · rw [ea.congrAvg (g := fun R => θ * mark a R) (fun R hR => by
        rw [eb.congrAvg (g := fun T => mark a R * mark b T) (fun T hT => by
          simp only [ha a hA R T hR hT, hb b hB R T hR hT]), eb.scale, eb.one b hB, mul_comm])]
      rw [ea.scale, ea.one a hA, ite_eq_right (hn a hA b hB), pow_two]
    · rw [ea.congrAvg (g := fun R => θ * mark b R) (fun R hR => by
        rw [eb.congrAvg (g := fun T => mark b R * mark a T) (fun T hT => by
          simp only [hb a hA R T hR hT, ha b hB R T hR hT, mul_comm]), eb.scale, eb.one a hA, mul_comm])]
      rw [ea.scale, ea.one b hB, ite_eq_right (fun e => hn b hB a hA e.symm), pow_two]
    · rw [ea.congrAvg (g := fun _ => if G.Adj a b then 2*θ-1 else θ^2) (fun R hR =>
        (eb.congrAvg (fun T hT => by simp only [hb a hA R T hR hT, hb b hB R T hR hT])).trans
          (eb.two a hA b hB hab)), ea.const]

private theorem sample_exists (G : SimpleGraph V) {θ : ℝ} (h₀ : 1/2 ≤ θ) (h₁ : θ ≤ 1)
    (S : Finset V) (hS : limited G 2 S) : Nonempty (Sampler G S θ) := by
  classical
  induction S using strongInductionOn with
  | _ S ih =>
    by_cases hE : S.Nonempty
    · obtain ⟨a,ha⟩ := hE
      let A := S ∩ nb G a
      let B := S \ A
      have haa : a ∈ A := mem_inter.mpr ⟨ha,mem_nb.mpr (Or.inl rfl)⟩
      have hAs : A ⊆ S := inter_subset_left
      have hBs : B ⊂ S := ⟨sdiff_subset, fun he => (mem_sdiff.mp (he ha)).2 haa⟩
      have hlim : limited G 2 B := fun v => (card_le_card (fun x hx => mem_inter.mpr ⟨hBs.1 (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩)).trans (hS v)
      obtain ⟨eb⟩ := ih B hBs hlim
      have hAb : A ∪ B = S := by
        ext x
        by_cases hx : x ∈ A
        · simp [B,hx,hAs hx]
        · simp [B,hx]
      have hd : Disjoint A B := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
      have hn : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
        intro x hx y hy hxy
        have hyA := (mem_sdiff.mp hy).2
        have hys := (mem_sdiff.mp hy).1
        have hya : y ≠ a := fun he => hyA (he.symm ▸ haa)
        have hyx : y ≠ x := fun he => hyA (he.symm ▸ hx)
        by_cases hxa : x = a
        · subst x
          exact hyA (mem_inter.mpr ⟨hys,mem_nb.mpr (Or.inr hxy.symm)⟩)
        · have hax : G.Adj a x := ((mem_nb.mp (mem_inter.mp hx).2).resolve_left hxa).symm
          have htr : ({y,a,x} : Finset V) ⊆ S ∩ nb G x := by
            simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
            exact ⟨⟨hys, mem_nb.mpr (Or.inr hxy.symm)⟩, ⟨ha, mem_nb.mpr (Or.inr hax)⟩,
              hAs hx, mem_nb.mpr (Or.inl rfl)⟩
          have hh := (card_le_card htr).trans (hS x)
          simp [hya,hyx,hax.ne] at hh
      have hea : Nonempty (Sampler G A θ) := by
        by_cases he : A = {a}
        · rw [he]
          exact sampler_single G a (by linarith) h₁
        · have hex : ∃ b ∈ A, b ≠ a := by
            by_contra! hh
            exact he (eq_singleton_iff_unique_mem.mpr ⟨haa,hh⟩)
          obtain ⟨b,hb,hba⟩ := hex
          have hpair : ({a,b} : Finset V) ⊆ A := insert_subset haa (singleton_subset_iff.mpr hb)
          have heq : A = {a,b} :=
            (eq_of_subset_of_card_le hpair (by simpa [hba.symm] using hS a)).symm
          rw [heq]
          exact sampler_edge ((mem_nb.mp (mem_inter.mp hb).2).resolve_left hba).symm h₀ h₁
      obtain ⟨ea⟩ := hea
      exact hAb ▸ ea.unionAvg eb hd hn
    · rw [not_nonempty_iff_eq_empty.mp hE]
      exact sampler_empty G θ

private noncomputable def hit (G : SimpleGraph V) (g : V) (R : Finset V) : ℝ := by
  classical exact if g ∈ R.biUnion (nb G) then 1 else 0

private theorem hit_mem {G : SimpleGraph V} {g : V} {R S : Finset V} (hRS : R ⊆ S) :
    (by classical exact g ∈ R.biUnion (nb G) ↔ ∃ a ∈ S ∩ nb G g, a ∈ R) := by
  classical
  simp only [mem_biUnion, mem_inter, mem_nb]
  exact ⟨fun ⟨a,ha,hga⟩ => ⟨a,⟨hRS ha,near_symm hga⟩,ha⟩,
    fun ⟨a,⟨_,hag⟩,ha⟩ => ⟨a,ha,near_symm hag⟩⟩

private theorem hit_bound {G : SimpleGraph V} {S : Finset V} {θ η : ℝ}
    (e : Sampler G S θ) (hS : limited G 2 S)
    (hη₁ : η ≤ θ^2) (hη₂ : η ≤ 2*(1-θ)^2) (g : V) :
    (by
      classical
      exact θ*(2-θ)*((S ∩ nb G g).card : ℝ) + η * mark g S ≤ 2 * e.avg (hit G g)) := by
  classical
  let U := S ∩ nb G g
  have hu : U.card ≤ 2 := hS g
  have hhit (R : Finset V) (hR : R ⊆ S) : g ∈ R.biUnion (nb G) ↔ ∃ a ∈ U, a ∈ R :=
    hit_mem hR
  have self : g ∈ S → g ∈ U := fun h => mem_inter.mpr ⟨h,mem_nb.mpr (Or.inl rfl)⟩
  have hcases : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
  rcases hcases with h0|h1|h2
  · have he := card_eq_zero.mp h0
    have hg : g ∉ S := fun h => by simpa [he] using self h
    have hav : e.avg (hit G g) = 0 :=
      (e.congrAvg (fun R hR => by simp [hit, hhit R hR, he])).trans (e.const 0)
    change θ*(2-θ)*(U.card : ℝ) + η * mark g S ≤ _
    simp [h0,mark,hg,hav]
  · obtain ⟨a,he⟩ := card_eq_one.mp h1
    have ha : a ∈ S := (mem_inter.mp (show a ∈ U by simp [he])).1
    have hav : e.avg (hit G g) = θ :=
      (e.congrAvg (fun R hR => by simp [hit, hhit R hR, he,mark])).trans
        (e.one a ha)
    change θ*(2-θ)*(U.card : ℝ) + η * mark g S ≤ _
    by_cases hg : g ∈ S <;> simp [h1,mark,hg,hav] <;> nlinarith [sq_nonneg θ]
  · obtain ⟨a,b,hab,he⟩ := card_eq_two.mp h2
    have ha : a ∈ S := (mem_inter.mp (show a ∈ U by simp [he])).1
    have hb : b ∈ S := (mem_inter.mp (show b ∈ U by simp [he])).1
    have hid : ∀ R ⊆ S, hit G g R = mark a R + mark b R - mark a R * mark b R := by
      intro R hR
      by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R <;> simp [hit,hhit R hR,he,mark,haR,hbR]
    have hav : e.avg (hit G g) = 2*θ - (if G.Adj a b then 2*θ-1 else θ^2) := by
      calc
        _ = e.avg (fun R => (mark a R + mark b R) + (-1)* (mark a R * mark b R)) :=
          e.congrAvg (fun R hR => by rw [hid R hR]; ring)
        _ = _ := by rw [e.add, e.add, e.scale, e.one a ha, e.one b hb, e.two a ha b hb hab]; ring
    have hadj (hg : g ∈ S) : G.Adj a b := by
      have hg' := self hg
      rw [he] at hg'
      rcases mem_insert.mp hg' with rfl|hg'
      · have hbn := (mem_inter.mp (show b ∈ U by simp [he])).2
        exact ((mem_nb.mp hbn).resolve_left hab.symm).symm
      · obtain rfl := mem_singleton.mp hg'
        have han := (mem_inter.mp (show a ∈ U by simp [he])).2
        exact (mem_nb.mp han).resolve_left hab
    change θ*(2-θ)*(U.card : ℝ) + η * mark g S ≤ _
    by_cases h : G.Adj a b
    · by_cases hg : g ∈ S <;> simp [h2,mark,hg,hav,h] <;> nlinarith [sq_nonneg (1-θ)]
    · have hg : g ∉ S := fun hs => h (hadj hs)
      simp [h2,mark,hg,hav,h]
      ring_nf
      exact le_rfl

omit [Fintype V] in
private theorem card_as_marks {S R : Finset V} (hR : R ⊆ S) :
    (R.card : ℝ) = ∑ a ∈ S, mark a R := by
  classical
  have he : S.filter (fun a => a ∈ R) = R := by ext a; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨hR h,h⟩⟩
  rw [← he, card_filter]
  push_cast
  apply sum_congr rfl
  intro a _
  by_cases ha : a ∈ R <;> simp [mark,he,ha]

omit [Fintype V] in
private theorem sum_as_marks (y : V → ℝ) {S R : Finset V} (hR : R ⊆ S) :
    (∑ a ∈ R, y a) = ∑ a ∈ S, y a * mark a R := by
  classical
  rw [show R = S.filter (fun a => a ∈ R) by
    ext a; simp only [mem_filter]; exact ⟨fun h => ⟨hR h,h⟩,And.right⟩, sum_filter]
  apply sum_congr rfl
  intro a _
  have he : S.filter (fun a => a ∈ R) = R := by ext a; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨hR h,h⟩⟩
  rw [he]
  by_cases ha : a ∈ R <;> simp [mark,ha]

private theorem sampling_budget {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {k l v : ℕ} (hD : placement G H D)
    (hk : domMin G k) (hl : domMin H l) (hv : packMax H v)
    (S : Finset V) (hS : limited G 2 S) {θ η : ℝ} (h₀ : 1/2 ≤ θ) (h₁ : θ ≤ 1)
    (hη₁ : η ≤ θ^2) (hη₂ : η ≤ 2*(1-θ)^2) :
    let y := fun g => ((row D g).card : ℝ)
    let E := fun g => (∑ i ∈ nb G g, y i) - (l : ℝ)
    (θ * (v - θ*l)) * (S.card : ℝ) + θ*(2-θ)*(∑ g ∈ S, E g) +
      (θ+η)*(∑ g ∈ S, y g) ≤ 3*(D.card : ℝ) - (k : ℝ)*(2*(l : ℝ)-v) := by
  classical
  intro y E
  obtain ⟨e⟩ := sample_exists G h₀ h₁ S hS
  let C := 2*(l : ℝ)-v
  let rhs := 3*(D.card : ℝ)-(k : ℝ)*C
  have hraw : e.avg (fun R => (∑ g ∈ R,y g) +
      2*(∑ g ∈ R.biUnion (nb G),y g) + (-C)*(R.card : ℝ)) ≤ rhs := by
    rw [← e.const rhs]
    apply e.mono
    intro R _
    have h := partition_budget hD hk hl hv R
    change (∑ g ∈ R,y g) + 2*(∑ g ∈ R.biUnion (nb G),y g) - (R.card : ℝ)*C ≤ rhs at h
    linarith only [h]
  rw [e.add, e.add, e.scale, e.scale] at hraw
  have hsize : e.avg (fun R => (R.card : ℝ)) = θ * S.card := by
    rw [e.congrAvg (fun _ hR => card_as_marks hR), e.sumAvg]
    calc
      _ = ∑ _g ∈ S, θ := sum_congr rfl (fun g hg => e.one g hg)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hpts : e.avg (fun R => ∑ g ∈ R, y g) = θ * ∑ g ∈ S,y g := by
    rw [e.congrAvg (fun _ hR => sum_as_marks y hR), e.sumAvg, mul_sum]
    exact sum_congr rfl (fun g hg => by rw [e.scale, e.one g hg, mul_comm])
  have hhit : e.avg (fun R => ∑ g ∈ R.biUnion (nb G), y g) =
      ∑ g : V, y g * e.avg (hit G g) := by
    rw [e.congrAvg (g := fun R => ∑ g : V, y g * hit G g R)
      (fun R _ => (sum_as_marks y (subset_univ (R.biUnion (nb G)))).trans rfl), e.sumAvg]
    exact sum_congr rfl (fun g _ => e.scale _ _)
  have hweighted := sum_le_sum (s := (univ : Finset V)) (fun g _ =>
    mul_le_mul_of_nonneg_left (hit_bound e hS hη₁ hη₂ g) (show 0 ≤ y g by dsimp [y]; positivity))
  have hcalc : (∑ g : V, y g *
      (θ*(2-θ)*((S ∩ nb G g).card : ℝ) + η * mark g S)) =
      θ*(2-θ)* (∑ g ∈ S, ∑ i ∈ nb G g, y i) + η*(∑ g ∈ S,y g) := by
    rw [ledger_count, sum_as_marks y (subset_univ S), mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [show S.filter (fun a => g ∈ nb G a) = S ∩ nb G g by
      ext a
      simp only [mem_filter,mem_inter,mem_nb]
      exact and_congr_right (fun _ => ⟨near_symm,near_symm⟩)]
    ring
  have hright : (∑ g : V, y g * (2 * e.avg (hit G g))) =
      2*(∑ g : V, y g * e.avg (hit G g)) := by
    rw [mul_sum]
    exact sum_congr rfl (fun g _ => by ring)
  rw [hcalc, hright] at hweighted
  rw [hsize,hpts,hhit] at hraw
  dsimp only [E]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  dsimp only [C,rhs] at hraw
  linarith only [hraw,hweighted]

private theorem first_charge {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {l v : ℕ} (hD : placement G H D) (hl : domMin H l)
    (hv : packMax H v) (g : V) :
    (l : ℝ) - v ≤ (∑ i ∈ nb G g, ((row D i).card : ℝ)) - (l : ℝ) + (row D g).card := by
  have hb : ∀ j, 1 ≤ j → j ≤ 1 → ∀ S, limited H j S → (S.card : ℝ) ≤ v := by
    intro j ha hc S hS
    obtain rfl : j = 1 := by omega
    exact_mod_cast hv.2 (show S.card ∈ _ from ⟨S,rfl,limited_packing hS⟩)
  have h := row_bound hD hl g (fun _ => (v : ℝ)) 1 hb
  norm_num [charge] at h
  linarith only [h]

private noncomputable def local_sigma (d : ℝ) (c : ℕ) (p q L : ℝ) : ℝ :=
  if c = 1 then 1 - q else if c = 2 then 2 - 3*q/2 - L/2
  else if c = 3 then 3 - 2*q - 2*L/3 - (d-p)/(1-p)
  else 4 - 5*q/2 - 5*L/6 - 9*(d-p)/(4*(1-p))

private theorem local_cover_charges {G : SimpleGraph V} {H : SimpleGraph W}
    [Nonempty V] [Nonempty W] {D : Finset (V × W)} {k l u v : ℕ}
    (hD : placement G H D) (hk : domMin G k) (hl : domMin H l)
    (hu : packMax G u) (hv : packMax H v)
    (hp : (u : ℝ) / k < 1) (L : ℝ)
    (hL : ∀ S, limited H 2 S → (S.card : ℝ) ≤ L * l)
    (g : V) (c : ℕ) (hc₁ : 1 ≤ c) (hc₄ : c ≤ 4) :
    let d := (D.card : ℝ) / ((k : ℝ)*l)
    let p := (u : ℝ) / k
    let q := (v : ℝ) / l
    let y := fun g => ((row D g).card : ℝ)
    let Est := fun g => (∑ i ∈ nb G g, y i) - (l : ℝ)
    local_sigma d c p q L * (l : ℝ) ≤ Est g + (c : ℝ)*y g := by
  classical
  intro d p q y Est
  have hkpos : (0 : ℝ) < k := by exact_mod_cast dom_pos hk
  have hlpos : (0 : ℝ) < l := by exact_mod_cast dom_pos hl
  let R := (d - p) / (1 - p)
  let b (j : ℕ) : ℝ :=
    if j = 1 then (v : ℝ) else if j = 2 then L * (l : ℝ) else (j : ℝ) * R * l
  have hcap (j : ℕ) (hj : 1 ≤ j) (hjc : j ≤ c) (S : Finset W)
      (hS : limited H j S) : (S.card : ℝ) ≤ b j := by
    by_cases h1 : j = 1
    · subst j
      simp only [b, ite_eq_left rfl]
      have hh : S.card ≤ v := hv.2 ⟨S,rfl,limited_packing hS⟩
      exact_mod_cast hh
    by_cases h2 : j = 2
    · subst j
      simpa [b] using hL S hS
    have hp' : p < 1 := hp
    have hku : (u : ℝ) < k := by
      change (u : ℝ) / (k : ℝ) < 1 at hp'
      exact (div_lt_iff₀ hkpos).1 hp' |>.trans_eq (one_mul _)
    have hR : R * (l : ℝ) =
        ((D.card : ℝ) - (u : ℝ) * l) / ((k : ℝ) - u) := by
      have hsub : (0 : ℝ) < (k : ℝ) - u := sub_pos.mpr hku
      change (((D.card : ℝ) / ((k : ℝ) * l) - (u : ℝ) / k) /
        (1 - (u : ℝ) / k)) * (l : ℝ) = _
      rw [show (1 : ℝ) - (u : ℝ) / k = ((k : ℝ) - u) / k by
        rw [sub_div, div_self hkpos.ne']]
      field_simp [hkpos.ne', hlpos.ne', hsub.ne']
    simpa only [b, ite_eq_right h1, ite_eq_right h2, mul_assoc, hR] using
      (reserved_limit hk hl hu hD hku j S hS)
  have hbound : (c : ℝ) * l - ((c + 1 : ℕ) : ℝ) * charge b c ≤
      Est g + (c : ℝ) * y g := by
    exact row_bound hD hl g b c hcap
  have hq : q * (l : ℝ) = v := div_mul_cancel₀ _ hlpos.ne'
  have he : local_sigma d c p q L * (l : ℝ) = (c : ℝ) * l - ((c + 1 : ℕ) : ℝ) * charge b c := by
    have hcases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      norm_num [local_sigma, charge, b, ← hq, ← div_div, ← show (d - p) / (1 - p) = R from rfl] <;>
      ring
  exact he.trans_le hbound


private theorem trim_bound {G : SimpleGraph V} {u : ℕ} (hu : packMax G u)
    (F : Finset V) {a : ℕ}
    (ha : IsLeast {m : ℕ | ∃ C : Finset V, C.card = m ∧ covers G C F} a)
    (B : ℝ) (hB : ∀ S, limited G 2 S → (S.card : ℝ) ≤ B) :
    (F.card : ℝ) - 3*((F.card : ℝ) + u - 2*(a : ℝ)) ≤ B := by
  classical
  obtain ⟨C,R,hR,hC,hlim,hcnt⟩ := cover_stage G 2 F
  obtain ⟨T,P,hT,hpack,hpair⟩ := pair_cover G R
  have hP : P.card ≤ u := hu.2 ⟨_,rfl,hpack⟩
  have hcov : covers G (C ∪ T) F := by
    intro g hg
    by_cases hr : g ∈ R
    · obtain ⟨i,hi,hig⟩ := hT g hr
      exact ⟨i,mem_union_right _ hi,hig⟩
    · obtain ⟨i,hi,hig⟩ := hC g (mem_sdiff.mpr ⟨hg,hr⟩)
      exact ⟨i,mem_union_left _ hi,hig⟩
  have hmin := (ha.2 ⟨_,rfl,hcov⟩).trans (card_union_le C T)
  have hh : F.card + 6*a ≤ R.card + 3*(F.card+u) := by omega
  have hr : (F.card : ℝ) + 6*(a : ℝ) ≤ R.card + 3*((F.card : ℝ)+u) := by exact_mod_cast hh
  linarith only [hr,hB R hlim]

private theorem reserved_cap {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {k l v : ℕ} (hk : domMin G k) (hl : domMin H l)
    (hv : packMax H v) (hD : placement G H D)
    (hk₀ : (0 : ℝ) < k) (hl₀ : (0 : ℝ) < l)
    (q : ℝ) (hq : q * l = v) (hq₁ : q < 1)
    (d : ℝ) (hd : d * ((k : ℝ) * l) = D.card) (S : Finset V) (hS : limited G 2 S) :
    (S.card : ℝ) ≤ (2*(d-q)/(1-q)) * k := by
  have hvlt : (v : ℝ) < l := by rw [← hq]; simpa using mul_lt_mul_of_pos_right hq₁ hl₀
  have hpos : 0 < (l : ℝ) - v := sub_pos.mpr hvlt
  have h := reserved_limit hl hk hv (swap_placement hD) hvlt 2 S hS
  simp only [card_map, Nat.cast_ofNat] at h
  refine h.trans_eq ?_
  have hsub : (l : ℝ) - v = (1-q)*l := by rw [← hq]; ring
  have hnum : (D.card : ℝ) - (v : ℝ)*k = (d-q)*k*l := by rw [← hq, ← hd]; ring
  rw [hnum,hsub]
  field_simp [hl₀.ne', sub_ne_zero.mpr hq₁.ne.symm]

private theorem first_combination {s k l v d q : ℝ} (hl : 0 < l) (hq : q*l = v)
    (hq₁ : q < 1) (E Y : ℝ)
    (hbase : (1/2 : ℝ)*(v-(1/2)*l)*s + (3/4)*E + (3/4)*Y ≤ (3*d-2+q)*(k*l))
    (hloc : (1-q)*l*s ≤ E+Y) :
    s ≤ (4*(3*d-2+q)/(2-q))*k := by
  have hcoef : 0 < 2-q := by linarith
  have h : ((2-q)*s/4)*l ≤ ((3*d-2+q)*k)*l := by
    rw [← hq] at hbase
    linarith only [hbase,hloc]
  have h' := le_of_mul_le_mul_right h hl
  rw [div_mul_eq_mul_div, le_div_iff₀ hcoef]
  linarith only [h']

private theorem higher_combination {c : ℕ} {s k l v d q σ E Y : ℝ}
    (hc₂ : 2 ≤ c) (hc₄ : c ≤ 4) (hl : 0 < l) (hq : q*l = v)
    (hbase : (7/12 : ℝ)*(v-(7/12)*l)*s + (119/144)*E + (133/144)*Y ≤ (3*d-2+q)*(k*l))
    (hloc₁ : (1-q)*l*s ≤ E+Y) (hloc₂ : σ*l*s ≤ E+(c:ℝ)*Y) :
    let b₂ : ℝ := 7/(72*((c:ℝ)-1))
    ((7/12)*(q-7/12)+(119/144-b₂)*(1-q)+b₂*σ)*s ≤ (3*d-2+q)*k := by
  have hc : c = 2 ∨ c = 3 ∨ c = 4 := by omega
  refine le_of_mul_le_mul_right ?_ hl
  rw [← hq] at hbase
  rcases hc with rfl|rfl|rfl <;>
    norm_num at hloc₂ ⊢ <;>
    linarith only [hbase,hloc₁,hloc₂]

end PointwiseProof
end Conjectures.Vizing

-- The given statement retains six unused let bindings. Keep their diagnostics
-- local to this declaration so its spelling is preserved under strict checking.
open Conjectures.Vizing.PointwiseProof in
theorem Conjectures.Vizing.PointwiseLimitedBoundAndTrimming : (by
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
    ∀ γ : Finset V → ℕ,
    (∀ R, IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covG S R} (γ R)) →
    let δ := fun R : Finset V => (R.card : ℝ) + (u : ℝ) - 2 * (γ R : ℝ)
    packH Q → Q.card = v → p < 1 → q < 1 →
    let σ := fun (c : ℕ) (p q L : ℝ) =>
      if c = 1 then 1 - q else if c = 2 then 2 - 3*q/2 - L/2
      else if c = 3 then 3 - 2*q - 2*L/3 - (d-p)/(1-p)
      else 4 - 5*q/2 - 5*L/6 - 9*(d-p)/(4*(1-p))
    let Lq := fun (L : ℝ) => ∀ S : Finset V, (∀ g : V, (S ∩ NG g).card ≤ 2) →
      (S.card : ℝ) ≤ L * (k : ℝ)
    let Lp := fun (L : ℝ) => ∀ S : Finset W, (∀ h : W, (S ∩ NH h).card ≤ 2) →
      (S.card : ℝ) ≤ L * (l : ℝ)
    let θ : ℝ := 7/12
    Lq (min (4*(t+q)/(2-q)) (2*(d-q)/(1-q))) ∧
    (∀ (L : ℝ) (c : ℕ), Lp L → 2 ≤ c → c ≤ 4 →
      let b₂ : ℝ := 7/(72*((c : ℝ)-1))
      let r := θ*(q-θ)+(119/144-b₂)*(1-q)+b₂*σ c p q L
      ∀ S : Finset V, (∀ g : V, (S ∩ NG g).card ≤ 2) →
        r * (S.card : ℝ) ≤ (t+q) * (k : ℝ)) ∧
    (∀ L : ℝ, Lq L →
      M - (∑ h ∈ Q, x h) - (∑ g : V, K g) - 3*(∑ i ∈ I, δ (F i)) ≤
        (I.card : ℝ) * L * (k : ℝ))) := by
  classical
  intro V W _ _ _ _ G H D hD NG NH covG covH packG packH k l u v hk hl hu hv
    n M d p q t A T x y U E J Est Sst Q B Z I π _ _ _ _
    Δ X F m c a b z K L γ hγ δ _ _ hp hq σ Lq Lp θ
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast dom_pos hk
  have hl₀ : (0 : ℝ) < l := by exact_mod_cast dom_pos hl
  have hqn : q * (l : ℝ) = v := div_mul_cancel₀ _ hl₀.ne'
  have hdn : d * ((k : ℝ)*(l : ℝ)) = M := div_mul_cancel₀ _ (mul_pos hk₀ hl₀).ne'
  have hbudget : 3*M - (k : ℝ)*(2*(l : ℝ)-v) = (3*d-2+q)*((k : ℝ)*(l : ℝ)) := by
    rw [← hqn, ← hdn]
    ring
  have hNG (g : V) : nb G g = NG g := by
    ext a
    simp [NG, mem_nb, near]
  have hNH (h : W) : nb H h = NH h := by
    ext a
    simp [NH, mem_nb, near]
  have hRow (g : V) : row D g = T g := by
    ext h
    simp [row,T]
  have hu' : packMax G u := by simpa only [packMax, packing, hNG] using hu
  have hv' : packMax H v := by simpa only [packMax, packing, hNH] using hv
  have hbase (S : Finset V) (hS : limited G 2 S) {α β : ℝ}
      (h₀ : 1/2 ≤ α) (h₁ : α ≤ 1) (hβ₁ : β ≤ α^2) (hβ₂ : β ≤ 2*(1-α)^2) :
      α*(v-α*l)*(S.card : ℝ) + α*(2-α)*(∑ g ∈ S, Est g) +
      (α+β)*(∑ g ∈ S, y g) ≤ (3*d-2+q)*((k : ℝ)*(l : ℝ)) := by
    rw [← hbudget]
    simpa only [hNG,hRow] using sampling_budget hD hk hl hv' S hS h₀ h₁ hβ₁ hβ₂
  have local_sum (S : Finset V) (L : ℝ) (hL : Lp L) (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
      σ j p q L * (l : ℝ) * S.card ≤ (∑ g ∈ S, Est g) + (j : ℝ) * ∑ g ∈ S, y g := by
    have he : (∑ _g ∈ S, σ j p q L * (l : ℝ)) = σ j p q L * (l : ℝ) * S.card := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [← he, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    have hL' : ∀ R, limited H 2 R → (R.card : ℝ) ≤ L * l := by
      simpa only [limited,hNH] using hL
    have hb := local_cover_charges hD hk hl hu' hv' hp L hL' g j hj₁ hj₄
    simpa only [hNG,hRow,local_sigma,σ,Est,y,d,p,q,M,n] using hb
  have local_first (S : Finset V) :
      (1-q)*(l : ℝ)*S.card ≤ (∑ g ∈ S, Est g) + ∑ g ∈ S,y g := by
    have he : (∑ _g ∈ S, (1-q)*(l : ℝ)) = (1-q)*(l : ℝ)*S.card := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [← he, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    have hb : (l : ℝ) - v ≤ Est g + y g := by
      simpa only [hNG,hRow,Est,y] using first_charge hD hl hv' g
    rw [sub_mul, one_mul, hqn]
    exact hb
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    have hb := hbase S (by simpa only [limited,hNG] using hS) (α := 1/2) (β := 1/4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at hb
    have hfirst := first_combination hl₀ hqn hq (∑ g ∈ S, Est g) (∑ g ∈ S,y g)
      (by convert hb using 1) (local_first S)
    have hsecond := reserved_cap hk hl hv' hD hk₀ hl₀ q hqn hq d hdn S (by simpa only [limited,hNG] using hS)
    change (S.card : ℝ) ≤ min _ _ * _
    by_cases he : 4*(t+q)/(2-q) ≤ 2*(d-q)/(1-q)
    · rw [min_eq_left he]
      exact hfirst
    · rw [min_eq_right (le_of_not_ge he)]
      exact hsecond
  · intro L j hL hj₂ hj₄ b₂ r S hS
    have hb := hbase S (by simpa only [limited,hNG] using hS) (α := 7/12) (β := 49/144) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h := higher_combination (σ := σ j p q L) hj₂ hj₄ hl₀ hqn
      (by
        convert hb using 1
        ring) (local_first S)
      (local_sum S L hL j (by omega) hj₄)
    exact h
  · intro L hL
    have hy : (∑ g : V, y g) = M := row_total D
    have ha : (∑ g : V, a g) = ∑ h ∈ Q, x h := by
      have h := row_inter (swapped D) Q
      have ht (g : V) : row (swapped (swapped D)) g = T g := by
        ext h
        simp only [row, T, mem_filter, mem_swapped]
      have hx (h : W) : ((row (swapped D) h).card : ℝ) = x h := by
        have he : row (swapped D) h = A h := by
          ext g
          simp only [row, A, mem_filter, mem_swapped]
        rw [he]
      simpa only [ht, hx] using h
    have hm : (∑ g : V, m g) = ∑ i ∈ I, ((F i).card : ℝ) := ledger_both I F
    have hK : (∑ g : V, K g) = M - (∑ h ∈ Q, x h) - ∑ i ∈ I, ((F i).card : ℝ) := by
      simp only [K,sum_sub_distrib,hy,ha,hm]
    have htrim : (∑ i ∈ I, (((F i).card : ℝ) - 3*δ (F i))) ≤ ∑ _i ∈ I, L*(k : ℝ) :=
      sum_le_sum fun i _ => trim_bound hu' (F i) (hγ (F i)) (L*k)
        (by simpa only [limited,hNG] using hL)
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at htrim
    rw [hK]
    linarith only [htrim]
