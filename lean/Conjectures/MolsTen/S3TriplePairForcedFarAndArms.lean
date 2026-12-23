import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

private def s3Anchors : Fin 9 → Fin 10 × Fin 10 :=
  ![(0,0),(1,1),(2,2),(2,3),(0,4),(3,1),(4,1),(2,5),(5,6)]

private def s3Table (x : Fin 9) : Fin 3 → Fin 10 :=
  ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
    ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

private theorem s3_table_pair :
    ∀ a e : Fin 3, a ≠ e → ∀ u v : Fin 3,
      ∃ x : Fin 9, (s3Table x a).val = u.val ∧ (s3Table x e).val = v.val := by
  decide

private theorem s3_table_small : ∀ (x : Fin 9) (a : Fin 3), (s3Table x a).val < 3 := by
  decide

private theorem s3_anchor_injective : Function.Injective s3Anchors := by
  change ∀ x y : Fin 9, s3Anchors x = s3Anchors y → x = y
  decide

private theorem s3_anchor_facts (L : Fin 3 → Fin 10 × Fin 10 → Fin 10)
    (hPair : ∀ a e : Fin 3, a ≠ e → Function.Injective (fun p => (L a p, L e p)))
    (hAnchor : ∀ (x : Fin 9) (a : Fin 3), L a (s3Anchors x) = s3Table x a) :
    (∀ p, (((L 0 p).val < 3 ∧ (L 1 p).val < 3) → (L 2 p).val < 3) ∧
      (((L 0 p).val < 3 ∧ (L 2 p).val < 3) → (L 1 p).val < 3) ∧
      (((L 1 p).val < 3 ∧ (L 2 p).val < 3) → (L 0 p).val < 3)) ∧
    (Finset.univ.filter fun p => (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3) =
      Finset.univ.image s3Anchors ∧
    (Finset.univ.filter fun p => (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3).card = 9 := by
  have small (x : Fin 9) (a : Fin 3) : (L a (s3Anchors x)).val < 3 := by
    rw [hAnchor x a]
    exact s3_table_small x a
  have locate (p : Fin 10 × Fin 10) (a e : Fin 3) (hne : a ≠ e)
      (ha : (L a p).val < 3) (he : (L e p).val < 3) : ∃ x, s3Anchors x = p := by
    obtain ⟨x, hx, hy⟩ := s3_table_pair a e hne ⟨_, ha⟩ ⟨_, he⟩
    refine ⟨x, hPair a e hne (Prod.ext ?_ ?_)⟩
    · exact (hAnchor x a).trans (Fin.ext hx)
    · exact (hAnchor x e).trans (Fin.ext hy)
  have closure (p : Fin 10 × Fin 10) (a e f : Fin 3) (hne : a ≠ e)
      (hs : (L a p).val < 3 ∧ (L e p).val < 3) : (L f p).val < 3 := by
    obtain ⟨x, rfl⟩ := locate p a e hne hs.1 hs.2
    exact small x f
  have blockEq :
      (Finset.univ.filter fun p => (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3) =
        Finset.univ.image s3Anchors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · exact fun hp => locate p 0 1 (by decide) hp.1 hp.2.1
    · rintro ⟨x, rfl⟩
      exact ⟨small x 0, small x 1, small x 2⟩
  refine ⟨fun p => ⟨closure p 0 1 2 (by decide), closure p 0 2 1 (by decide),
    closure p 1 2 0 (by decide)⟩, blockEq, ?_⟩
  rw [blockEq, Finset.card_image_of_injective _ s3_anchor_injective]
  decide

private theorem farDegree (f g h : Fin 10 → Fin 10)
    (hf : Function.Bijective f) (hg : Function.Bijective g) (hh : Function.Bijective h)
    (hc : ∀ x, ((((f x).val < 3 ∧ (g x).val < 3) → (h x).val < 3) ∧
      (((f x).val < 3 ∧ (h x).val < 3) → (g x).val < 3) ∧
      (((g x).val < 3 ∧ (h x).val < 3) → (f x).val < 3))) :
    (Finset.univ.filter (fun x => 3 ≤ (f x).val ∧ 3 ≤ (g x).val ∧ 3 ≤ (h x).val)).card =
      1 + 2 * (Finset.univ.filter (fun x => (f x).val < 3 ∧ (g x).val < 3 ∧
        (h x).val < 3)).card := by
  classical
  have smallCard (q : Fin 10 → Fin 10) (hq : Function.Bijective q) :
      (Finset.univ.filter (fun x => (q x).val < 3)).card = 3 := by
    have count : (Finset.univ.filter (fun x => (q x).val < 3)).card =
        (Finset.Iio (3 : Fin 10)).card := by
      refine Finset.card_bij (fun x _ => q x) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hx).2
      · intro x _ y _ he
        exact hq.1 he
      · intro y hy
        obtain ⟨x, rfl⟩ := hq.2 y
        have hy' : q x < (3 : Fin 10) := Finset.mem_Iio.mp hy
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩, rfl⟩
    exact count.trans (by decide)
  have pointCount (x : Fin 10) :
      (if 3 ≤ (f x).val ∧ 3 ≤ (g x).val ∧ 3 ≤ (h x).val then 1 else 0) +
        (if (f x).val < 3 then 1 else 0) +
        (if (g x).val < 3 then 1 else 0) +
        (if (h x).val < 3 then 1 else 0) =
      1 + 2 * (if (f x).val < 3 ∧ (g x).val < 3 ∧ (h x).val < 3 then 1 else 0 : ℕ) := by
    have cx := hc x
    simp only [← Nat.not_lt]
    by_cases h0 : (f x).val < 3 <;> by_cases h1 : (g x).val < 3 <;>
      by_cases h2 : (h x).val < 3 <;> simp [h0, h1, h2] at cx ⊢
  have summed := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 10))) rfl
    (fun x _ => pointCount x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, Nat.cast_id, Finset.card_univ,
    Fintype.card_fin, smallCard f hf, smallCard g hg, smallCard h hh] at summed
  omega

private theorem s3_residual_count (far keep : Fin 10 → Prop)
    [DecidablePred far] [DecidablePred keep] (removed : Finset (Fin 10))
    (hremoved : ∀ x, (far x ∧ ¬ keep x) ↔ x ∈ removed) :
    (Finset.univ.filter (fun x => keep x ∧ far x)).card + removed.card =
      (Finset.univ.filter far).card := by
  have hKeep : (Finset.univ.filter far).filter keep =
      Finset.univ.filter (fun x => keep x ∧ far x) := by
    ext x
    simp [and_comm]
  have hRemove : (Finset.univ.filter far).filter (fun x => ¬ keep x) = removed := by
    ext x
    simpa using hremoved x
  rw [← hKeep, ← hRemove]
  exact Finset.card_filter_add_card_filter_not (s := Finset.univ.filter far) keep

private theorem s3_residual_counts (far : Fin 10 × Fin 10 → Prop) [DecidablePred far]
    (hcol6 : (Finset.univ.filter (fun b => far (b, 6))).card = 3)
    (hcol3 : (Finset.univ.filter (fun b => far (b, 3))).card = 3)
    (hrow1 : (Finset.univ.filter (fun c => far (1, c))).card = 3)
    (h06 : far (0, 6)) (h26 : far (2, 6)) (h03 : far (0, 3))
    (h56 : ¬ far (5, 6)) (h23 : ¬ far (2, 3)) (h11 : ¬ far (1, 1))
    (hlateRow : ∀ b c : Fin 10, 6 ≤ b.val → c ≠ 1 → ¬ far (b, c))
    (hlateCol : ∀ b c : Fin 10, 7 ≤ c.val → b ≠ 2 → ¬ far (b, c)) :
    (Finset.univ.filter (fun b => (b = 1 ∨ b = 3 ∨ b = 4) ∧ far (b, 6))).card = 1 ∧
    (Finset.univ.filter (fun b => (b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5) ∧ far (b, 3))).card = 2 ∧
    (Finset.univ.filter (fun c => (c = 0 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) ∧ far (1, c))).card = 3 := by
  have late6 (b : Fin 10) (hb : 6 ≤ b.val) := hlateRow b 6 hb (by decide)
  have late3 (b : Fin 10) (hb : 6 ≤ b.val) := hlateRow b 3 hb (by decide)
  have late1 (c : Fin 10) (hc : 7 ≤ c.val) := hlateCol 1 c hc (by decide)
  have h₆ := s3_residual_count (fun b => far (b, 6))
    (fun b => b = 1 ∨ b = 3 ∨ b = 4) {0, 2} (by
      intro b
      fin_cases b <;> simp_all)
  have h₃ := s3_residual_count (fun b => far (b, 3))
    (fun b => b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5) {0} (by
      intro b
      fin_cases b <;> simp_all)
  have h₁ := s3_residual_count (fun c => far (1, c))
    (fun c => c = 0 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) ∅ (by
      intro c
      fin_cases c <;> simp_all)
  rw [hcol6, show ({0, 2} : Finset (Fin 10)).card = 2 by decide] at h₆
  rw [hcol3, Finset.card_singleton] at h₃
  rw [hrow1, Finset.card_empty] at h₁
  exact ⟨by omega, by omega, by omega⟩

private abbrev s3Small (L : Fin 3 → Fin 10 × Fin 10 → Fin 10) (p : Fin 10 × Fin 10) :=
  (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3

private abbrev s3Far (L : Fin 3 → Fin 10 × Fin 10 → Fin 10) (p : Fin 10 × Fin 10) :=
  3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val

theorem Conjectures.MolsTen.S3TriplePairForcedFarAndArms : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock3 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 3 ∧ (L 1 p).val < 3) → (L 2 p).val < 3) ∧
      (((L 0 p).val < 3 ∧ (L 2 p).val < 3) → (L 1 p).val < 3) ∧
      (((L 1 p).val < 3 ∧ (L 2 p).val < 3) → (L 0 p).val < 3))
  let Blk3 : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 3 ∧ (L 1 p).val < 3 ∧ (L 2 p).val < 3)
  let z3Val : Fin 9 → Axis → Label := fun x =>
    ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
      ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let s3Block56 : Fin 9 → Point := ![(0,0),(1,1),(2,2),(2,3),(0,4),(3,1),(4,1),(2,5),(5,6)]
  let IsFar : Levels → Point → Prop := fun L p =>
    3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val
  let IsArm : Levels → Point → Prop := fun L p =>
    (L 0 p).val < 3 ∨ (L 1 p).val < 3 ∨ (L 2 p).val < 3
  let forcedFar56 : Finset Point :=
    {(0,1),(0,2),(0,3),(0,5),(0,6),(2,0),(2,1),(2,4),(2,6),(2,7),(2,8),(2,9),
     (5,1),(6,1),(7,1),(8,1),(9,1)}
  exact (∀ L : Levels, IsArray L →
    (∀ x : Fin 9, ∀ a : Axis, L a (s3Block56 x) = z3Val x a) →
    HasBlock3 L ∧
    Blk3 L = Finset.univ.image s3Block56 ∧
    (Blk3 L).card = 9 ∧
    (∀ p : Point, p ∈ forcedFar56 → IsFar L p) ∧
    (∀ p : Point, ((6 ≤ p.1.val ∧ p.2 ≠ 1) ∨ (7 ≤ p.2.val ∧ p.1 ≠ 2)) →
      IsArm L p ∧ p ∉ Blk3 L) ∧
    (∃ c₀ c₁ c₂ : Label, 7 ≤ c₀.val ∧ 7 ≤ c₁.val ∧ 7 ≤ c₂.val ∧
      c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧
      L 0 (0, c₀) = 2 ∧ L 1 (0, c₁) = 2 ∧ L 2 (0, c₂) = 1) ∧
    (Finset.univ.filter (fun b : Label => (b = 1 ∨ b = 3 ∨ b = 4) ∧ IsFar L (b, 6))).card = 1 ∧
    (Finset.univ.filter (fun b : Label => (b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5) ∧ IsFar L (b, 3))).card = 2 ∧
    (Finset.univ.filter (fun c : Label => (c = 0 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) ∧ IsFar L (1, c))).card = 3)) := by
  dsimp only
  intro L hArray hAnchor
  obtain ⟨hClosed, hBlock, hBlockCard⟩ :=
    s3_anchor_facts L (fun a e h => (hArray.2.2 a e h).1) hAnchor
  refine ⟨hClosed, hBlock, hBlockCard, ?_⟩
  let rowFar (b : Fin 10) := Finset.univ.filter (fun c : Fin 10 => s3Far L (b, c))
  let colFar (c : Fin 10) := Finset.univ.filter (fun b : Fin 10 => s3Far L (b, c))
  let anchors : Finset (Fin 10 × Fin 10) := Finset.univ.image s3Anchors
  let rowBlock (b : Fin 10) := Finset.univ.filter (fun c : Fin 10 => (b, c) ∈ anchors)
  let colBlock (c : Fin 10) := Finset.univ.filter (fun b : Fin 10 => (b, c) ∈ anchors)
  have blockIff (p : Fin 10 × Fin 10) : s3Small L p ↔ p ∈ anchors := by
    change _ ↔ p ∈ Finset.univ.image s3Anchors
    rw [← hBlock]
    simp [s3Small]
  have memRow (b c : Fin 10) : c ∈ rowFar b ↔ s3Far L (b,c) := by simp [rowFar]
  have memCol (b c : Fin 10) : b ∈ colFar c ↔ s3Far L (b,c) := by simp [colFar]
  have rowBij (b : Fin 10) (a : Fin 3) : Function.Bijective (fun c : Fin 10 => L a (b,c)) := by
    constructor
    · intro c d h
      have hp : (b,c) = (b,d) := (hArray.1 a).1 (Prod.ext rfl h)
      exact congrArg Prod.snd hp
    · intro v
      obtain ⟨⟨r,c⟩, hp⟩ := (hArray.1 a).2 (b,v)
      have hr : r = b := congrArg Prod.fst hp
      subst r
      exact ⟨c, congrArg Prod.snd hp⟩
  have colBij (c : Fin 10) (a : Fin 3) : Function.Bijective (fun b : Fin 10 => L a (b,c)) := by
    constructor
    · intro b d h
      have hp : (b,c) = (d,c) := (hArray.2.1 a).1 (Prod.ext rfl h)
      exact congrArg Prod.fst hp
    · intro v
      obtain ⟨⟨b,d⟩, hp⟩ := (hArray.2.1 a).2 (c,v)
      have hd : d = c := congrArg Prod.fst hp
      subst d
      exact ⟨b, congrArg Prod.snd hp⟩
  have rowDegree (b : Fin 10) : (rowFar b).card = 1 + 2 * (rowBlock b).card := by
    have hs : (Finset.univ.filter (fun c : Fin 10 => s3Small L (b,c))) = rowBlock b := by
      ext c
      simp only [rowBlock, Finset.mem_filter, blockIff]
    rw [← hs]
    exact farDegree _ _ _ (rowBij b 0) (rowBij b 1) (rowBij b 2) (fun c => hClosed (b,c))
  have colDegree (c : Fin 10) : (colFar c).card = 1 + 2 * (colBlock c).card := by
    have hs : (Finset.univ.filter (fun b : Fin 10 => s3Small L (b,c))) = colBlock c := by
      ext b
      simp only [colBlock, Finset.mem_filter, blockIff]
    rw [← hs]
    exact farDegree _ _ _ (colBij c 0) (colBij c 1) (colBij c 2) (fun b => hClosed (b,c))
  have rowAvoid (b : Fin 10) : rowFar b ⊆ Finset.univ \ rowBlock b := by
    intro c hc
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hb
    have hs := (blockIff (b,c)).mpr (Finset.mem_filter.mp hb).2
    exact (Nat.not_lt_of_ge ((memRow b c).mp hc).1) hs.1
  have colAvoid (c : Fin 10) : colFar c ⊆ Finset.univ \ colBlock c := by
    intro b hb
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hc
    have hs := (blockIff (b,c)).mpr (Finset.mem_filter.mp hc).2
    exact (Nat.not_lt_of_ge ((memCol b c).mp hb).1) hs.1
  have rowTwo : rowFar 2 = {0,1,4,6,7,8,9} := by
    calc
      rowFar 2 = Finset.univ \ rowBlock 2 :=
        Finset.eq_of_subset_of_card_le (rowAvoid 2) (by rw [rowDegree]; decide)
      _ = _ := by decide
  have colOne : colFar 1 = {0,2,5,6,7,8,9} := by
    calc
      colFar 1 = Finset.univ \ colBlock 1 :=
        Finset.eq_of_subset_of_card_le (colAvoid 1) (by rw [colDegree]; decide)
      _ = _ := by decide
  have highRowBlock : ∀ b : Fin 10, 6 ≤ b.val → rowBlock b = ∅ := by decide
  have highColBlock : ∀ c : Fin 10, 7 ≤ c.val → colBlock c = ∅ := by decide
  have highRowFar (b : Fin 10) (hb : 6 ≤ b.val) : rowFar b = {1} := by
    have hmem : ∀ b : Fin 10, 6 ≤ b.val → b ∈ ({0,2,5,6,7,8,9} : Finset (Fin 10)) := by
      decide
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      obtain rfl := Finset.mem_singleton.mp hc
      apply (memRow b 1).mpr
      apply (memCol b 1).mp
      rw [colOne]
      exact hmem b hb
    · rw [rowDegree, highRowBlock b hb]
      decide
  have highColFar (c : Fin 10) (hc : 7 ≤ c.val) : colFar c = {2} := by
    have hmem : ∀ c : Fin 10, 7 ≤ c.val → c ∈ ({0,1,4,6,7,8,9} : Finset (Fin 10)) := by
      decide
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      obtain rfl := Finset.mem_singleton.mp hb
      apply (memCol 2 c).mpr
      apply (memRow 2 c).mp
      rw [rowTwo]
      exact hmem c hc
    · rw [colDegree, highColBlock c hc]
      decide
  have awayHighRow (b c : Fin 10) (hb : 6 ≤ b.val) (hc : c ≠ 1) : ¬ s3Far L (b,c) := by
    intro h
    have hm := (memRow b c).mpr h
    rw [highRowFar b hb] at hm
    exact hc (Finset.mem_singleton.mp hm)
  have awayHighCol (b c : Fin 10) (hc : 7 ≤ c.val) (hb : b ≠ 2) : ¬ s3Far L (b,c) := by
    intro h
    have hm := (memCol b c).mpr h
    rw [highColFar c hc] at hm
    exact hb (Finset.mem_singleton.mp hm)
  have noHighRowAnchor (b c : Fin 10) (hb : 6 ≤ b.val) : (b,c) ∉ anchors := by
    intro h
    have hm : c ∈ rowBlock b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [highRowBlock b hb] at hm
  have noHighColAnchor (b c : Fin 10) (hc : 7 ≤ c.val) : (b,c) ∉ anchors := by
    intro h
    have hm : b ∈ colBlock c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [highColBlock c hc] at hm
  have rowZero : rowFar 0 = {1,2,3,5,6} := by
    have lowCases : ∀ c : Fin 10, c ∉ Finset.univ \ rowBlock 0 ∨
        7 ≤ c.val ∨ c ∈ ({1,2,3,5,6} : Finset (Fin 10)) := by decide
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      rcases lowCases c with h | h | h
      · exact (h (rowAvoid 0 hc)).elim
      · exact (awayHighCol 0 c h (by decide) ((memRow 0 c).mp hc)).elim
      · exact h
    · rw [rowDegree]
      decide
  have forced :
      ∀ p : Fin 10 × Fin 10, p ∈
        ({(0,1),(0,2),(0,3),(0,5),(0,6),(2,0),(2,1),(2,4),(2,6),(2,7),(2,8),(2,9),
          (5,1),(6,1),(7,1),(8,1),(9,1)} : Finset (Fin 10 × Fin 10)) →
        s3Far L p := by
    have cover : ∀ b c : Fin 10, (b,c) ∈
        ({(0,1),(0,2),(0,3),(0,5),(0,6),(2,0),(2,1),(2,4),(2,6),(2,7),(2,8),(2,9),
          (5,1),(6,1),(7,1),(8,1),(9,1)} : Finset (Fin 10 × Fin 10)) →
        (b = 0 ∧ c ∈ ({1,2,3,5,6} : Finset (Fin 10))) ∨
        (b = 2 ∧ c ∈ ({0,1,4,6,7,8,9} : Finset (Fin 10))) ∨
        (c = 1 ∧ b ∈ ({0,2,5,6,7,8,9} : Finset (Fin 10))) := by decide
    rintro ⟨b,c⟩ hp
    rcases cover b c hp with ⟨rfl, hh⟩ | ⟨rfl, hh⟩ | ⟨rfl, hh⟩
    · exact (memRow 0 c).mp (rowZero.symm ▸ hh)
    · exact (memRow 2 c).mp (rowTwo.symm ▸ hh)
    · exact (memCol b 1).mp (colOne.symm ▸ hh)
  refine ⟨forced, ?_, ?_, ?_⟩
  · rintro ⟨b,c⟩ (⟨hb,hc⟩ | ⟨hc,hb⟩)
    · have hn := awayHighRow b c hb hc
      change ¬ (_ ∧ _ ∧ _) at hn
      constructor
      · omega
      · rw [hBlock]
        exact noHighRowAnchor b c hb
    · have hn := awayHighCol b c hc hb
      change ¬ (_ ∧ _ ∧ _) at hn
      constructor
      · omega
      · rw [hBlock]
        exact noHighColAnchor b c hc
  · have lowCases : ∀ c : Fin 10, c.val < 7 →
        c = 0 ∨ c = 4 ∨ c ∈ ({1,2,3,5,6} : Finset (Fin 10)) := by decide
    have missing (a : Fin 3) (v : Fin 10) (hv : v.val < 3)
        (h0 : L a (0,0) ≠ v) (h4 : L a (0,4) ≠ v) :
        ∃ c : Fin 10, 7 ≤ c.val ∧ L a (0,c) = v := by
      obtain ⟨c, hcv⟩ := (rowBij 0 a).2 v
      change L a (0,c) = v at hcv
      refine ⟨c, ?_, hcv⟩
      by_contra h
      rcases lowCases c (by omega) with rfl | rfl | hm
      · exact h0 hcv
      · exact h4 hcv
      · have hf := (memRow 0 c).mp (rowZero.symm ▸ hm)
        have hlarge : 3 ≤ (L a (0,c)).val := by
          fin_cases a
          · exact hf.1
          · exact hf.2.1
          · exact hf.2.2
        rw [hcv] at hlarge
        omega
    have atZero (a : Fin 3) : L a (0,0) = s3Table 0 a := hAnchor 0 a
    have atFour (a : Fin 3) : L a (0,4) = s3Table 4 a := hAnchor 4 a
    obtain ⟨c₀, hc₀, h₀⟩ := missing 0 2 (by decide) (by rw [atZero]; decide)
      (by rw [atFour]; decide)
    obtain ⟨c₁, hc₁, h₁⟩ := missing 1 2 (by decide) (by rw [atZero]; decide)
      (by rw [atFour]; decide)
    obtain ⟨c₂, hc₂, h₂⟩ := missing 2 1 (by decide) (by rw [atZero]; decide)
      (by rw [atFour]; decide)
    have separate (c : Fin 10) (hc : 7 ≤ c.val) :
        ¬ (((L 0 (0,c)).val < 3 ∧ (L 1 (0,c)).val < 3) ∨
           ((L 0 (0,c)).val < 3 ∧ (L 2 (0,c)).val < 3) ∨
           ((L 1 (0,c)).val < 3 ∧ (L 2 (0,c)).val < 3)) := by
      intro hh
      have hc' := hClosed (0,c)
      apply noHighColAnchor 0 c hc
      apply (blockIff (0,c)).mp
      rcases hh with h | h | h
      · exact ⟨h.1, h.2, hc'.1 h⟩
      · exact ⟨h.1, hc'.2.1 h, h.2⟩
      · exact ⟨hc'.2.2 h, h.1, h.2⟩
    refine ⟨c₀,c₁,c₂,hc₀,hc₁,hc₂,?_,?_,?_,h₀,h₁,h₂⟩
    · intro he
      subst c₁
      apply separate c₀ hc₀
      exact Or.inl ⟨by rw [h₀]; decide, by rw [h₁]; decide⟩
    · intro he
      subst c₂
      apply separate c₀ hc₀
      exact Or.inr (Or.inl ⟨by rw [h₀]; decide, by rw [h₂]; decide⟩)
    · intro he
      subst c₂
      apply separate c₁ hc₁
      exact Or.inr (Or.inr ⟨by rw [h₁]; decide, by rw [h₂]; decide⟩)
  · have notFarAnchor (p : Fin 10 × Fin 10) (hp : p ∈ anchors) : ¬ s3Far L p :=
      fun hf => (Nat.not_lt_of_ge hf.1) ((blockIff p).mpr hp).1
    exact s3_residual_counts (s3Far L)
      (show (colFar 6).card = 3 by rw [colDegree]; decide)
      (show (colFar 3).card = 3 by rw [colDegree]; decide)
      (show (rowFar 1).card = 3 by rw [rowDegree]; decide)
      ((memRow 0 6).mp (rowZero.symm ▸ (by decide : 6 ∈ ({1,2,3,5,6} : Finset (Fin 10)))))
      ((memRow 2 6).mp (rowTwo.symm ▸ (by decide : 6 ∈ ({0,1,4,6,7,8,9} : Finset (Fin 10)))))
      ((memRow 0 3).mp (rowZero.symm ▸ (by decide : 3 ∈ ({1,2,3,5,6} : Finset (Fin 10)))))
      (notFarAnchor (5,6) (by decide)) (notFarAnchor (2,3) (by decide))
      (notFarAnchor (1,1) (by decide)) awayHighRow awayHighCol
