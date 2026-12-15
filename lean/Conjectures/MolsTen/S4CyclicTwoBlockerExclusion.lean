import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

private abbrev Label := Fin 10
private abbrev Axis := Fin 3
private abbrev Point := Label × Label
private abbrev Levels := Axis → Point → Label

private def IsArray (L : Levels) : Prop :=
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
  (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))

private theorem exclude (L : Levels) (b₁ c b₀ b₀' : Label) (D : Finset (Axis × Label))
    (hArray : IsArray L)
    (hb₀ : b₀ ≠ b₁) (hb₀' : b₀' ≠ b₁) (hDistinct : b₀ ≠ b₀')
    (hCard : D.card = 8)
    (hAvoid : ∀ d ∈ D, d.2 ≠ L d.1 (b₁, c))
    (hTogether : ∀ d ∈ D, ∀ e ∈ D, d.1 ≠ e.1 →
      ∃ p : Point, p.2 ≠ c ∧ L d.1 p = d.2 ∧ L e.1 p = e.2)
    (hBlockers : ∀ d ∈ D, (∃ p : Point, p.1 = b₀ ∧ p.2 ≠ c ∧ L d.1 p = d.2) ∧
      (∃ p : Point, p.1 = b₀' ∧ p.2 ≠ c ∧ L d.1 p = d.2)) : False := by
  classical
  have existsSlot (d : Axis × Label) : ∃ b : Label, L d.1 (b, c) = d.2 := by
    obtain ⟨⟨b, y⟩, hy⟩ := (hArray.2.1 d.1).surjective (c, d.2)
    have hyc : y = c := congrArg Prod.fst hy
    subst y
    exact ⟨b, congrArg Prod.snd hy⟩
  let slot (d : Axis × Label) := Classical.choose (existsSlot d)
  have slotLevel (d : Axis × Label) : L d.1 (slot d, c) = d.2 :=
    Classical.choose_spec (existsSlot d)
  let forbidden : Finset Label := {b₁, b₀, b₀'}
  have avoidBlocker (d : Axis × Label) {b : Label} (hbc : b = slot d)
      (hp : ∃ p : Point, p.1 = b ∧ p.2 ≠ c ∧ L d.1 p = d.2) : False := by
    obtain ⟨p, hpRow, hpCol, hpLevel⟩ := hp
    have heq : p = (slot d, c) := (hArray.1 d.1).injective
      (Prod.ext (hpRow.trans hbc) (hpLevel.trans (slotLevel d).symm))
    exact hpCol (congrArg Prod.snd heq)
  have hMaps : Set.MapsTo slot (D : Set (Axis × Label))
      (↑(forbiddenᶜ) : Set Label) := by
    intro d hd
    change d ∈ D at hd
    change slot d ∈ forbiddenᶜ
    rw [Finset.mem_compl]
    simp only [forbidden, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact hAvoid d hd (h ▸ (slotLevel d).symm)
    · exact avoidBlocker d h.symm (hBlockers d hd).1
    · exact avoidBlocker d h.symm (hBlockers d hd).2
  have hInj : (D : Set (Axis × Label)).InjOn slot := by
    intro d hd e he hSlot
    have heLevel : L e.1 (slot d, c) = e.2 := hSlot.symm ▸ slotLevel e
    by_cases hAxis : d.1 = e.1
    · exact Prod.ext hAxis ((slotLevel d).symm.trans (hAxis.symm ▸ heLevel))
    · obtain ⟨p, hp, hdLevel, hpLevel⟩ := hTogether d hd e he hAxis
      have heq : p = (slot d, c) := (hArray.2.2 d.1 e.1 hAxis).injective
        (Prod.ext (hdLevel.trans (slotLevel d).symm) (hpLevel.trans heLevel.symm))
      exact (hp (congrArg Prod.snd heq)).elim
  have hBound := Finset.card_le_card_of_injOn slot hMaps hInj
  have hForbidden : forbidden.card = 3 := by
    simp [forbidden, Ne.symm hb₀, Ne.symm hb₀', hDistinct]
  have hTotal : (forbiddenᶜ).card + forbidden.card = 10 := by
    simpa only [Fintype.card_fin] using Finset.card_compl_add_card forbidden
  omega

private def cyclic : Fin 16 → Axis → Label := fun x =>
  ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
    ⟨((x.val / 4) + (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

private def points : Fin 16 → Point :=
  ![(3,0),(0,1),(1,2),(2,6),(1,4),(2,0),(0,7),(4,1),(0,5),(1,8),(2,3),(5,2),(6,3),(7,4),(8,5),(9,9)]

private def demands : Finset (Axis × Label) :=
  {(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,1),(2,3)}

private theorem cyclicPair :
    ∀ (a e : Axis), a ≠ e → ∀ i j : Fin 4,
      ∃ x : Fin 16, (cyclic x a).val = i.val ∧ (cyclic x e).val = j.val := by
  decide

private theorem cyclicAvoid :
    ∀ d ∈ demands, d.2.val < 4 ∧ d.2 ≠ cyclic 15 d.1 := by
  decide

private theorem cyclicBlockers :
    ∀ d ∈ demands,
      (∃ x : Fin 16, (points x).1 = 1 ∧ cyclic x d.1 = d.2) ∧
      (∃ x : Fin 16, (points x).1 = 0 ∧ cyclic x d.1 = d.2) := by
  decide

private theorem cyclicSingleton : ∀ x : Fin 16, (points x).2 = 9 → points x = (9, 9) := by
  decide

theorem Conjectures.MolsTen.S4CyclicTwoBlockerExclusion : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock4 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))
  let Blk : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
  let tC : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => p.2 = c)).card
  let cyclicVal : Fin 16 → Axis → Label := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) + (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let cycSxTwoBlk : Fin 16 → Point := ![(3,0),(0,1),(1,2),(2,6),(1,4),(2,0),(0,7),(4,1),(0,5),(1,8),(2,3),(5,2),(6,3),(7,4),(8,5),(9,9)]
  exact ((∀ (L : Levels) (c b₁ b₀ b₀' : Label) (D : Finset (Axis × Label)),
    IsArray L → HasBlock4 L → (Blk L).card = 16 →
    (b₁, c) ∈ Blk L → tC L c = 1 → b₀ ≠ b₁ → b₀' ≠ b₁ → b₀ ≠ b₀' →
    D.card = 8 → (∀ d ∈ D, d.2.val < 4 ∧ d.2 ≠ L d.1 (b₁, c)) →
    (∀ d ∈ D, (∃ p ∈ Blk L, p.1 = b₀ ∧ L d.1 p = d.2) ∧ (∃ q ∈ Blk L, q.1 = b₀' ∧ L d.1 q = d.2)) → False) ∧
    (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (cycSxTwoBlk x) = cyclicVal x a))) := by
  classical
  dsimp only
  constructor
  · intro L c b₁ b₀ b₀' D hArray hBlock _ hCell hCount hb₀ hb₀' hDistinct hCard hDemand hBlockers
    let block : Finset Point := Finset.univ.filter fun p =>
      (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4
    change (block.filter (fun p => p.2 = c)).card = 1 at hCount
    obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hCount
    have unique {p : Point} (hp : p ∈ block) (hc : p.2 = c) : p = p₀ := by
      have h : p ∈ block.filter (fun q => q.2 = c) := Finset.mem_filter.mpr ⟨hp, hc⟩
      rw [hp₀] at h
      exact Finset.mem_singleton.mp h
    have singleton {p : Point} (hp : p ∈ block) (hc : p.2 = c) : p = (b₁, c) :=
      (unique hp hc).trans (unique hCell rfl).symm
    have markedPair (p : Point) (a e : Axis) (hae : a ≠ e)
        (ha : (L a p).val < 4) (he : (L e p).val < 4) :
        (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4 := by
      obtain ⟨h01, h02, h12⟩ := hBlock p
      fin_cases a <;> fin_cases e <;> first | contradiction | tauto
    apply exclude L b₁ c b₀ b₀' D hArray hb₀ hb₀' hDistinct hCard
    · exact fun d hd => (hDemand d hd).2
    · intro d hd e he hae
      obtain ⟨p, hp⟩ := (hArray.2.2 d.1 e.1 hae).surjective (d.2, e.2)
      have hdLevel : L d.1 p = d.2 := congrArg Prod.fst hp
      have heLevel : L e.1 p = e.2 := congrArg Prod.snd hp
      refine ⟨p, ?_, hdLevel, heLevel⟩
      intro hc
      have ha : (L d.1 p).val < 4 := hdLevel.symm ▸ (hDemand d hd).1
      have he' : (L e.1 p).val < 4 := heLevel.symm ▸ (hDemand e he).1
      have hpBlock : p ∈ block := Finset.mem_filter.mpr
        ⟨Finset.mem_univ p, markedPair p d.1 e.1 hae ha he'⟩
      exact (hDemand d hd).2 ((singleton hpBlock hc) ▸ hdLevel.symm)
    · intro d hd
      obtain ⟨⟨p, hp, hpRow, hpLevel⟩, ⟨q, hq, hqRow, hqLevel⟩⟩ := hBlockers d hd
      exact ⟨⟨p, hpRow, fun hc => hb₀ (hpRow.symm.trans
        (congrArg Prod.fst (singleton hp hc))), hpLevel⟩,
        ⟨q, hqRow, fun hc => hb₀' (hqRow.symm.trans
        (congrArg Prod.fst (singleton hq hc))), hqLevel⟩⟩
  · rintro ⟨L, hArray, hAgree⟩
    change ∀ x a, L a (points x) = cyclic x a at hAgree
    apply exclude L 9 9 1 0 demands hArray (by decide) (by decide) (by decide) (by decide)
    · intro d hd
      change d.2 ≠ L d.1 (points 15)
      rw [hAgree]
      exact (cyclicAvoid d hd).2
    · intro d hd e he hae
      obtain ⟨x, hx, hy⟩ := cyclicPair d.1 e.1 hae
        ⟨d.2.val, (cyclicAvoid d hd).1⟩ ⟨e.2.val, (cyclicAvoid e he).1⟩
      have hdx : L d.1 (points x) = d.2 := (hAgree x d.1).trans (Fin.ext hx)
      have hex : L e.1 (points x) = e.2 := (hAgree x e.1).trans (Fin.ext hy)
      refine ⟨points x, ?_, hdx, hex⟩
      intro hc
      have hp := cyclicSingleton x hc
      change points x = points 15 at hp
      exact (cyclicAvoid d hd).2 ((hAgree 15 d.1).symm ▸ hp ▸ hdx.symm)
    · intro d hd
      obtain ⟨⟨x, hx, hdx⟩, ⟨y, hy, hdy⟩⟩ := cyclicBlockers d hd
      have avoid (x : Fin 16) (h : (points x).1 ≠ 9) : (points x).2 ≠ 9 :=
        fun hc => h (congrArg Prod.fst (cyclicSingleton x hc))
      exact ⟨⟨points x, hx, avoid x (hx.symm ▸ (by decide : (1 : Label) ≠ 9)),
        (hAgree x d.1).trans hdx⟩,
        ⟨points y, hy, avoid y (hy.symm ▸ (by decide : (0 : Label) ≠ 9)),
        (hAgree y d.1).trans hdy⟩⟩
