import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

theorem Conjectures.MolsTen.S4UnmarkedLevelTwoFar : (by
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
  let Far : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => 4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧ 4 ≤ (L 2 p).val)
  exact (∀ L : Levels, IsArray L → HasBlock4 L → (Blk L).card = 16 →
    ∀ (a : Axis) (u : Label), 4 ≤ u.val →
      ((Far L).filter (fun p : Point => L a p = u)).card = 2 ∧
      ∀ p q : Point, p ∈ Far L → q ∈ Far L → L a p = u → L a q = u → p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2)) := by
  classical
  dsimp only
  intro L hArray hBlock _ a u hu
  obtain ⟨b, c, hba, hca, hAxes, hBlockPair⟩ :
      ∃ b c : Fin 3, b ≠ a ∧ c ≠ a ∧
        (∀ i : Fin 3, i = a ∨ i = b ∨ i = c) ∧
        (∀ p, (L b p).val < 4 → (L c p).val < 4 → (L a p).val < 4) := by
    fin_cases a
    · exact ⟨1, 2, by decide, by decide, by decide, fun p hb hc => (hBlock p).2.2 ⟨hb, hc⟩⟩
    · exact ⟨0, 2, by decide, by decide, by decide, fun p hb hc => (hBlock p).2.1 ⟨hb, hc⟩⟩
    · exact ⟨0, 1, by decide, by decide, by decide, fun p hb hc => (hBlock p).1 ⟨hb, hc⟩⟩
  let layer : Finset (Fin 10 × Fin 10) := Finset.univ.filter (fun p => L a p = u)
  have count (f : Fin 10 × Fin 10 → Fin 10) (k : ℕ) (hk : k ≤ 10)
      (hf : Function.Bijective (fun p => (f p, L a p))) :
      (layer.filter (fun p => (f p).val < k)).card = k := by
    suffices h : (layer.filter (fun p => (f p).val < k)).card = (Finset.range k).card by
      simpa only [Finset.card_range] using h
    refine Finset.card_bij (fun p _ => (f p).val) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    · intro p hp q hq heq
      have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      exact hf.1 (Prod.ext (Fin.ext heq) (hp'.trans hq'.symm))
    · intro n hn
      have hn' := Finset.mem_range.mp hn
      obtain ⟨p, hp⟩ := hf.2 (⟨n, by omega⟩, u)
      have hp₁ : (f p).val = n := congrArg (fun t => t.1.val) hp
      have hp₂ : L a p = u := congrArg Prod.snd hp
      exact ⟨p, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩, by simpa only [hp₁] using hn'⟩, hp₁⟩
  have hLayer : layer.card = 10 := by
    have hFilter : (layer.filter (fun p => p.1.val < 10)) = layer :=
      Finset.filter_true_of_mem (fun p _ => p.1.isLt)
    simpa only [hFilter] using count Prod.fst 10 (by decide) (hArray.1 a)
  let s := layer.filter (fun p => (L b p).val < 4)
  let t := layer.filter (fun p => (L c p).val < 4)
  have hs : s.card = 4 := count (L b) 4 (by decide) (hArray.2.2 b a hba)
  have ht : t.card = 4 := count (L c) 4 (by decide) (hArray.2.2 c a hca)
  have hd : Disjoint s t := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have hb : (L b p).val < 4 := (Finset.mem_filter.mp hp).2
    have hc : (L c p).val < 4 := (Finset.mem_filter.mp hq).2
    have ha : L a p = u := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hh := hBlockPair p hb hc
    rw [ha] at hh
    omega
  have hSub : s ∪ t ⊆ layer := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  constructor
  · have hFar :
        ((Finset.univ.filter (fun p => 4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧
          4 ≤ (L 2 p).val)).filter (fun p => L a p = u)) = layer \ (s ∪ t) := by
      ext p
      simp only [s, t, layer, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h0, h1, h2⟩, ha⟩
        have hAll (i : Fin 3) : 4 ≤ (L i p).val := by
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        exact ⟨ha, fun h => h.elim (fun hb => (Nat.not_lt.mpr (hAll b)) hb.2)
          (fun hc => (Nat.not_lt.mpr (hAll c)) hc.2)⟩
      · rintro ⟨ha, hn⟩
        have hAll (i : Fin 3) : 4 ≤ (L i p).val := by
          rcases hAxes i with rfl | rfl | rfl
          · simpa only [ha] using hu
          · exact Nat.le_of_not_gt (fun hb => hn (Or.inl ⟨ha, hb⟩))
          · exact Nat.le_of_not_gt (fun hc => hn (Or.inr ⟨ha, hc⟩))
        exact ⟨⟨hAll 0, hAll 1, hAll 2⟩, ha⟩
    change ((Finset.univ.filter (fun p => 4 ≤ (L 0 p).val ∧ 4 ≤ (L 1 p).val ∧
      4 ≤ (L 2 p).val)).filter (fun p => L a p = u)).card = 2
    rw [hFar, Finset.card_sdiff_of_subset hSub, Finset.card_union_of_disjoint hd,
      hLayer, hs, ht]
  · intro p q _ _ hp hq hne
    exact ⟨fun h => hne ((hArray.1 a).1 (Prod.ext h (hp.trans hq.symm))),
      fun h => hne ((hArray.2.1 a).1 (Prod.ext h (hp.trans hq.symm)))⟩
