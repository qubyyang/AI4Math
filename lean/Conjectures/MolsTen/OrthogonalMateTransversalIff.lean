import Mathlib.Basic.ExistsUnique
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

theorem Conjectures.MolsTen.OrthogonalMateTransversalIff : (∀ (ι : Type) [Fintype ι] (X Y : ι → ι → ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → (((∀ r c₁ c₂ : ι, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : ι, Y r₁ c = Y r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂ : ι, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)) ↔ ∀ s : ι, (∀ r : ι, ∃! c : ι, Y r c = s) ∧ (∀ c : ι, ∃! r : ι, Y r c = s) ∧ (∀ x : ι, ∃! p : ι × ι, Y p.1 p.2 = s ∧ X p.1 p.2 = x))) := by
  intro ι _ X Y _ _
  constructor
  · rintro ⟨hrow, hcol, horth⟩ s
    refine ⟨?_, ?_, ?_⟩
    · intro r
      have hinj : Function.Injective (Y r) := fun {a b} => hrow r a b
      obtain ⟨c, hc⟩ := Finite.surjective_of_injective hinj s
      exact ⟨c, hc, fun d hd => hinj (hd.trans hc.symm)⟩
    · intro c
      have hinj : Function.Injective (fun r => Y r c) := fun {a b} => hcol a b c
      obtain ⟨r, hr⟩ := Finite.surjective_of_injective hinj s
      exact ⟨r, hr, fun t ht => hinj (ht.trans hr.symm)⟩
    · intro x
      let f : ι × ι → ι × ι := fun p => (Y p.1 p.2, X p.1 p.2)
      have hinj : Function.Injective f := by
        intro p q heq
        obtain ⟨hr, hc⟩ := horth p.1 p.2 q.1 q.2
          (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        exact Prod.ext hr hc
      obtain ⟨p, hp⟩ := Finite.surjective_of_injective hinj (s, x)
      refine ⟨p, ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩, ?_⟩
      intro q hq
      have heq : f q = (s, x) := Prod.ext hq.1 hq.2
      exact hinj (heq.trans hp.symm)
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro r c₁ c₂ hy
      exact ((h (Y r c₂)).1 r).unique hy rfl
    · intro r₁ r₂ c hy
      exact ((h (Y r₂ c)).2.1 c).unique hy rfl
    · intro r₁ c₁ r₂ c₂ hx hy
      have heq : (r₁, c₁) = (r₂, c₂) :=
        ((h (Y r₂ c₂)).2.2 (X r₂ c₂)).unique
          (y₁ := (r₁, c₁)) (y₂ := (r₂, c₂)) ⟨hy, hx⟩ ⟨rfl, rfl⟩
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
