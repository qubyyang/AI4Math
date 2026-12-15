import Conjectures.MolsTen.S4FifteenRegimeClassification
import Conjectures.MolsTen.UuCyclicOrbitReduction
import Conjectures.MolsTen.UuKleinOrbitReduction

theorem Conjectures.MolsTen.UuBranchEliminator : (by
  classical
  let Label : Type := Fin 10
  let Grid : Type := Label × Label
  let Net : Type := Fin 5 → Grid → Label
  let Joint : (Grid → Label) → (Grid → Label) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j : Fin 5, i ≠ j → Joint (P i) (P j)
  let Sub4 : Net → Prop := fun P =>
    (Finset.univ.filter (fun x : Grid => (P 0 x).val < 4 ∧ (P 1 x).val < 4 ∧ (P 2 x).val < 4)).card = 16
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
  let tB : Levels → Label → ℕ := fun L b =>
    ((Blk L).filter (fun p : Point => p.1 = b)).card
  let tC : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => p.2 = c)).card
  let ProfOf : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card,
     (Finset.univ.filter (fun x : Label => t x = 4)).card)
  let ext4 : Equiv.Perm (Fin 4) → Label → Label := fun π v =>
    if h : v.val < 4 then ⟨(π ⟨v.val, h⟩).val, Nat.lt_trans (π ⟨v.val, h⟩).isLt (by decide)⟩ else v
  let IsKleinBlock : Levels → Prop := fun L =>
    ∀ p : Point, p ∈ Blk L → (L 2 p).val = ((L 0 p).val ^^^ (L 1 p).val) % 4
  let IsCyclicBlock : Levels → Prop := fun L =>
    ∀ p : Point, p ∈ Blk L → (L 2 p).val = ((L 0 p).val + (L 1 p).val) % 4
  let kleinVal : Fin 16 → Axis → Label := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) ^^^ (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let cyclicVal : Fin 16 → Axis → Label := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) + (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let klein0 : Fin 16 → Point := ![(4,0),(5,1),(1,4),(0,5),(1,6),(0,7),(6,1),(7,0),(0,8),(1,9),(2,3),(3,2),(2,2),(3,3),(8,0),(9,1)]
  let klein1 : Fin 16 → Point := ![(4,0),(5,1),(1,4),(0,5),(1,6),(0,7),(6,1),(7,0),(0,8),(1,9),(3,2),(2,3),(2,2),(3,3),(8,0),(9,1)]
  let klein3 : Fin 16 → Point := ![(2,2),(1,4),(4,1),(0,5),(5,1),(0,6),(6,0),(2,3),(0,7),(3,2),(1,8),(7,0),(1,9),(8,0),(3,3),(9,1)]
  let klein4 : Fin 16 → Point := ![(2,3),(1,4),(4,1),(0,5),(5,1),(0,6),(6,0),(2,2),(0,7),(3,2),(1,8),(7,0),(1,9),(8,0),(3,3),(9,1)]
  let cyclic0 : Fin 16 → Point := ![(4,1),(0,4),(5,0),(1,5),(1,6),(2,3),(0,7),(3,2),(0,8),(6,1),(1,9),(7,0),(2,2),(8,0),(3,3),(9,1)]
  let cyclic1 : Fin 16 → Point := ![(4,0),(0,4),(1,5),(2,3),(5,1),(2,2),(0,6),(1,7),(0,8),(6,0),(7,1),(3,2),(1,9),(3,3),(8,0),(9,1)]
  let pS : ℕ × ℕ × ℕ × ℕ := (7, 0, 3, 0)
  let pU : ℕ × ℕ × ℕ × ℕ := (6, 2, 2, 0)
  let pV : ℕ × ℕ × ℕ × ℕ := (6, 3, 0, 1)
  let pW : ℕ × ℕ × ℕ × ℕ := (5, 4, 1, 0)
  let pX : ℕ × ℕ × ℕ × ℕ := (4, 6, 0, 0)
  let SurvNoUU : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
    ({(pS,pX), (pX,pS), (pU,pW), (pW,pU), (pU,pX), (pX,pU),
      (pV,pX), (pX,pV), (pW,pW), (pW,pX), (pX,pW), (pX,pX)} : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
  let SurvNoVXNoUU : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
    ({(pS,pX), (pX,pS), (pU,pW), (pW,pU), (pU,pX), (pX,pU),
      (pW,pW), (pW,pX), (pX,pW), (pX,pX)} : Finset ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
  exact ((¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (klein0 x) = kleinVal x a) →
    (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (klein1 x) = kleinVal x a) →
    (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (klein3 x) = kleinVal x a) →
    (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (klein4 x) = kleinVal x a) →
    (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (cyclic0 x) = cyclicVal x a) →
    (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (cyclic1 x) = cyclicVal x a) →
    ∀ P : Net, Five P → Sub4 P → ∃ (L : Levels) (πR πD πA : Equiv.Perm (Fin 4)),
      (∀ x : Grid, L 0 (P 3 x, P 4 x) = ext4 πR (P 0 x) ∧
        L 1 (P 3 x, P 4 x) = ext4 πD (P 1 x) ∧
        L 2 (P 3 x, P 4 x) = ext4 πA (P 2 x)) ∧
      IsArray L ∧ HasBlock4 L ∧ (Blk L).card = 16 ∧
      ((IsKleinBlock L ∧ (ProfOf (tB L), ProfOf (tC L)) ∈ SurvNoUU) ∨
       (IsCyclicBlock L ∧ (ProfOf (tB L), ProfOf (tC L)) ∈ SurvNoVXNoUU)))) := by
  classical
  dsimp only
  intro noKlein0 noKlein1 noKlein3 noKlein4 noCyclic0 noCyclic1 P hFive hSub4
  obtain ⟨L, πR, πD, πA, hReindex, hArray, hBlock, hCard, hShape⟩ :=
    Conjectures.MolsTen.S4FifteenRegimeClassification P hFive hSub4
  refine ⟨L, πR, πD, πA, hReindex, hArray, hBlock, hCard, ?_⟩
  rcases hShape with ⟨hKlein, hProfile⟩ | ⟨hCyclic, hProfile⟩
  · refine Or.inl ⟨hKlein, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hProfile ⊢
    rcases hProfile with hSX | hXS | hUU | hRemaining
    · exact Or.inl hSX
    · exact Or.inr (Or.inl hXS)
    · exfalso
      obtain ⟨L', hArray', hOrbit⟩ :=
        Conjectures.MolsTen.UuKleinOrbitReduction L hArray hBlock hCard hKlein
          (congrArg Prod.fst hUU) (congrArg Prod.snd hUU)
      rcases hOrbit with h0 | h1 | h3 | h4
      · exact noKlein0 ⟨L', hArray', h0⟩
      · exact noKlein1 ⟨L', hArray', h1⟩
      · exact noKlein3 ⟨L', hArray', h3⟩
      · exact noKlein4 ⟨L', hArray', h4⟩
    · exact Or.inr (Or.inr hRemaining)
  · refine Or.inr ⟨hCyclic, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hProfile ⊢
    rcases hProfile with hSX | hXS | hUU | hRemaining
    · exact Or.inl hSX
    · exact Or.inr (Or.inl hXS)
    · exfalso
      obtain ⟨L', hArray', hOrbit⟩ :=
        Conjectures.MolsTen.UuCyclicOrbitReduction L hArray hBlock hCard hCyclic
          (congrArg Prod.fst hUU) (congrArg Prod.snd hUU)
      rcases hOrbit with h0 | h1
      · exact noCyclic0 ⟨L', hArray', h0⟩
      · exact noCyclic1 ⟨L', hArray', h1⟩
    · exact Or.inr (Or.inr hRemaining)
