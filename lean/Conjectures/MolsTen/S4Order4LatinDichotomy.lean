import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

namespace Conjectures.MolsTen

private def kleinTable (r d : Fin 4) : Fin 4 :=
  ⟨(r.val ^^^ d.val) % 4, Nat.mod_lt _ (by decide)⟩

private def cyclicTable (r d : Fin 4) : Fin 4 :=
  ⟨(r.val + d.val) % 4, Nat.mod_lt _ (by decide)⟩

-- List the six possible tails of a row beginning with zero.
private def rowStartingAtZero : Fin 6 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3],
    ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1]]

private def candidateRow (r : Fin 4) (i : Fin 6) (d : Fin 4) : Fin 4 :=
  Equiv.swap 0 r (rowStartingAtZero i d)

private theorem candidateRow_complete :
    ∀ r a b c : Fin 4,
      r ≠ a → r ≠ b → r ≠ c → a ≠ b → a ≠ c → b ≠ c →
      ∃ i : Fin 6, ∀ d : Fin 4, (![r, a, b, c] : Fin 4 → Fin 4) d = candidateRow r i d := by
  decide

private theorem row_complete (g : Fin 4 → Fin 4) (r : Fin 4)
    (h0 : g 0 = r) (hinj : Function.Injective g) :
    ∃ i : Fin 6, g = candidateRow r i := by
  have distinct {a b : Fin 4} (h : a ≠ b) : g a ≠ g b :=
    fun eq => h (hinj eq)
  obtain ⟨i, hi⟩ := candidateRow_complete (g 0) (g 1) (g 2) (g 3)
    (distinct (by decide)) (distinct (by decide)) (distinct (by decide))
    (distinct (by decide)) (distinct (by decide)) (distinct (by decide))
  refine ⟨i, funext fun d => ?_⟩
  have hd : g d = (![g 0, g 1, g 2, g 3] : Fin 4 → Fin 4) d := by
    fin_cases d <;> rfl
  exact hd.trans ((hi d).trans (congrArg (fun x => candidateRow x i d) h0))

private def candidateTable (i j k : Fin 6) : Fin 4 → Fin 4 → Fin 4 :=
  ![id, candidateRow 1 i, candidateRow 2 j, candidateRow 3 k]

-- Only candidates with injective columns can occur in a reduced Latin square.
private theorem classify_candidates :
    ∀ i j k : Fin 6,
      (∀ d r s : Fin 4, candidateTable i j k r d = candidateTable i j k s d → r = s) →
      (∀ r d, candidateTable i j k r d = kleinTable r d) ∨
      (∀ r d, candidateTable i j k r d = cyclicTable r d) ∨
      (∀ r d, Equiv.swap (1 : Fin 4) 2
        (candidateTable i j k (Equiv.swap 1 2 r) (Equiv.swap 1 2 d)) = cyclicTable r d) ∨
      (∀ r d, Equiv.swap (2 : Fin 4) 3
        (candidateTable i j k (Equiv.swap 2 3 r) (Equiv.swap 2 3 d)) = cyclicTable r d) := by
  decide

private theorem classify_reduced (g : Fin 4 → Fin 4 → Fin 4)
    (hrow : ∀ r, Function.Injective (g r))
    (hcol : ∀ d, Function.Injective (fun r => g r d))
    (hfirstRow : ∀ d, g 0 d = d) (hfirstCol : ∀ r, g r 0 = r) :
    ∃ e : Equiv.Perm (Fin 4),
      (∀ r d, e (g (e r) (e d)) = kleinTable r d) ∨
      (∀ r d, e (g (e r) (e d)) = cyclicTable r d) := by
  obtain ⟨i, hi⟩ := row_complete (g 1) 1 (hfirstCol 1) (hrow 1)
  obtain ⟨j, hj⟩ := row_complete (g 2) 2 (hfirstCol 2) (hrow 2)
  obtain ⟨k, hk⟩ := row_complete (g 3) 3 (hfirstCol 3) (hrow 3)
  have hg : g = candidateTable i j k := by
    funext r
    fin_cases r
    · exact funext hfirstRow
    · exact hi
    · exact hj
    · exact hk
  subst g
  rcases classify_candidates i j k (fun d _ _ eq => hcol d eq) with h | h | h | h
  · exact ⟨Equiv.refl _, Or.inl h⟩
  · exact ⟨Equiv.refl _, Or.inr h⟩
  · exact ⟨Equiv.swap 1 2, Or.inr h⟩
  · exact ⟨Equiv.swap 2 3, Or.inr h⟩

end Conjectures.MolsTen

theorem Conjectures.MolsTen.S4Order4LatinDichotomy : (by
  classical
  let Sq4 : Type := Fin 4 → Fin 4 → Fin 4
  let Latin4 : Sq4 → Prop := fun f =>
    (∀ r : Fin 4, Function.Bijective (f r)) ∧ (∀ c : Fin 4, Function.Bijective (fun r : Fin 4 => f r c))
  let kleinOp : Sq4 := fun r d => ⟨(r.val ^^^ d.val) % 4, Nat.mod_lt _ (by decide)⟩
  let cyclicOp : Sq4 := fun r d => ⟨(r.val + d.val) % 4, Nat.mod_lt _ (by decide)⟩
  exact (∀ f : Sq4, Latin4 f → ∃ (πR πD πA : Equiv.Perm (Fin 4)),
    (∀ r d : Fin 4, πA (f (πR r) (πD d)) = kleinOp r d) ∨
    (∀ r d : Fin 4, πA (f (πR r) (πD d)) = cyclicOp r d))) := by
  classical
  dsimp only
  intro f hf
  let symbols : Equiv.Perm (Fin 4) := (Equiv.ofBijective (f 0) (hf.1 0)).symm
  let firstColumn : Equiv.Perm (Fin 4) :=
    (Equiv.ofBijective (fun r => f r 0) (hf.2 0)).trans symbols
  let g : Fin 4 → Fin 4 → Fin 4 := fun r d => symbols (f (firstColumn.symm r) d)
  have hfirstRow : ∀ d, g 0 d = d := by
    have hzero : firstColumn 0 = 0 :=
      (Equiv.ofBijective (f 0) (hf.1 0)).symm_apply_apply 0
    have hrowZero : firstColumn.symm 0 = 0 := by
      exact firstColumn.injective ((firstColumn.apply_symm_apply 0).trans hzero.symm)
    intro d
    change symbols (f (firstColumn.symm 0) d) = d
    rw [hrowZero]
    exact (Equiv.ofBijective (f 0) (hf.1 0)).symm_apply_apply d
  have hfirstCol : ∀ r, g r 0 = r :=
    fun r => firstColumn.apply_symm_apply r
  have hrow : ∀ r, Function.Injective (g r) :=
    fun r _ _ eq => (hf.1 (firstColumn.symm r)).1 (symbols.injective eq)
  have hcol : ∀ d, Function.Injective (fun r => g r d) :=
    fun d _ _ eq => firstColumn.symm.injective ((hf.2 d).1 (symbols.injective eq))
  obtain ⟨e, he⟩ := classify_reduced g hrow hcol hfirstRow hfirstCol
  exact ⟨e.trans firstColumn.symm, e, symbols.trans e, he⟩
