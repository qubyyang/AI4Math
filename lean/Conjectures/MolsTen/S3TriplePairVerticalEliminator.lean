import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MolsTenVertical

private abbrev Label : Type := Fin 10
private abbrev Axis : Type := Fin 3
private abbrev Point : Type := Label × Label
private abbrev Levels : Type := Axis → Point → Label
private abbrev IsArray : Levels → Prop := fun L =>
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
  (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
private abbrev z3Val : Fin 9 → Axis → Label := fun x =>
  ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
    ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
private abbrev s3Block56 : Fin 9 → Point := ![(0,0),(1,1),(2,2),(2,3),(0,4),(3,1),(4,1),(2,5),(5,6)]
private abbrev IsFar : Levels → Point → Prop := fun L p =>
  3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val
private abbrev IsArm : Levels → Point → Prop := fun L p =>
  (L 0 p).val < 3 ∨ (L 1 p).val < 3 ∨ (L 2 p).val < 3
private abbrev Row2Diag : Levels → Prop := fun L =>
  ∀ a : Axis,
    L a (2, 1) = 3 ∧ L a (2, 0) = 4 ∧ L a (2, 4) = 5 ∧ L a (2, 6) = 6 ∧
    L a (2, 7) = 7 ∧ L a (2, 8) = 8 ∧ L a (2, 9) = 9
private abbrev Norm56Base : Levels → Prop := fun L =>
  IsArray L ∧
  (∀ x : Fin 9, ∀ a : Axis, L a (s3Block56 x) = z3Val x a) ∧
  Row2Diag L ∧
  L 0 (0, 7) = 2 ∧ L 1 (0, 8) = 2 ∧ L 2 (0, 9) = 1 ∧
  (L 0 (6, 1)).val < (L 0 (7, 1)).val ∧
  (L 0 (7, 1)).val < (L 0 (8, 1)).val ∧
  (L 0 (8, 1)).val < (L 0 (9, 1)).val ∧
  (∀ p : Point, p.1 ≠ 2 → (∀ x : Fin 9, p ≠ s3Block56 x) →
    L 0 p ≠ L 1 p ∧ L 0 p ≠ L 2 p ∧ L 1 p ≠ L 2 p)
private abbrev Norm56 : Levels → Prop := fun L =>
  Norm56Base L ∧ IsFar L (1, 6) ∧ IsArm L (3, 6) ∧ IsArm L (4, 6)
private abbrev Orb1 : Levels → Prop := fun L => IsFar L (1, 3) ∧ IsFar L (3, 3) ∧ IsArm L (4, 3) ∧ IsArm L (5, 3)
private abbrev Orb2 : Levels → Prop := fun L => IsFar L (1, 3) ∧ IsFar L (5, 3) ∧ IsArm L (3, 3) ∧ IsArm L (4, 3) ∧ IsArm L (1, 4) ∧ IsArm L (1, 5)
private abbrev Orb3 : Levels → Prop := fun L => IsFar L (3, 3) ∧ IsFar L (4, 3) ∧ IsArm L (1, 3) ∧ IsArm L (5, 3) ∧ (IsFar L (1, 0) ∨ (IsFar L (1, 2) ∧ IsFar L (1, 5)))
private abbrev Orb4 : Levels → Prop := fun L => IsFar L (3, 3) ∧ IsFar L (5, 3) ∧ IsArm L (1, 3) ∧ IsArm L (4, 3)

private abbrev HasBlock (L : Levels) : Prop :=
  ∀ x : Fin 9, ∀ a : Axis, L a (s3Block56 x) = z3Val x a

private theorem rowBij {L : Levels} (hA : IsArray L) (a : Axis) (r : Label) :
    Function.Bijective (fun c : Label => L a (r, c)) := by
  constructor
  · intro c d h
    exact congrArg Prod.snd ((hA.1 a).1 (a₁ := (r, c)) (a₂ := (r, d)) (Prod.ext rfl h))
  · intro v
    obtain ⟨⟨r', c⟩, hp⟩ := (hA.1 a).2 (r, v)
    have hr : r' = r := congrArg Prod.fst hp
    subst r'
    exact ⟨c, congrArg Prod.snd hp⟩

private theorem colBij {L : Levels} (hA : IsArray L) (a : Axis) (c : Label) :
    Function.Bijective (fun r : Label => L a (r, c)) := by
  constructor
  · intro r s h
    exact congrArg Prod.fst ((hA.2.1 a).1 (a₁ := (r, c)) (a₂ := (s, c)) (Prod.ext rfl h))
  · intro v
    obtain ⟨⟨r, c'⟩, hp⟩ := (hA.2.1 a).2 (c, v)
    have hc : c' = c := congrArg Prod.fst hp
    subst c'
    exact ⟨r, congrArg Prod.snd hp⟩

private abbrev isotopy (L : Levels) (σ : Equiv.Perm Axis) (π : Axis → Equiv.Perm Label)
    (ρ κ : Equiv.Perm Label) : Levels :=
  fun a p => π a (L (σ a) (ρ p.1, κ p.2))

private theorem isotopyArray {L : Levels} (hA : IsArray L) (σ : Equiv.Perm Axis)
    (π : Axis → Equiv.Perm Label) (ρ κ : Equiv.Perm Label) :
    IsArray (isotopy L σ π ρ κ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    let pre := Equiv.prodCongr ρ κ
    let post := Equiv.prodCongr ρ.symm (π a)
    have h := post.bijective.comp ((hA.1 (σ a)).comp pre.bijective)
    have he : (fun p : Point => (p.1, isotopy L σ π ρ κ a p)) =
        post ∘ (fun p : Point => (p.1, L (σ a) p)) ∘ pre := by
      funext p
      exact Prod.ext (ρ.symm_apply_apply p.1).symm rfl
    rwa [he]
  · intro a
    let pre := Equiv.prodCongr ρ κ
    let post := Equiv.prodCongr κ.symm (π a)
    have h := post.bijective.comp ((hA.2.1 (σ a)).comp pre.bijective)
    have he : (fun p : Point => (p.2, isotopy L σ π ρ κ a p)) =
        post ∘ (fun p : Point => (p.2, L (σ a) p)) ∘ pre := by
      funext p
      exact Prod.ext (κ.symm_apply_apply p.2).symm rfl
    rwa [he]
  · intro a e hae
    exact (Equiv.prodCongr (π a) (π e)).bijective.comp
      ((hA.2.2 (σ a) (σ e) (fun h => hae (σ.injective h))).comp
        (Equiv.prodCongr ρ κ).bijective)

private theorem far_all {L : Levels} {p : Point} :
    IsFar L p ↔ ∀ a : Axis, 3 ≤ (L a p).val := by
  constructor
  · intro h a
    fin_cases a
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h
    exact ⟨h 0, h 1, h 2⟩

private theorem arm_not_far {L : Levels} {p : Point} : IsArm L p ↔ ¬ IsFar L p := by
  unfold IsArm IsFar
  omega

private theorem isotopyFar (L : Levels) (σ : Equiv.Perm Axis) (π : Axis → Equiv.Perm Label)
    (ρ κ : Equiv.Perm Label) (hπ : ∀ a v, 3 ≤ (π a v).val ↔ 3 ≤ v.val) (p : Point) :
    IsFar (isotopy L σ π ρ κ) p ↔ IsFar L (ρ p.1, κ p.2) := by
  rw [far_all, far_all]
  constructor
  · intro h a
    have hv := (hπ (σ.symm a) _).1 (h (σ.symm a))
    rwa [σ.apply_symm_apply] at hv
  · intro h a
    exact (hπ a _).2 (h (σ a))

private abbrev OnBlock (p : Point) : Prop :=
  ∃ x : Fin 9, p = s3Block56 x

private theorem smallPairTable :
    ∀ a e : Axis, a ≠ e → ∀ u v : Fin 3, ∃ x : Fin 9,
      (z3Val x a).val = u.val ∧ (z3Val x e).val = v.val := by
  decide

private theorem blockPair {L : Levels} (hA : IsArray L) (hB : HasBlock L)
    {p : Point} {a e : Axis} (hae : a ≠ e)
    (ha : (L a p).val < 3) (he : (L e p).val < 3) : OnBlock p := by
  obtain ⟨x, hx, hy⟩ := smallPairTable a e hae ⟨_, ha⟩ ⟨_, he⟩
  refine ⟨x, (hA.2.2 a e hae).1 (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
  · exact hx.symm.trans (congrArg Fin.val (hB x a)).symm
  · exact hy.symm.trans (congrArg Fin.val (hB x e)).symm

private theorem onBlockSmall {L : Levels} (hB : HasBlock L) {p : Point}
    (hb : OnBlock p) (a : Axis) : (L a p).val < 3 := by
  obtain ⟨x, rfl⟩ := hb
  rw [hB]
  exact (by decide : ∀ x : Fin 9, ∀ a : Axis, (z3Val x a).val < 3) x a

private theorem farOffBlock {L : Levels} (hB : HasBlock L) {p : Point}
    (hf : IsFar L p) : ¬ OnBlock p :=
  fun hb => (Nat.not_lt.mpr hf.1) (onBlockSmall hB hb 0)

private theorem notFarArm {L : Levels} {p : Point} (h : ¬ IsFar L p) : IsArm L p := by
  by_cases h0 : (L 0 p).val < 3
  · exact Or.inl h0
  by_cases h1 : (L 1 p).val < 3
  · exact Or.inr (Or.inl h1)
  by_cases h2 : (L 2 p).val < 3
  · exact Or.inr (Or.inr h2)
  exact (h ⟨Nat.le_of_not_gt h0, Nat.le_of_not_gt h1, Nat.le_of_not_gt h2⟩).elim

private theorem armNotFar {L : Levels} {p : Point} (h : IsArm L p) : ¬ IsFar L p := by
  rintro ⟨h0, h1, h2⟩
  rcases h with h | h | h <;> omega

private abbrev indices (P : Label → Prop) [DecidablePred P] : Finset Label :=
  Finset.univ.filter P

private theorem memIndices {P : Label → Prop} [DecidablePred P] {i : Label} :
    i ∈ indices P ↔ P i := by
  simp

private theorem smallCount {L : Levels} (pt : Label → Point)
    (a : Axis) (hbij : Function.Bijective (fun i => L a (pt i))) :
    (indices (fun i => (L a (pt i)).val < 3)).card = 3 := by
  let S := Finset.Iio (3 : Label)
  have h := Finset.card_bij (s := indices (fun i => (L a (pt i)).val < 3)) (t := S)
    (fun i _ => L a (pt i))
    (fun i hi => by
      apply Finset.mem_Iio.mpr
      exact (memIndices (P := fun i => (L a (pt i)).val < 3)).mp hi)
    (fun i _ j _ he => hbij.1 he)
    (fun v hv => by
      obtain ⟨i, hi⟩ := hbij.2 v
      refine ⟨i, memIndices.mpr ?_, hi⟩
      change L a (pt i) = v at hi
      rw [hi]
      change v < (3 : Label)
      exact Finset.mem_Iio.mp hv)
  exact h.trans (by decide)

private theorem farLineCount {L : Levels} (hA : IsArray L) (hB : HasBlock L)
    (pt : Label → Point) (hbij : ∀ a : Axis, Function.Bijective (fun i => L a (pt i))) :
    (indices (fun i => IsFar L (pt i))).card =
      2 * (indices (fun i => OnBlock (pt i))).card + 1 := by
  have hCount (p : Point) :
      (if IsFar L p then 1 else 0) +
        (if (L 0 p).val < 3 then 1 else 0) +
        (if (L 1 p).val < 3 then 1 else 0) +
        (if (L 2 p).val < 3 then 1 else 0) =
      1 + 2 * (if OnBlock p then 1 else 0 : Nat) := by
    by_cases hb : OnBlock p
    · have h0 := onBlockSmall hB hb 0
      have h1 := onBlockSmall hB hb 1
      have h2 := onBlockSmall hB hb 2
      have hn : ¬ IsFar L p := fun h => farOffBlock hB h hb
      simp [hb, h0, h1, h2, hn]
    · have h01 (h0 : (L 0 p).val < 3) (h1 : (L 1 p).val < 3) :=
        hb (blockPair hA hB (by decide) h0 h1)
      have h02 (h0 : (L 0 p).val < 3) (h2 : (L 2 p).val < 3) :=
        hb (blockPair hA hB (by decide) h0 h2)
      have h12 (h1 : (L 1 p).val < 3) (h2 : (L 2 p).val < 3) :=
        hb (blockPair hA hB (by decide) h1 h2)
      simp only [IsFar, ← Nat.not_lt]
      by_cases h0 : (L 0 p).val < 3 <;> by_cases h1 : (L 1 p).val < 3 <;>
        by_cases h2 : (L 2 p).val < 3 <;> simp [hb, h0, h1, h2] at h01 h02 h12 ⊢
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset Label)) rfl
    (fun i _ => hCount (pt i))
  have hc :
      (indices (fun i => IsFar L (pt i))).card +
        (indices (fun i => (L 0 (pt i)).val < 3)).card +
        (indices (fun i => (L 1 (pt i)).val < 3)).card +
        (indices (fun i => (L 2 (pt i)).val < 3)).card =
      10 + 2 * (indices (fun i => OnBlock (pt i))).card := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, Nat.cast_id,
      Finset.card_univ, Fintype.card_fin] using hs
  rw [smallCount pt 0 (hbij 0), smallCount pt 1 (hbij 1), smallCount pt 2 (hbij 2)] at hc
  omega

private theorem farOnFullTrace {L : Levels} (hA : IsArray L) (hB : HasBlock L)
    (pt : Label → Point) (hbij : ∀ a : Axis, Function.Bijective (fun i => L a (pt i)))
    (ht : (indices (fun i => OnBlock (pt i))).card = 3) (i : Label)
    (hi : ¬ OnBlock (pt i)) : IsFar L (pt i) := by
  have hfar := farLineCount hA hB pt hbij
  rw [ht] at hfar
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset Label)) (p := fun i => OnBlock (pt i))
  change (indices (fun i => OnBlock (pt i))).card +
    (indices (fun i => ¬ OnBlock (pt i))).card = 10 at hcompl
  have he : indices (fun i => IsFar L (pt i)) = indices (fun i => ¬ OnBlock (pt i)) := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun j hj => memIndices.mpr (farOffBlock hB (memIndices.mp hj))
    · rw [ht] at hcompl
      omega
  exact memIndices.mp (he.symm ▸ memIndices.mpr hi)

private theorem rowTwoFar {L : Levels} (hA : IsArray L) (hB : HasBlock L)
    (c : Label) (hc : ¬ OnBlock (2, c)) : IsFar L (2, c) :=
  farOnFullTrace hA hB (fun c => (2,c)) (fun a => rowBij hA a 2) (by decide) c hc

private theorem colOneFar {L : Levels} (hA : IsArray L) (hB : HasBlock L)
    (r : Label) (hr : ¬ OnBlock (r, 1)) : IsFar L (r, 1) :=
  farOnFullTrace hA hB (fun r => (r,1)) (fun a => colBij hA a 1) (by decide) r hr

private theorem armOnEmptyTrace {L : Levels} (hA : IsArray L) (hB : HasBlock L)
    (pt : Label → Point) (hbij : ∀ a : Axis, Function.Bijective (fun i => L a (pt i)))
    (ht : ∀ i, ¬ OnBlock (pt i)) (i j : Label)
    (hij : i ≠ j) (hj : IsFar L (pt j)) : IsArm L (pt i) := by
  apply notFarArm
  intro hi
  have hs : indices (fun i => OnBlock (pt i)) = ∅ := by
    ext k
    exact memIndices.trans (iff_of_false (ht k) (Finset.notMem_empty k))
  have hc := farLineCount hA hB pt hbij
  simp only [hs, Finset.card_empty, Nat.mul_zero, Nat.zero_add] at hc
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
  have hm (t : Label) (h : IsFar L (pt t)) : t = k :=
    Finset.mem_singleton.mp (hk ▸ memIndices.mpr h)
  exact hij ((hm i hi).trans (hm j hj).symm)

private theorem outerRowNoBlock (r c : Label) (hr : 6 ≤ r.val) : ¬ OnBlock (r,c) := by
  rintro ⟨x, hx⟩
  have he := congrArg (fun p : Point => p.1.val) hx
  have ht := (by decide : ∀ x : Fin 9, (s3Block56 x).1.val < 6) x
  change r.val = _ at he
  omega

private theorem outerColNoBlock (r c : Label) (hc : 7 ≤ c.val) : ¬ OnBlock (r,c) := by
  rintro ⟨x, hx⟩
  have he := congrArg (fun p : Point => p.2.val) hx
  have ht := (by decide : ∀ x : Fin 9, (s3Block56 x).2.val < 7) x
  change c.val = _ at he
  omega

private theorem outerRowArm {L : Levels} (hA : IsArray L) (hB : HasBlock L)
    (r c : Label) (hr : 6 ≤ r.val) (hc : c ≠ 1) : IsArm L (r,c) :=
  armOnEmptyTrace hA hB (fun c => (r,c)) (fun a => rowBij hA a r)
    (fun c => outerRowNoBlock r c hr) c 1 hc (colOneFar hA hB r (outerRowNoBlock r 1 hr))

private theorem outerColArm {L : Levels} (hA : IsArray L) (hB : HasBlock L)
    (r c : Label) (hr : r ≠ 2) (hc : 7 ≤ c.val) : IsArm L (r,c) :=
  armOnEmptyTrace hA hB (fun r => (r,c)) (fun a => colBij hA a c)
    (fun r => outerColNoBlock r c hc) r 2 hr (rowTwoFar hA hB c (outerColNoBlock 2 c hc))

private theorem rowZeroOutside :
    ∀ c : Label, c ≠ 0 → c ≠ 4 → c.val < 7 → c ∈ ({1,2,3,5,6} : Finset Label) := by
  decide

private theorem rowZeroSupport {L : Levels} (hA : IsArray L) (hB : HasBlock L) :
    indices (fun c => IsFar L (0,c)) = {1,2,3,5,6} := by
  have ht := farLineCount hA hB (fun c => (0,c)) (fun a => rowBij hA a 0)
  rw [show (indices (fun c => OnBlock (0,c))).card = 2 by decide] at ht
  apply Finset.eq_of_subset_of_card_le
  · intro c hc
    have hf : IsFar L (0,c) := memIndices.mp hc
    have h0 : c ≠ 0 := by
      rintro rfl
      exact farOffBlock hB hf ⟨0, rfl⟩
    have h4 : c ≠ 4 := by
      rintro rfl
      exact farOffBlock hB hf ⟨4, rfl⟩
    have hlt : c.val < 7 := by
      by_contra h
      exact armNotFar (outerColArm hA hB 0 c (by decide) (Nat.le_of_not_gt h)) hf
    exact rowZeroOutside c h0 h4 hlt
  · exact (by decide : ({1,2,3,5,6} : Finset Label).card ≤ 2 * 2 + 1).trans (by omega)

private theorem rowZeroFar {L : Levels} (hA : IsArray L) (hB : HasBlock L)
    (c : Label) (hc : c ∈ ({1,2,3,5,6} : Finset Label)) : IsFar L (0,c) :=
  memIndices.mp ((rowZeroSupport hA hB).symm ▸ hc)

private theorem rowZeroArms {L : Levels} (hA : IsArray L) (hB : HasBlock L) :
    ∃ c₀ c₁ c₂ : Label, 7 ≤ c₀.val ∧ 7 ≤ c₁.val ∧ 7 ≤ c₂.val ∧
      c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧
      L 0 (0, c₀) = 2 ∧ L 1 (0, c₁) = 2 ∧ L 2 (0, c₂) = 1 := by
  let missing : Axis → Label := ![2,2,1]
  have hcol0 (a : Axis) : L a (0,0) = z3Val 0 a := hB 0 a
  have hcol4 (a : Axis) : L a (0,4) = z3Val 4 a := hB 4 a
  have hhigh (a : Axis) (c : Label) (hc : L a (0,c) = missing a) : 7 ≤ c.val := by
    have h0 : c ≠ 0 := by
      rintro rfl
      exact (by decide : ∀ a : Axis, z3Val 0 a ≠ (![2,2,1] : Axis → Label) a) a
        ((hcol0 a).symm.trans hc)
    have h4 : c ≠ 4 := by
      rintro rfl
      exact (by decide : ∀ a : Axis, z3Val 4 a ≠ (![2,2,1] : Axis → Label) a) a
        ((hcol4 a).symm.trans hc)
    by_contra hhigh
    have hm := rowZeroOutside c h0 h4 (Nat.lt_of_not_ge hhigh)
    have hf := far_all.mp (rowZeroFar hA hB c hm)
    have hsmall := (by decide : ∀ a : Axis, ((![2,2,1] : Axis → Label) a).val < 3) a
    change (missing a).val < 3 at hsmall
    rw [← hc] at hsmall
    have := hf a
    omega
  obtain ⟨c₀, h₀⟩ := (rowBij hA 0 0).2 (missing 0)
  obtain ⟨c₁, h₁⟩ := (rowBij hA 1 0).2 (missing 1)
  obtain ⟨c₂, h₂⟩ := (rowBij hA 2 0).2 (missing 2)
  have hne {a e : Axis} (hae : a ≠ e) {c d : Label}
      (hc : L a (0,c) = missing a) (hd : L e (0,d) = missing e) : c ≠ d := by
    rintro rfl
    have hs := (by decide : ∀ a : Axis, ((![2,2,1] : Axis → Label) a).val < 3)
    have ha : (L a (0,c)).val < 3 := hc.symm ▸ hs a
    have he : (L e (0,c)).val < 3 := hd.symm ▸ hs e
    exact outerColNoBlock 0 c (hhigh a c hc) (blockPair hA hB hae ha he)
  exact ⟨c₀, c₁, c₂, hhigh 0 c₀ h₀, hhigh 1 c₁ h₁, hhigh 2 c₂ h₂,
    hne (by decide) h₀ h₁, hne (by decide) h₀ h₂, hne (by decide) h₁ h₂, h₀, h₁, h₂⟩

private theorem farResidual {L : Levels} (pt : Label → Point) (S : Finset Label)
    (P : Label → Prop) [DecidablePred P] (hDisjoint : ∀ i ∈ S, ¬ P i)
    (hFixed : ∀ i ∈ S, IsFar L (pt i))
    (hSupport : ∀ i, IsFar L (pt i) → i ∈ S ∨ P i) :
    (indices (fun i => IsFar L (pt i))).card =
      S.card + (indices (fun i => P i ∧ IsFar L (pt i))).card := by
  have hu : indices (fun i => IsFar L (pt i)) =
      S ∪ indices (fun i => P i ∧ IsFar L (pt i)) := by
    ext i
    rw [memIndices, Finset.mem_union, memIndices]
    constructor
    · intro h
      exact (hSupport i h).imp_right (fun hp => ⟨hp, h⟩)
    · exact fun h => h.elim (hFixed i) And.right
  rw [hu, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun i hi hj => hDisjoint i hi (memIndices.mp hj).1)

private theorem colSixCount {L : Levels} (hA : IsArray L) (hB : HasBlock L) :
    (Finset.univ.filter (fun b : Label => (b = 1 ∨ b = 3 ∨ b = 4) ∧ IsFar L (b, 6))).card = 1 := by
  have ht := farLineCount hA hB (fun r => (r,6)) (fun a => colBij hA a 6)
  rw [show (indices (fun r => OnBlock (r,6))).card = 1 by decide] at ht
  have hr := farResidual (L := L) (fun r => (r,6)) {0,2} (fun r => r = 1 ∨ r = 3 ∨ r = 4)
    (by decide) ?_ ?_
  · rw [ht, show ({0,2} : Finset Label).card = 2 by decide] at hr
    exact Nat.add_left_cancel (show 2 + _ = 2 + 1 from hr.symm)
  · intro r hr
    rcases (show r = 0 ∨ r = 2 by simpa using hr) with rfl | rfl
    · exact rowZeroFar hA hB 6 (by decide)
    · exact rowTwoFar hA hB 6 (by decide)
  · intro r hr
    have h5 : r ≠ 5 := by
      rintro rfl
      exact farOffBlock hB hr ⟨8, rfl⟩
    have hlt : r.val < 6 := by
      by_contra hh
      exact armNotFar (outerRowArm hA hB r 6 (Nat.le_of_not_gt hh) (by decide)) hr
    exact (by decide : ∀ r : Label, r ≠ 5 → r.val < 6 →
      r ∈ ({0,2} : Finset Label) ∨ r = 1 ∨ r = 3 ∨ r = 4) r h5 hlt

private theorem colThreeCount {L : Levels} (hA : IsArray L) (hB : HasBlock L) :
    (Finset.univ.filter (fun b : Label => (b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5) ∧ IsFar L (b, 3))).card = 2 := by
  have ht := farLineCount hA hB (fun r => (r,3)) (fun a => colBij hA a 3)
  rw [show (indices (fun r => OnBlock (r,3))).card = 1 by decide] at ht
  have hr := farResidual (L := L) (fun r => (r,3)) {0} (fun r => r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5)
    (by decide) ?_ ?_
  · rw [ht, Finset.card_singleton] at hr
    exact Nat.add_left_cancel (show 1 + _ = 1 + 2 from hr.symm)
  · intro r hr
    rw [Finset.mem_singleton.mp hr]
    exact rowZeroFar hA hB 3 (by decide)
  · intro r hr
    have h2 : r ≠ 2 := by
      rintro rfl
      exact farOffBlock hB hr ⟨3, rfl⟩
    have hlt : r.val < 6 := by
      by_contra hh
      exact armNotFar (outerRowArm hA hB r 3 (Nat.le_of_not_gt hh) (by decide)) hr
    exact (by decide : ∀ r : Label, r ≠ 2 → r.val < 6 →
      r ∈ ({0} : Finset Label) ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5) r h2 hlt

private theorem rowOneCount {L : Levels} (hA : IsArray L) (hB : HasBlock L) :
    (Finset.univ.filter (fun c : Label => (c = 0 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) ∧ IsFar L (1, c))).card = 3 := by
  have ht := farLineCount hA hB (fun c => (1,c)) (fun a => rowBij hA a 1)
  rw [show (indices (fun c => OnBlock (1,c))).card = 1 by decide] at ht
  have hr := farResidual (L := L) (fun c => (1,c)) ∅
    (fun c => c = 0 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6)
    (by decide) (by simp) ?_
  · simpa using hr.symm.trans ht
  · intro c hc
    have h1 : c ≠ 1 := by
      rintro rfl
      exact farOffBlock hB hc ⟨1, rfl⟩
    have hlt : c.val < 7 := by
      by_contra hh
      exact armNotFar (outerColArm hA hB 1 c (by decide) (Nat.le_of_not_gt hh)) hc
    exact Or.inr ((by decide : ∀ c : Label, c ≠ 1 → c.val < 7 →
      c = 0 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) c h1 hlt)
private theorem pinColumns (c₀ c₁ c₂ : Label)
    (h₀ : 7 ≤ c₀.val) (h₁ : 7 ≤ c₁.val) (h₂ : 7 ≤ c₂.val)
    (h₀₁ : c₀ ≠ c₁) (h₀₂ : c₀ ≠ c₂) (h₁₂ : c₁ ≠ c₂) :
    ∃ κ : Equiv.Perm Label, (∀ c : Label, c.val ≤ 6 → κ c = c) ∧
      κ 7 = c₀ ∧ κ 8 = c₁ ∧ κ 9 = c₂ := by
  let v : Fin 3 → Label := ![c₀, c₁, c₂]
  have hv (i : Fin 3) : 7 ≤ (v i).val := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  have hvi : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h₀₁ hij).elim
    · exact (h₀₂ hij).elim
    · exact (h₀₁ hij.symm).elim
    · rfl
    · exact (h₁₂ hij).elim
    · exact (h₀₂ hij.symm).elim
    · exact (h₁₂ hij.symm).elim
    · rfl
  let f (i : Fin 3) : Fin 3 := ⟨(v i).val - 7, by
    have := (v i).isLt
    omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply hvi
    apply Fin.ext
    have he := congrArg Fin.val hij
    change (v i).val - 7 = (v j).val - 7 at he
    have := hv i
    have := hv j
    omega
  let e : Fin 3 ↪ Label := Fin.natAddEmb 7
  let θ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let κ := θ.viaFintypeEmbedding e
  have hmap (i : Fin 3) : κ (e i) = v i := by
    change θ.viaFintypeEmbedding e (e i) = v i
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
    apply Fin.ext
    change 7 + ((v i).val - 7) = (v i).val
    have := hv i
    omega
  refine ⟨κ, ?_, hmap 0, hmap 1, hmap 2⟩
  intro c hc
  apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨i, hi⟩
  have he := congrArg Fin.val hi
  change 7 + i.val = c.val at he
  omega

private theorem sortRows {L : Levels} (hA : IsArray L) :
    ∃ ρ : Equiv.Perm Label, (∀ b : Label, b.val ≤ 5 → ρ b = b) ∧
      (L 0 (ρ 6, 1)).val < (L 0 (ρ 7, 1)).val ∧
      (L 0 (ρ 7, 1)).val < (L 0 (ρ 8, 1)).val ∧
      (L 0 (ρ 8, 1)).val < (L 0 (ρ 9, 1)).val := by
  let e : Fin 4 ↪ Label := Fin.natAddEmb 6
  let f (i : Fin 4) : Label := L 0 (e i, 1)
  let θ := Tuple.sort f
  let ρ := θ.viaFintypeEmbedding e
  have hf : Function.Injective f := (colBij hA 0 1).1.comp e.injective
  have hmono : StrictMono (f ∘ θ) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp θ.injective)
  have hvalue (i : Fin 4) : L 0 (ρ (e i), 1) = (f ∘ θ) i := by
    change L 0 (θ.viaFintypeEmbedding e (e i), 1) = _
    exact congrArg (fun b => L 0 (b,1))
      (Equiv.Perm.viaFintypeEmbedding_apply_image θ e i)
  have hlt {i j : Fin 4} (hij : i < j) :
      (L 0 (ρ (e i), 1)).val < (L 0 (ρ (e j), 1)).val := by
    rw [hvalue, hvalue]
    exact hmono hij
  refine ⟨ρ, ?_, hlt (show (0 : Fin 4) < 1 by decide),
    hlt (show (1 : Fin 4) < 2 by decide), hlt (show (2 : Fin 4) < 3 by decide)⟩
  intro b hb
  apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨i, hi⟩
  have he := congrArg Fin.val hi
  change 6 + i.val = b.val at he
  omega

private abbrev rowReference (a : Axis) : Label → Label :=
  ![4, 3, z3Val 2 a, z3Val 3 a, 5, z3Val 7 a, 6, 7, 8, 9]

private theorem rowReference_inj : ∀ a : Axis, Function.Injective (rowReference a) := by
  intro a
  have h : ∀ (a : Axis) (c d : Label), rowReference a c = rowReference a d → c = d := by decide
  exact h a

private theorem rowReference_anchor : ∀ (a : Axis) (x : Fin 9),
    (s3Block56 x).1 = 2 → rowReference a (s3Block56 x).2 = z3Val x a := by decide

private theorem rowTwoSmall : ∀ (a : Axis) (v : Label), v.val < 3 →
    ∃ x : Fin 9, (s3Block56 x).1 = 2 ∧ z3Val x a = v := by decide

private theorem anchor_active : ∀ x : Fin 9,
    (s3Block56 x).1.val ≤ 5 ∧ (s3Block56 x).2.val ≤ 6 := by decide

private theorem anchor_small : ∀ (x : Fin 9) (a : Axis), (z3Val x a).val < 3 := by decide

private theorem rowReference_diag : ∀ a : Axis,
    rowReference a 1 = 3 ∧ rowReference a 0 = 4 ∧ rowReference a 4 = 5 ∧
    rowReference a 6 = 6 ∧ rowReference a 7 = 7 ∧ rowReference a 8 = 8 ∧
    rowReference a 9 = 9 := by decide

private theorem diagDistinct {L : Levels} (hA : IsArray L) (hB : HasBlock L)
    (hD : Row2Diag L) (p : Point) (hr : p.1 ≠ 2)
    (hp : ∀ x : Fin 9, p ≠ s3Block56 x) (a e : Axis) (hae : a ≠ e) : L a p ≠ L e p := by
  intro he
  by_cases hs : (L a p).val < 3
  · obtain ⟨x, hx⟩ := blockPair hA hB hae hs (he ▸ hs)
    exact hp x hx
  let v := L a p
  have hv : 3 ≤ v.val := Nat.le_of_not_gt hs
  have hcols : ∀ t : Label, 3 ≤ t.val →
      t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by decide
  have hfind : ∃ c : Label, L a (2,c) = v ∧ L e (2,c) = v := by
    rcases hcols v hv with h | h | h | h | h | h | h <;> rw [h]
    · exact ⟨1, (hD a).1, (hD e).1⟩
    · exact ⟨0, (hD a).2.1, (hD e).2.1⟩
    · exact ⟨4, (hD a).2.2.1, (hD e).2.2.1⟩
    · exact ⟨6, (hD a).2.2.2.1, (hD e).2.2.2.1⟩
    · exact ⟨7, (hD a).2.2.2.2.1, (hD e).2.2.2.2.1⟩
    · exact ⟨8, (hD a).2.2.2.2.2.1, (hD e).2.2.2.2.2.1⟩
    · exact ⟨9, (hD a).2.2.2.2.2.2, (hD e).2.2.2.2.2.2⟩
  obtain ⟨c, hc, hc'⟩ := hfind
  have hpc : p = (2,c) := (hA.2.2 a e hae).1 (Prod.ext hc.symm (he.symm.trans hc'.symm))
  exact hr (congrArg Prod.fst hpc)

private theorem normalize {L : Levels} (hA : IsArray L) (hB : HasBlock L) :
    ∃ L' : Levels, Norm56Base L' ∧
      (∀ b c : Label, b.val ≤ 5 → c.val ≤ 6 → (IsFar L' (b,c) ↔ IsFar L (b,c))) := by
  obtain ⟨c₀, c₁, c₂, h₀, h₁, h₂, h₀₁, h₀₂, h₁₂, ha₀, ha₁, ha₂⟩ := rowZeroArms hA hB
  obtain ⟨κ, hκ, hκ₀, hκ₁, hκ₂⟩ := pinColumns c₀ c₁ c₂ h₀ h₁ h₂ h₀₁ h₀₂ h₁₂
  let M := isotopy L (Equiv.refl _) (fun _ => Equiv.refl _) (Equiv.refl _) κ
  have hMA : IsArray M := isotopyArray hA _ _ _ _
  have hMB : HasBlock M := by
    intro x a
    change L a ((s3Block56 x).1, κ (s3Block56 x).2) = _
    rw [hκ _ (anchor_active x).2]
    exact hB x a
  let R (a : Axis) := Equiv.ofBijective (fun c => M a (2,c)) (rowBij hMA a 2)
  let Q (a : Axis) := Equiv.ofBijective (rowReference a)
    (Finite.injective_iff_bijective.mp (rowReference_inj a))
  let π (a : Axis) : Equiv.Perm Label := (R a).symm.trans (Q a)
  have hπrow (a : Axis) (c : Label) : π a (M a (2,c)) = rowReference a c := by
    change rowReference a ((R a).symm ((R a) c)) = rowReference a c
    rw [Equiv.symm_apply_apply]
  have hπfix (a : Axis) (v : Label) (hv : v.val < 3) : π a v = v := by
    obtain ⟨x, hx, hxv⟩ := rowTwoSmall a v hv
    have he : M a (2,(s3Block56 x).2) = v := by
      rw [← hx]
      exact (hMB x a).trans hxv
    exact (congrArg (π a) he.symm).trans
      ((hπrow a _).trans ((rowReference_anchor a x hx).trans hxv))
  have hπfar (a : Axis) (v : Label) : 3 ≤ (π a v).val ↔ 3 ≤ v.val := by
    constructor
    · intro h
      by_contra hh
      rw [hπfix a v (Nat.lt_of_not_ge hh)] at h
      exact hh h
    · intro h
      by_contra hh
      have hs := Nat.lt_of_not_ge hh
      have he : π a v = v := (π a).injective (hπfix a (π a v) hs)
      rw [he] at hs
      exact (Nat.not_lt_of_ge h) hs
  let N := isotopy M (Equiv.refl _) π (Equiv.refl _) (Equiv.refl _)
  have hNA : IsArray N := isotopyArray hMA _ _ _ _
  obtain ⟨ρ, hρ, hs₁, hs₂, hs₃⟩ := sortRows hNA
  let J := isotopy L (Equiv.refl _) π ρ κ
  have hJA : IsArray J := isotopyArray hA _ _ _ _
  have hJB : HasBlock J := by
    intro x a
    change π a (L a (ρ (s3Block56 x).1, κ (s3Block56 x).2)) = _
    rw [hρ _ (anchor_active x).1, hκ _ (anchor_active x).2]
    change π a (L a (s3Block56 x)) = _
    rw [hB x a, hπfix _ _ (anchor_small x a)]
  have hJD : Row2Diag J := by
    have hrow (a : Axis) (c : Label) : J a (2,c) = rowReference a c := by
      change π a (L a (ρ 2, κ c)) = _
      rw [hρ 2 (by decide)]
      exact hπrow a c
    intro a
    simpa only [hrow] using rowReference_diag a
  have hJ₀ : J 0 (0,7) = 2 := by
    change π 0 (L 0 (ρ 0, κ 7)) = 2
    rw [hρ 0 (by decide), hκ₀, ha₀, hπfix 0 2 (by decide)]
  have hJ₁ : J 1 (0,8) = 2 := by
    change π 1 (L 1 (ρ 0, κ 8)) = 2
    rw [hρ 0 (by decide), hκ₁, ha₁, hπfix 1 2 (by decide)]
  have hJ₂ : J 2 (0,9) = 1 := by
    change π 2 (L 2 (ρ 0, κ 9)) = 1
    rw [hρ 0 (by decide), hκ₂, ha₂, hπfix 2 1 (by decide)]
  refine ⟨J, ⟨hJA, hJB, hJD, hJ₀, hJ₁, hJ₂, hs₁, hs₂, hs₃, ?_⟩, ?_⟩
  · intro p hr hp
    exact ⟨diagDistinct hJA hJB hJD p hr hp 0 1 (by decide),
      diagDistinct hJA hJB hJD p hr hp 0 2 (by decide),
      diagDistinct hJA hJB hJD p hr hp 1 2 (by decide)⟩
  · intro b c hb hc
    have h := isotopyFar L (Equiv.refl _) π ρ κ hπfar (b,c)
    simpa only [hρ b hb, hκ c hc] using h


private abbrev axisPerm (k : Fin 3) : Equiv.Perm Axis :=
  ![Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1] k

private abbrev rowPerm (k : Fin 3) : Equiv.Perm Label :=
  ![Equiv.swap 1 3, Equiv.swap 1 4, Equiv.swap 3 4] k

private abbrev colPerm (k : Fin 3) : Equiv.Perm Label :=
  ![(Equiv.swap 0 4).trans (Equiv.swap 2 3),
    (Equiv.swap 0 4).trans (Equiv.swap 3 5),
    (Equiv.swap 0 4).trans (Equiv.swap 2 5)] k

private abbrev smallCycle : Equiv.Perm Label :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private abbrev symbolPerm (k : Fin 3) (a : Axis) : Equiv.Perm Label :=
  ![![Equiv.swap 0 1, smallCycle.symm, smallCycle],
    ![smallCycle.symm, Equiv.swap 0 1, smallCycle],
    ![Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 0 2]] k a

private abbrev blockPerm (k : Fin 3) (x : Fin 9) : Fin 9 :=
  ![![4,5,3,2,0,1,6,7,8], ![4,6,2,7,0,5,1,3,8], ![4,1,7,3,0,6,5,2,8]] k x

private theorem perm_block_coords : ∀ (k : Fin 3) (x : Fin 9),
    (rowPerm k (s3Block56 x).1, colPerm k (s3Block56 x).2) = s3Block56 (blockPerm k x) := by
  decide

private theorem perm_block_values : ∀ (k : Fin 3) (x : Fin 9) (a : Axis),
    symbolPerm k a (z3Val (blockPerm k x) (axisPerm k a)) = z3Val x a := by
  decide

private theorem perm_far_labels : ∀ (k : Fin 3) (a : Axis) (v : Label),
    3 ≤ (symbolPerm k a v).val ↔ 3 ≤ v.val := by
  decide

private abbrev act (L : Levels) (k : Fin 3) : Levels :=
  isotopy L (axisPerm k) (symbolPerm k) (rowPerm k) (colPerm k)

private theorem act_array {L : Levels} (hA : IsArray L) (k : Fin 3) :
    IsArray (act L k) :=
  isotopyArray hA _ _ _ _

private theorem act_block {L : Levels} (hB : HasBlock L) (k : Fin 3) :
    HasBlock (act L k) := by
  intro x a
  change symbolPerm k a (L (axisPerm k a)
    (rowPerm k (s3Block56 x).1, colPerm k (s3Block56 x).2)) = z3Val x a
  rw [perm_block_coords, hB]
  exact perm_block_values k x a

private theorem act_far (L : Levels) (k : Fin 3) (p : Point) :
    IsFar (act L k) p ↔ IsFar L (rowPerm k p.1, colPerm k p.2) :=
  isotopyFar L _ _ _ _ (perm_far_labels k) p

private abbrev OrbitPattern (F : Point → Prop) : Prop :=
  (F (1, 3) ∧ F (3, 3) ∧ ¬ F (4, 3) ∧ ¬ F (5, 3)) ∨
  (F (1, 3) ∧ F (5, 3) ∧ ¬ F (3, 3) ∧ ¬ F (4, 3) ∧ ¬ F (1, 4) ∧ ¬ F (1, 5)) ∨
  (F (3, 3) ∧ F (4, 3) ∧ ¬ F (1, 3) ∧ ¬ F (5, 3) ∧
    (F (1, 0) ∨ (F (1, 2) ∧ F (1, 5)))) ∨
  (F (3, 3) ∧ F (5, 3) ∧ ¬ F (1, 3) ∧ ¬ F (4, 3))

private theorem orbit_of_pattern {L : Levels} :
    OrbitPattern (IsFar L) → Orb1 L ∨ Orb2 L ∨ Orb3 L ∨ Orb4 L := by
  intro h
  simpa only [OrbitPattern, Orb1, Orb2, Orb3, Orb4, arm_not_far] using h

private theorem count_insert {α : Type} [DecidableEq α] (P : α → Prop) [DecidablePred P]
    {x : α} {s : Finset α} (hx : x ∉ s) :
    ((insert x s).filter P).card = (if P x then 1 else 0) + (s.filter P).card := by
  by_cases hp : P x
  · have hf : x ∉ s.filter P := fun h => hx (Finset.mem_filter.mp h).1
    simp [Finset.filter_insert, hp, Finset.card_insert_of_notMem hf, Nat.add_comm]
  · simp [Finset.filter_insert, hp]

private theorem orbit_count {S : Finset Label} (P Q : Label → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ x, P x ↔ x ∈ S) :
    (Finset.univ.filter (fun x => P x ∧ Q x)).card = (S.filter Q).card := by
  congr 1
  ext x
  simp [h]

private theorem orbitPattern (F : Point → Prop) [DecidablePred F] (h6 : F (1, 6))
    (hc : (Finset.univ.filter (fun b : Label => (b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5) ∧ F (b, 3))).card = 2)
    (hr : (Finset.univ.filter (fun c : Label =>
      (c = 0 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) ∧ F (1, c))).card = 3) :
    OrbitPattern F ∨
      OrbitPattern (fun p => F (Equiv.swap (3 : Label) 4 p.1,
        ((Equiv.swap (0 : Label) 4).trans (Equiv.swap 2 5)) p.2)) := by
  rw [orbit_count (S := {1, 3, 4, 5}) _ _ (by
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton])] at hc
  rw [orbit_count (S := {0, 2, 3, 4, 5, 6}) _ _ (by
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton])] at hr
  simp only [count_insert _ (by decide : (1 : Label) ∉ ({3, 4, 5} : Finset Label)),
    count_insert _ (by decide : (3 : Label) ∉ ({4, 5} : Finset Label)),
    count_insert _ (by decide : (4 : Label) ∉ ({5} : Finset Label))] at hc
  simp only [count_insert _ (by decide : (0 : Label) ∉ ({2, 3, 4, 5, 6} : Finset Label)),
    count_insert _ (by decide : (2 : Label) ∉ ({3, 4, 5, 6} : Finset Label)),
    count_insert _ (by decide : (3 : Label) ∉ ({4, 5, 6} : Finset Label)),
    count_insert _ (by decide : (4 : Label) ∉ ({5, 6} : Finset Label)),
    count_insert _ (by decide : (5 : Label) ∉ ({6} : Finset Label))] at hr
  simp [Finset.filter_singleton, h6] at hr
  have htwo : F (1, 3) → (¬ F (1, 4) ∧ ¬ F (1, 5)) ∨ (¬ F (1, 0) ∧ ¬ F (1, 2)) := by
    intro h13
    by_cases h10 : F (1, 0) <;> by_cases h12 : F (1, 2) <;>
      by_cases h14 : F (1, 4) <;> by_cases h15 : F (1, 5) <;>
      simp [h13, h10, h12, h14, h15] at hr ⊢
  have hone : ¬ F (1, 3) → F (1, 0) ∨ F (1, 4) ∨ (F (1, 2) ∧ F (1, 5)) := by
    intro h13
    by_cases h10 : F (1, 0) <;> by_cases h12 : F (1, 2) <;>
      by_cases h14 : F (1, 4) <;> by_cases h15 : F (1, 5) <;>
      simp [h13, h10, h12, h14, h15] at hr ⊢
  by_cases h13 : F (1, 3) <;> by_cases h33 : F (3, 3) <;>
    by_cases h43 : F (4, 3) <;> by_cases h53 : F (5, 3) <;>
    simp [h13, h33, h43, h53, Finset.filter_singleton] at hc
  · exact Or.inl (Or.inl ⟨h13, h33, h43, h53⟩)
  · exact Or.inr (Or.inl ⟨h13, h43, h33, h53⟩)
  · rcases htwo h13 with h | h
    · exact Or.inl (Or.inr (Or.inl ⟨h13, h53, h33, h43, h.1, h.2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h13, h53, h43, h33, h.1, h.2⟩))
  · rcases hone h13 with h | h | h
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h33, h43, h13, h53, Or.inl h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h43, h33, h13, h53, Or.inl h⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h33, h43, h13, h53, Or.inr h⟩)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨h33, h53, h13, h43⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h43, h53, h13, h33⟩)))

private theorem unique_six {L : Levels} (hA : IsArray L) (hB : HasBlock L) :
    ∃ r : Label, (r = 1 ∨ r = 3 ∨ r = 4) ∧ IsFar L (r, 6) ∧
      ∀ s : Label, (s = 1 ∨ s = 3 ∨ s = 4) → IsFar L (s, 6) → s = r := by
  classical
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (colSixCount hA hB)
  have hm : r ∈ Finset.univ.filter
      (fun b : Label => (b = 1 ∨ b = 3 ∨ b = 4) ∧ IsFar L (b, 6)) :=
    hr.symm ▸ Finset.mem_singleton_self r
  have h := (Finset.mem_filter.mp hm).2
  refine ⟨r, h.1, h.2, ?_⟩
  intro s hs hf
  have hm' : s ∈ Finset.univ.filter
      (fun b : Label => (b = 1 ∨ b = 3 ∨ b = 4) ∧ IsFar L (b, 6)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hf⟩
  rw [hr] at hm'
  exact Finset.mem_singleton.mp hm'

private theorem place_six {L : Levels} (hA : IsArray L) (hB : HasBlock L) :
    ∃ K : Levels, IsArray K ∧ HasBlock K ∧ IsFar K (1, 6) := by
  obtain ⟨r, hr, hf, _⟩ := unique_six hA hB
  rcases hr with rfl | rfl | rfl
  · exact ⟨L, hA, hB, hf⟩
  · exact ⟨act L 0, act_array hA 0, act_block hB 0, (act_far L 0 (1, 6)).2 hf⟩
  · exact ⟨act L 1, act_array hA 1, act_block hB 1, (act_far L 1 (1, 6)).2 hf⟩

private theorem place_orbit {L : Levels} (hA : IsArray L) (hB : HasBlock L)
    (hF : IsFar L (1, 6)) :
    ∃ K : Levels, IsArray K ∧ HasBlock K ∧ IsFar K (1, 6) ∧ OrbitPattern (IsFar K) := by
  rcases orbitPattern (IsFar L) hF (colThreeCount hA hB) (rowOneCount hA hB) with hp | hp
  · exact ⟨L, hA, hB, hF, hp⟩
  · refine ⟨act L 2, act_array hA 2, act_block hB 2, (act_far L 2 (1, 6)).2 hF, ?_⟩
    have h : IsFar (act L 2) =
        (fun p => IsFar L (Equiv.swap (3 : Label) 4 p.1,
          ((Equiv.swap (0 : Label) 4).trans (Equiv.swap 2 5)) p.2)) := by
      funext p
      exact propext (act_far L 2 p)
    rwa [h]

private theorem four_orbits {L : Levels} (hA : IsArray L) (hB : HasBlock L) :
    ∃ N : Levels, Norm56 N ∧ (Orb1 N ∨ Orb2 N ∨ Orb3 N ∨ Orb4 N) := by
  obtain ⟨K, hkA, hkB, hkF⟩ := place_six hA hB
  obtain ⟨J, hjA, hjB, hjF, hjP⟩ := place_orbit hkA hkB hkF
  obtain ⟨N, hn, hfar⟩ := normalize hjA hjB
  have hF : IsFar N (1, 6) := (hfar 1 6 (by decide) (by decide)).2 hjF
  obtain ⟨r, _, _, hu⟩ := unique_six hn.1 hn.2.1
  have hr := hu 1 (by decide) hF
  have h3 : IsArm N (3, 6) := arm_not_far.2 (fun h => by
    have he : (3 : Label) = 1 := (hu 3 (by decide) h).trans hr.symm
    exact (by decide : (3 : Label) ≠ 1) he)
  have h4 : IsArm N (4, 6) := arm_not_far.2 (fun h => by
    have he : (4 : Label) = 1 := (hu 4 (by decide) h).trans hr.symm
    exact (by decide : (4 : Label) ≠ 1) he)
  refine ⟨N, ⟨hn, hF, h3, h4⟩, orbit_of_pattern ?_⟩
  simpa only [OrbitPattern, hfar 1 3 (by decide) (by decide),
    hfar 3 3 (by decide) (by decide), hfar 4 3 (by decide) (by decide),
    hfar 5 3 (by decide) (by decide), hfar 1 4 (by decide) (by decide),
    hfar 1 5 (by decide) (by decide), hfar 1 0 (by decide) (by decide),
    hfar 1 2 (by decide) (by decide)] using hjP

private theorem vertical
    (h1 : ¬ ∃ L : Levels, Norm56 L ∧ Orb1 L)
    (h2 : ¬ ∃ L : Levels, Norm56 L ∧ Orb2 L)
    (h3 : ¬ ∃ L : Levels, Norm56 L ∧ Orb3 L)
    (h4 : ¬ ∃ L : Levels, Norm56 L ∧ Orb4 L) :
    ¬ ∃ L : Levels, IsArray L ∧ HasBlock L := by
  rintro ⟨L, hA, hB⟩
  obtain ⟨N, hN, h | h | h | h⟩ := four_orbits hA hB
  · exact h1 ⟨N, hN, h⟩
  · exact h2 ⟨N, hN, h⟩
  · exact h3 ⟨N, hN, h⟩
  · exact h4 ⟨N, hN, h⟩

end MolsTenVertical

theorem Conjectures.MolsTen.S3TriplePairVerticalEliminator : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let z3Val : Fin 9 → Axis → Label := fun x =>
    ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
      ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let s3Block56 : Fin 9 → Point := ![(0,0),(1,1),(2,2),(2,3),(0,4),(3,1),(4,1),(2,5),(5,6)]
  let IsFar : Levels → Point → Prop := fun L p =>
    3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val
  let IsArm : Levels → Point → Prop := fun L p =>
    (L 0 p).val < 3 ∨ (L 1 p).val < 3 ∨ (L 2 p).val < 3
  let Row2Diag : Levels → Prop := fun L =>
    ∀ a : Axis,
      L a (2, 1) = 3 ∧ L a (2, 0) = 4 ∧ L a (2, 4) = 5 ∧ L a (2, 6) = 6 ∧
      L a (2, 7) = 7 ∧ L a (2, 8) = 8 ∧ L a (2, 9) = 9
  let Norm56Base : Levels → Prop := fun L =>
    IsArray L ∧
    (∀ x : Fin 9, ∀ a : Axis, L a (s3Block56 x) = z3Val x a) ∧
    Row2Diag L ∧
    L 0 (0, 7) = 2 ∧ L 1 (0, 8) = 2 ∧ L 2 (0, 9) = 1 ∧
    (L 0 (6, 1)).val < (L 0 (7, 1)).val ∧
    (L 0 (7, 1)).val < (L 0 (8, 1)).val ∧
    (L 0 (8, 1)).val < (L 0 (9, 1)).val ∧
    (∀ p : Point, p.1 ≠ 2 → (∀ x : Fin 9, p ≠ s3Block56 x) →
      L 0 p ≠ L 1 p ∧ L 0 p ≠ L 2 p ∧ L 1 p ≠ L 2 p)
  let Norm56 : Levels → Prop := fun L =>
    Norm56Base L ∧ IsFar L (1, 6) ∧ IsArm L (3, 6) ∧ IsArm L (4, 6)
  let Orb1 : Levels → Prop := fun L => IsFar L (1, 3) ∧ IsFar L (3, 3) ∧ IsArm L (4, 3) ∧ IsArm L (5, 3)
  let Orb2 : Levels → Prop := fun L => IsFar L (1, 3) ∧ IsFar L (5, 3) ∧ IsArm L (3, 3) ∧ IsArm L (4, 3) ∧ IsArm L (1, 4) ∧ IsArm L (1, 5)
  let Orb3 : Levels → Prop := fun L => IsFar L (3, 3) ∧ IsFar L (4, 3) ∧ IsArm L (1, 3) ∧ IsArm L (5, 3) ∧ (IsFar L (1, 0) ∨ (IsFar L (1, 2) ∧ IsFar L (1, 5)))
  let Orb4 : Levels → Prop := fun L => IsFar L (3, 3) ∧ IsFar L (5, 3) ∧ IsArm L (1, 3) ∧ IsArm L (4, 3)
  exact ((¬ ∃ L : Levels, Norm56 L ∧ Orb1 L) →
    (¬ ∃ L : Levels, Norm56 L ∧ Orb2 L) →
    (¬ ∃ L : Levels, Norm56 L ∧ Orb3 L) →
    (¬ ∃ L : Levels, Norm56 L ∧ Orb4 L) →
    (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 9, ∀ a : Axis, L a (s3Block56 x) = z3Val x a))) := by
  exact MolsTenVertical.vertical
