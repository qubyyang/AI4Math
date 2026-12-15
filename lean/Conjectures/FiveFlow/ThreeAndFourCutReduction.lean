import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace FiveFlowCutProof

noncomputable section
open Classical

abbrev K := ZMod 5

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def spike {V : Type} (v : V) (c : K) (x : V) : K := if v = x then c else 0

def bi {V E : Type} [Fintype E] (t h : E → V) (f : E → K) (x : V) : K :=
  ∑ e, (spike (t e) (f e) x - spike (h e) (f e) x)

def full {V E : Type} [Fintype E] (t h : E → V) : Prop :=
  ∃ f : E → K, (∀ v, bi t h f v = 0) ∧ ∀ e, f e ≠ 0

def cut {V E : Type} [Fintype E] (t h : E → V) (S : Finset V) : ℕ :=
  ∑ e, if ¬(t e ∈ S ↔ h e ∈ S) then 1 else 0

def closed {V E : Type} [Fintype E] (t h : E → V) : Prop :=
  ∀ S, cut t h S ≠ 1

def deg {V E : Type} [Fintype E] (t h : E → V) (v : V) : ℕ :=
  ∑ e, ((if t e = v then 1 else 0) + (if h e = v then 1 else 0))

def cubic {V E : Type} [Fintype E] (t h : E → V) : Prop :=
  ∀ v, deg t h v = 3

def patch {V E I : Type} [Fintype E] [Fintype I]
    (t h : E → V) (p : I → V) (b : I → K) : Prop :=
  ∃ f : E → K, (∀ e, f e ≠ 0) ∧
    ∀ v, bi t h f v = ∑ i, spike (p i) (b i) v

theorem patch_neg {V E I : Type} [Fintype E] [Fintype I]
    {t h : E → V} {p : I → V} {b : I → K} (H : patch t h p b) :
    patch t h p (fun i => -b i) := by
  obtain ⟨f, hn, hf⟩ := H
  refine ⟨fun e => -f e, fun e => neg_ne_zero.mpr (hn e), fun v => ?_⟩
  have sp (x : V) (c : K) : spike x (-c) v = -spike x c v := by
    by_cases hx : x = v <;> simp [spike, hx]
  calc
    bi t h (fun e => -f e) v = -bi t h f v := by
      simp only [bi, sp, ← sum_neg_distrib]
      apply sum_congr rfl
      intro e _
      ring
    _ = ∑ i, spike (p i) (-b i) v := by rw [hf]; simp only [sp, sum_neg_distrib]

theorem sum_spike {V : Type} [Fintype V] (v : V) (c : K) :
    ∑ x, spike v c x = c := by
  simp [spike]

theorem patch_sum {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    {t h : E → V} {p : I → V} {b : I → K} (H : patch t h p b) :
    ∑ i, b i = 0 := by
  obtain ⟨f, _, hf⟩ := H
  have H := congrArg (fun g : V → K => ∑ v, g v) (funext hf)
  change (∑ v, bi t h f v) = ∑ v, ∑ i, spike (p i) (b i) v at H
  simp only [bi, Finset.sum_comm (s := (univ : Finset V)),
    Finset.sum_sub_distrib, sum_spike, sub_self] at H
  exact H.symm

def count {I : Type} [Fintype I] (p : I → Prop) : ℕ :=
  ∑ i, if p i then 1 else 0

theorem count_eq {I : Type} [Fintype I] (p : I → Prop) :
    count p = (univ.filter p).card := by
  rw [card_eq_sum_ones, sum_filter]
  rfl

theorem count_mono {I : Type} [Fintype I] {p q : I → Prop}
    (H : ∀ i, p i → q i) : count p ≤ count q := by
  simp only [count_eq]
  exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _, H i (mem_filter.mp hi).2⟩)

theorem count_add_compl {I : Type} [Fintype I] (p : I → Prop) :
    count p + count (fun i => ¬ p i) = Fintype.card I := by
  unfold count
  rw [← sum_add_distrib, ← card_univ]
  conv_rhs => rw [card_eq_sum_ones]
  apply sum_congr rfl
  intro i _
  by_cases hi : p i <;> simp [hi]

theorem cut_eq {V E : Type} [Fintype E] (t h : E → V) (S : Finset V) :
    cut t h S = (univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))).card :=
  by
    rw [card_eq_sum_ones, sum_filter]
    unfold cut
    congr

theorem deg_eq {V E : Type} [Fintype E] (t h : E → V) (v : V) :
    deg t h v = (univ.filter (fun e => t e = v)).card +
      (univ.filter (fun e => h e = v)).card := by
  unfold deg
  rw [sum_add_distrib]
  exact congrArg₂ (· + ·) (count_eq _) (count_eq _)

def gT {V W E F I : Type} (t : E → V) (u : F → W) (p : I → V) :
    E ⊕ (F ⊕ I) → V ⊕ W :=
  Sum.elim (Sum.inl ∘ t) (Sum.elim (Sum.inr ∘ u) (Sum.inl ∘ p))

def gH {V W E F I : Type} (h : E → V) (w : F → W) (q : I → W) :
    E ⊕ (F ⊕ I) → V ⊕ W :=
  Sum.elim (Sum.inl ∘ h) (Sum.elim (Sum.inr ∘ w) (Sum.inr ∘ q))

section Glue
variable {V W E F I : Type} [Fintype E] [Fintype F] [Fintype I]
variable (t h : E → V) (u w : F → W) (p : I → V) (q : I → W)

theorem glue_full :
    full (gT t u p) (gH h w q) ↔
      ∃ b : I → K, (∀ i, b i ≠ 0) ∧ patch t h p b ∧ patch u w q (fun i => -b i) := by
  have left (f : E ⊕ (F ⊕ I) → K) (v : V) :
      bi (gT t u p) (gH h w q) f (Sum.inl v) =
        bi t h (fun e => f (Sum.inl e)) v +
          ∑ i, spike (p i) (f (Sum.inr (Sum.inr i))) v := by
    simp [bi, gT, gH, Fintype.sum_sum_type, spike]
    ring
  have right (f : E ⊕ (F ⊕ I) → K) (v : W) :
      bi (gT t u p) (gH h w q) f (Sum.inr v) =
        bi u w (fun e => f (Sum.inr (Sum.inl e))) v -
          ∑ i, spike (q i) (f (Sum.inr (Sum.inr i))) v := by
    simp [bi, gT, gH, Fintype.sum_sum_type, spike, sum_neg_distrib, sub_eq_add_neg]
  have sp (x v : V) (c : K) : spike x (-c) v = -spike x c v := by
    by_cases hx : x = v <;> simp [spike, hx]
  constructor
  · rintro ⟨f, hf, hn⟩
    refine ⟨fun i => -f (.inr (.inr i)), fun i => neg_ne_zero.mpr (hn _),
      ⟨fun e => f (.inl e), fun e => hn _, fun v => ?_⟩,
      ⟨fun e => f (.inr (.inl e)), fun e => hn _, fun v => ?_⟩⟩
    · have H := hf (.inl v)
      rw [left] at H
      rw [eq_neg_of_add_eq_zero_left H]
      simp only [sp, sum_neg_distrib]
    · have H := hf (.inr v)
      rw [right] at H
      simpa using sub_eq_zero.mp H
  · rintro ⟨b, hn, ⟨f, hfn, hf⟩, ⟨g, hgn, hg⟩⟩
    let j : E ⊕ (F ⊕ I) → K := Sum.elim f (Sum.elim g fun i => -b i)
    refine ⟨j, ?_, ?_⟩
    · rintro (v | v)
      · rw [left]
        change bi t h f v + (∑ i, spike (p i) (-b i) v) = 0
        rw [hf]
        simp only [sp, sum_neg_distrib, add_neg_cancel]
      · rw [right]
        exact sub_eq_zero.mpr (hg v)
    · rintro (e | e | i)
      · exact hfn e
      · exact hgn e
      · exact neg_ne_zero.mpr (hn i)

theorem glue_cut (S : Finset (V ⊕ W)) :
    cut (gT t u p) (gH h w q) S =
      count (fun e => ¬(Sum.inl (t e) ∈ S ↔ Sum.inl (h e) ∈ S)) +
      count (fun e => ¬(Sum.inr (u e) ∈ S ↔ Sum.inr (w e) ∈ S)) +
      count (fun i => ¬(Sum.inl (p i) ∈ S ↔ Sum.inr (q i) ∈ S)) := by
  unfold cut count
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [gT, gH, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Nat.add_assoc]
  congr! <;> exact congrArg (fun d => @ite ℕ _ d) (Subsingleton.elim _ _)

theorem glue_degL (v : V) :
    deg (gT t u p) (gH h w q) (.inl v) = deg t h v + count (fun i => p i = v) := by
  simp [deg, count, Fintype.sum_sum_type, gT, gH]

theorem glue_degR (v : W) :
    deg (gT t u p) (gH h w q) (.inr v) = deg u w v + count (fun i => q i = v) := by
  simp [deg, count, Fintype.sum_sum_type, gT, gH]

end Glue

section Counting
variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
variable (t h : E → V) (p : I → V)

def rhs (b : I → K) : V → K := fun v => ∑ i, spike (p i) (b i) v

def flowLinear (T : Finset E) : (E → K) →ₗ[K] (V → K) where
  toFun f v := bi t h (fun e => if e ∈ T then 0 else f e) v
  map_add' f g := by
    ext v
    simp only [bi, Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ T <;> by_cases ht : t e = v <;> by_cases hh : h e = v <;>
      simp [spike, he, ht, hh]
    ring
  map_smul' c f := by
    ext v
    simp only [bi, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ T <;> by_cases ht : t e = v <;> by_cases hh : h e = v <;>
      simp [spike, he, ht, hh]

def eqFiber (T : Finset E) (b : I → K) : Finset (E → K) :=
  univ.filter fun f => (∀ e ∈ T, f e = 0) ∧ bi t h f = rhs p b

def active (T : Finset E) (S : Finset V) : Prop :=
  ∀ e, e ∉ T → (t e ∈ S ↔ h e ∈ S)

def admissible (T : Finset E) (b : I → K) : Prop :=
  ∀ S, active t h T S → ∑ i ∈ univ.filter (fun i => p i ∈ S), b i = 0

omit [Fintype V] in
theorem sum_bi_on (f : E → K) (S : Finset V) :
    ∑ v ∈ S, bi t h f v =
      ∑ e, ((if t e ∈ S then f e else 0) - (if h e ∈ S then f e else 0)) := by
  unfold bi
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [spike, sum_sub_distrib]

omit [Fintype V] in
theorem sum_rhs_on (b : I → K) (S : Finset V) :
    ∑ v ∈ S, rhs p b v = ∑ i ∈ univ.filter (fun i => p i ∈ S), b i := by
  unfold rhs
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro i _
  simp [spike]

theorem eqFiber_nonempty (T : Finset E) (b : I → K) :
    (eqFiber t h p T b).Nonempty ↔ admissible t h p T b := by
  constructor
  · rintro ⟨f, hf⟩ S hS
    simp only [eqFiber, mem_filter, mem_univ, true_and] at hf
    rw [← sum_rhs_on, ← hf.2, sum_bi_on]
    apply sum_eq_zero
    intro e _
    by_cases he : e ∈ T
    · simp [hf.1 e he]
    · by_cases ht : t e ∈ S
      · simp [ht, (hS e he).mp ht]
      · have hh : h e ∉ S := fun hh => ht ((hS e he).mpr hh)
        simp [ht, hh]
  · intro hb
    have H : rhs p b ∈ (flowLinear t h T).range := by
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (K := K) (flowLinear t h T).range (rhs p b)).mp
      intro φ hφ
      let a : V → K := fun v => φ (spike v 1)
      have ha (e : E) (he : e ∉ T) : a (t e) = a (h e) := by
        have hf : flowLinear t h T (spike e 1) = spike (t e) 1 - spike (h e) 1 := by
          ext v
          change bi t h (fun d => if d ∈ T then 0 else spike e 1 d) v = _
          unfold bi
          rw [sum_eq_single e]
          · simp [he, spike]
          · intro d _ hd
            by_cases hdT : d ∈ T <;> simp [hdT, spike, Ne.symm hd]
          · simp
        have hz := (Submodule.mem_dualAnnihilator _).mp hφ _ ((flowLinear t h T).mem_range_self (spike e 1))
        rw [hf, map_sub] at hz
        exact sub_eq_zero.mp hz
      have sp (v : V) (c : K) : spike v c = c • spike v 1 := by
        ext x
        by_cases hx : v = x <;> simp [spike, hx]
      have hr : rhs p b = ∑ i, spike (p i) (b i) := by ext v; simp [rhs]
      rw [hr, map_sum]
      have hsp (i : I) : φ (spike (p i) (b i)) = b i * a (p i) := by
        rw [sp (p i) (b i), map_smul, smul_eq_mul]
      simp only [hsp]
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset K))
        (g := fun i => a (p i)) (fun _ _ => mem_univ _) (fun i => b i * a (p i))]
      apply sum_eq_zero
      intro c _
      let S : Finset V := univ.filter (fun v => a v = c)
      have hS : active t h T S := by
        intro e he
        simp [S, ha e he]
      have hc := hb S hS
      simp only [S, mem_filter, mem_univ, true_and] at hc
      calc
        (∑ i ∈ univ.filter (fun i => a (p i) = c), b i * a (p i)) =
            ∑ i ∈ univ.filter (fun i => a (p i) = c), b i * c := by
          apply sum_congr rfl
          intro i hi
          rw [(mem_filter.mp hi).2]
        _ = 0 := by rw [← sum_mul, hc, zero_mul]
    obtain ⟨f, hf⟩ := H
    refine ⟨fun e => if e ∈ T then 0 else f e, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, fun e he => by simp [he], hf⟩

omit [Fintype V] in
theorem bi_add (f g : E → K) : bi t h (f + g) = bi t h f + bi t h g := by
  simpa [flowLinear, Pi.add_def] using (flowLinear t h ∅).map_add f g

omit [Fintype V] in
theorem bi_sub (f g : E → K) : bi t h (f - g) = bi t h f - bi t h g := by
  simpa [flowLinear, Pi.sub_def] using (flowLinear t h ∅).map_sub f g

omit [Fintype V] in
theorem bi_zero : bi t h 0 = 0 := by
  simpa [flowLinear, Pi.zero_def] using (flowLinear t h ∅).map_zero

theorem fiber_card (T : Finset E) (b : I → K) :
    (eqFiber t h p T b).card =
      if admissible t h p T b then (eqFiber t h p T 0).card else 0 := by
  split_ifs with H
  · obtain ⟨f, hf⟩ := (eqFiber_nonempty t h p T b).mpr H
    simp only [eqFiber, mem_filter, mem_univ, true_and] at hf
    have hzero : rhs p (0 : I → K) = 0 := by
      ext v
      simp [rhs, spike, ite_self]
    refine card_bij' (fun g _ => g - f) (fun g _ => g + f) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [eqFiber, mem_filter, mem_univ, true_and] at hg ⊢
      exact ⟨fun e he => by simp [hg.1 e he, hf.1 e he],
        by rw [bi_sub, hg.2, hf.2, sub_self, hzero]⟩
    · intro g hg
      simp only [eqFiber, mem_filter, mem_univ, true_and] at hg ⊢
      exact ⟨fun e he => by simp [hg.1 e he, hf.1 e he],
        by rw [bi_add, hg.2, hzero, zero_add, hf.2]⟩
    · intro g _
      exact sub_add_cancel g f
    · intro g _
      exact add_sub_cancel_right g f
  · exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun hne =>
      H ((eqFiber_nonempty t h p T b).mp hne)))

-- Inclusion-exclusion expresses the count through fibers with specified zero edges.
def nflows (b : I → K) : ℤ :=
  ((univ.filter fun f : E → K => (∀ e, f e ≠ 0) ∧ bi t h f = rhs p b).card : ℤ)

theorem nflows_nonneg (b : I → K) : 0 ≤ nflows t h p b := by
  unfold nflows
  omega

theorem nflows_pos (b : I → K) : 0 < nflows t h p b ↔ patch t h p b := by
  rw [nflows, Int.natCast_pos, card_pos]
  simp [patch, rhs, funext_iff, Finset.Nonempty]

theorem nflows_expansion (b : I → K) :
    nflows t h p b =
      ∑ T ∈ (univ : Finset E).powerset,
        if admissible t h p T b then
          (-1 : ℤ) ^ T.card * (eqFiber t h p T 0).card else 0 := by
  let U : Type := {f : E → K // bi t h f = rhs p b}
  let Z (e : E) : Finset U := univ.filter (fun f => f.val e = 0)
  have heq (T : Finset E) : (T.inf Z).card = (eqFiber t h p T b).card := by
    refine card_bij' (fun f _ => f.val) (fun f hf => ⟨f, (mem_filter.mp hf).2.2⟩)
      ?_ ?_ (fun _ _ => Subtype.ext rfl) (fun _ _ => rfl)
    · intro f hf
      exact mem_filter.mpr ⟨mem_univ _, fun e he => (mem_filter.mp ((mem_inf.mp hf) e he)).2, f.prop⟩
    · intro f hf
      exact mem_inf.mpr (fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.1 e he⟩)
  have hAll :
      ((univ : Finset E).inf fun e => (Z e)ᶜ).card =
        (univ.filter fun f : E → K => (∀ e, f e ≠ 0) ∧ bi t h f = rhs p b).card := by
    refine card_bij' (fun f _ => f.val) (fun f hf => ⟨f, (mem_filter.mp hf).2.2⟩)
      ?_ ?_ (fun _ _ => Subtype.ext rfl) (fun _ _ => rfl)
    · intro f hf
      refine mem_filter.mpr ⟨mem_univ _, ?_, f.prop⟩
      simpa [Z] using (mem_inf.mp hf)
    · intro f hf
      refine mem_inf.mpr ?_
      simpa [Z] using (mem_filter.mp hf).2.1
  rw [nflows, ← hAll, inclusion_exclusion_card_inf_compl]
  apply sum_congr rfl
  intro T _
  rw [heq, fiber_card]
  split_ifs <;> simp

end Counting

def flipT {V E : Type} (t h : E → V) (s : E → Prop) (e : E) :=
  if s e then h e else t e

def flipH {V E : Type} (t h : E → V) (s : E → Prop) (e : E) :=
  if s e then t e else h e

theorem flipFull {V E : Type} [Fintype E] (t h : E → V) (s : E → Prop) :
    full (flipT t h s) (flipH t h s) ↔ full t h := by
  have H (f : E → K) (v : V) :
      bi (flipT t h s) (flipH t h s) (fun e => if s e then -f e else f e) v = bi t h f v := by
    unfold bi
    apply sum_congr rfl
    intro e _
    by_cases hs : s e <;> by_cases ht : t e = v <;> by_cases hh : h e = v <;>
      simp [flipT, flipH, spike, hs, ht, hh]
  constructor
  · rintro ⟨f, hf, hn⟩
    let g : E → K := fun e => if s e then -f e else f e
    have hh : (fun e => if s e then -g e else g e) = f := by
      funext e
      by_cases hs : s e <;> simp [g, hs]
    refine ⟨g, fun v => ?_, fun e => ?_⟩
    · rw [← H, hh]
      exact hf v
    · by_cases hs : s e <;> simp [g, hs, hn e]
  · rintro ⟨f, hf, hn⟩
    refine ⟨fun e => if s e then -f e else f e, fun v => (H f v).trans (hf v), fun e => ?_⟩
    by_cases hs : s e <;> simp [hs, hn e]

theorem flipCut {V E : Type} [Fintype E] (t h : E → V) (s : E → Prop) (S : Finset V) :
    cut (flipT t h s) (flipH t h s) S = cut t h S := by
  unfold cut
  apply sum_congr rfl
  intro e _
  by_cases hs : s e <;> by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;>
    simp [flipT, flipH, hs, ht, hh]

theorem flipDeg {V E : Type} [Fintype E] (t h : E → V) (s : E → Prop) (v : V) :
    deg (flipT t h s) (flipH t h s) v = deg t h v := by
  unfold deg
  apply sum_congr rfl
  intro e _
  by_cases hs : s e <;> by_cases ht : t e = v <;> by_cases hh : h e = v <;>
    simp [flipT, flipH, hs, ht, hh]

section Relabel
variable {V W E F : Type} [Fintype E] [Fintype F]
variable (a : V ≃ W) (b : E ≃ F) (t h : E → V)

theorem relabelBi (f : F → K) (v : V) :
    bi (a ∘ t ∘ b.symm) (a ∘ h ∘ b.symm) f (a v) = bi t h (f ∘ b) v := by
  unfold bi
  refine (Fintype.sum_equiv b _ _ fun e => ?_).symm
  simp [spike]

theorem relabelFull :
    full (a ∘ t ∘ b.symm) (a ∘ h ∘ b.symm) ↔ full t h := by
  constructor
  · rintro ⟨f, hf, hn⟩
    exact ⟨f ∘ b, fun v => (relabelBi a b t h f v).symm.trans (hf (a v)), fun e => hn (b e)⟩
  · rintro ⟨f, hf, hn⟩
    have H : (f ∘ b.symm) ∘ b = f := by funext e; simp
    refine ⟨f ∘ b.symm, fun v => ?_, fun e => hn (b.symm e)⟩
    obtain ⟨v, rfl⟩ := a.surjective v
    rw [relabelBi, H, hf]

theorem relabelCut (S : Finset V) :
    cut (a ∘ t ∘ b.symm) (a ∘ h ∘ b.symm) (S.map a.toEmbedding) = cut t h S := by
  unfold cut
  refine (Fintype.sum_equiv b _ _ fun e => ?_).symm
  by_cases Ht : t e ∈ S <;> by_cases Hh : h e ∈ S <;>
    simp [Ht, Hh]

theorem relabelDeg (v : V) :
    deg (a ∘ t ∘ b.symm) (a ∘ h ∘ b.symm) (a v) = deg t h v := by
  unfold deg
  refine (Fintype.sum_equiv b _ _ fun e => ?_).symm
  by_cases Ht : t e = v <;> by_cases Hh : h e = v <;> simp [Ht, Hh]

theorem relabelClosed :
    closed (a ∘ t ∘ b.symm) (a ∘ h ∘ b.symm) ↔ closed t h := by
  constructor
  · intro H S
    simpa only [relabelCut] using H (S.map a.toEmbedding)
  · intro H S
    have HS : (S.map a.symm.toEmbedding).map a.toEmbedding = S := by ext v; simp
    rw [← HS, relabelCut]
    exact H _

theorem relabelCubic :
    cubic (a ∘ t ∘ b.symm) (a ∘ h ∘ b.symm) ↔ cubic t h := by
  constructor
  · intro H v
    simpa only [relabelDeg] using H (a v)
  · intro H v
    obtain ⟨v, rfl⟩ := a.surjective v
    simpa only [relabelDeg] using H v

end Relabel

def Smaller (n : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (t h : E → V),
    Fintype.card V < n → closed t h → cubic t h → full t h

theorem smaller_of_fin {n : ℕ}
    (H : ∀ n' m' (t h : Fin m' → Fin n'), n' < n → closed t h → cubic t h → full t h) :
    Smaller n := by
  intro V E _ _ t h hn hc hd
  let a := Fintype.equivFin V
  let b := Fintype.equivFin E
  exact (relabelFull a b t h).mp
    (H _ _ _ _ hn ((relabelClosed a b t h).mpr hc) ((relabelCubic a b t h).mpr hd))

section Split
variable {V E : Type} [Fintype V] [Fintype E] (t h : E → V) (S : Finset V)

abbrev LVert := {v : V // v ∈ S}
abbrev RVert := {v : V // v ∉ S}
abbrev LEdge := {e : E // t e ∈ S ∧ h e ∈ S}
abbrev REdge := {e : E // t e ∉ S ∧ h e ∉ S}
abbrev XEdge := {e : E // ¬(t e ∈ S ↔ h e ∈ S)}

def sV : LVert S ⊕ RVert S ≃ V := Equiv.sumCompl (· ∈ S)

def sE : LEdge t h S ⊕ (REdge t h S ⊕ XEdge t h S) ≃ E :=
  Equiv.ofBijective (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)) (by
    constructor
    · rintro (⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩) (⟨d, hd⟩ | ⟨d, hd⟩ | ⟨d, hd⟩) H <;>
        change e = d at H <;> subst d <;> first | rfl | (exfalso; tauto)
    · intro e
      by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S
      · exact ⟨.inl ⟨e, ht, hh⟩, rfl⟩
      · exact ⟨.inr (.inr ⟨e, fun H => hh (H.mp ht)⟩), rfl⟩
      · exact ⟨.inr (.inr ⟨e, fun H => ht (H.mpr hh)⟩), rfl⟩
      · exact ⟨.inr (.inl ⟨e, ht, hh⟩), rfl⟩)

def lt (e : LEdge t h S) : LVert S := ⟨t e, e.prop.1⟩
def lh (e : LEdge t h S) : LVert S := ⟨h e, e.prop.2⟩
def rt (e : REdge t h S) : RVert S := ⟨t e, e.prop.1⟩
def rh (e : REdge t h S) : RVert S := ⟨h e, e.prop.2⟩
def lp (e : XEdge t h S) : LVert S :=
  ⟨if t e ∈ S then t e else h e, by
    by_cases H : t e ∈ S
    · simp [H]
    · have hh : h e ∈ S := by by_contra hh; exact e.prop (by simp [H, hh])
      simp [H, hh]⟩
def rp (e : XEdge t h S) : RVert S :=
  ⟨if t e ∈ S then h e else t e, by
    by_cases H : t e ∈ S
    · have hh : h e ∉ S := fun hh => e.prop (by simp [H, hh])
      simp [H, hh]
    · simp [H]⟩

def swapOn (e : E) : Prop := t e ∉ S ∧ h e ∈ S

omit [Fintype V] [Fintype E] in
theorem sE_L (e : LEdge t h S) : sE t h S (.inl e) = e.val := rfl
omit [Fintype V] [Fintype E] in
theorem sE_R (e : REdge t h S) : sE t h S (.inr (.inl e)) = e.val := rfl
omit [Fintype V] [Fintype E] in
theorem sE_X (e : XEdge t h S) : sE t h S (.inr (.inr e)) = e.val := rfl

omit [Fintype V] [Fintype E] in
theorem splitT :
    (sV S) ∘ gT (lt t h S) (rt t h S) (lp t h S) ∘ (sE t h S).symm =
      flipT t h (swapOn t h S) := by
  funext e
  obtain ⟨e, rfl⟩ := (sE t h S).surjective e
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases e with e | e | e
  · simp [sV, sE_L, gT, lt, flipT, swapOn, e.prop.1]
  · simp [sV, sE_R, gT, rt, flipT, swapOn, e.prop.2]
  · by_cases H : t e ∈ S
    · simp [sV, sE_X, gT, lp, flipT, swapOn, H]
    · have hh : h e ∈ S := by by_contra hh; exact e.prop (by simp [H, hh])
      simp [sV, sE_X, gT, lp, flipT, swapOn, H, hh]

omit [Fintype V] [Fintype E] in
theorem splitH :
    (sV S) ∘ gH (lh t h S) (rh t h S) (rp t h S) ∘ (sE t h S).symm =
      flipH t h (swapOn t h S) := by
  funext e
  obtain ⟨e, rfl⟩ := (sE t h S).surjective e
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases e with e | e | e
  · simp [sV, sE_L, gH, lh, flipH, swapOn, e.prop.1]
  · simp [sV, sE_R, gH, rh, flipH, swapOn, e.prop.2]
  · by_cases H : t e ∈ S
    · simp [sV, sE_X, gH, rp, flipH, swapOn, H]
    · have hh : h e ∈ S := by by_contra hh; exact e.prop (by simp [H, hh])
      simp [sV, sE_X, gH, rp, flipH, swapOn, H, hh]

omit [Fintype V] in
theorem splitFull :
    full (gT (lt t h S) (rt t h S) (lp t h S)) (gH (lh t h S) (rh t h S) (rp t h S)) ↔ full t h := by
  rw [← relabelFull (sV S) (sE t h S), splitT, splitH, flipFull]

omit [Fintype V] in
theorem splitCut (U : Finset (LVert S ⊕ RVert S)) :
    cut (gT (lt t h S) (rt t h S) (lp t h S)) (gH (lh t h S) (rh t h S) (rp t h S)) U =
      cut t h (U.map (sV S).toEmbedding) := by
  rw [← flipCut t h (swapOn t h S), ← splitT, ← splitH, relabelCut]

omit [Fintype V] in
theorem splitCubic (H : cubic t h) :
    cubic (gT (lt t h S) (rt t h S) (lp t h S)) (gH (lh t h S) (rh t h S) (rp t h S)) := by
  rw [← relabelCubic (sV S) (sE t h S), splitT, splitH]
  intro v
  rw [flipDeg]
  exact H v

omit [Fintype V] in
theorem cardL : Fintype.card (LVert S) = S.card := Fintype.card_coe S

theorem cardR : Fintype.card (RVert S) = ((univ : Finset V) \ S).card := by
  let U : Finset V := univ \ S
  let f : U → RVert S := fun x => ⟨x.val, (mem_sdiff.mp x.prop).2⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ H => Subtype.ext (congrArg (fun y => y.val) H),
      fun x => ⟨⟨x.val, mem_sdiff.mpr ⟨mem_univ _, x.prop⟩⟩, rfl⟩⟩
  exact (Fintype.card_of_bijective hf).symm.trans (Fintype.card_coe U)

omit [Fintype V] in
theorem cardX : Fintype.card (XEdge t h S) = cut t h S := by
  rw [cut_eq]
  let U : Finset E := univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
  let f : U → XEdge t h S := fun x => ⟨x.val, (mem_filter.mp x.prop).2⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ H => Subtype.ext (congrArg (fun y => y.val) H),
      fun x => ⟨⟨x.val, mem_filter.mpr ⟨mem_univ _, x.prop⟩⟩, rfl⟩⟩
  exact (Fintype.card_of_bijective hf).symm.trans (Fintype.card_coe U)

end Split

section Cap
variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
variable (t h : E → V) (p : I → V)

def incid (U : Finset V) := count (fun i => p i ∈ U)
def extdeg (v : V) := deg t h v + count (fun i => p i = v)

theorem incid_compl (U : Finset V) :
    incid p U + incid p (univ \ U) = Fintype.card I := by
  simpa [incid] using count_add_compl (fun i => p i ∈ U)

theorem cut_compl (U : Finset V) : cut t h (univ \ U) = cut t h U := by
  unfold cut
  apply sum_congr rfl
  intro e _
  by_cases ht : t e ∈ U <;> by_cases hh : h e ∈ U <;> simp [ht, hh]

def capT {J : Type} (l : J ⊕ J ≃ I) : E ⊕ J → V := Sum.elim t (fun j => p (l (.inl j)))
def capH {J : Type} (l : J ⊕ J ≃ I) : E ⊕ J → V := Sum.elim h (fun j => p (l (.inr j)))

omit [Fintype V] in
theorem capCubic {J : Type} [Fintype J] (l : J ⊕ J ≃ I)
    (hc : ∀ v, extdeg t h p v = 3) : cubic (capT t p l) (capH h p l) := by
  intro v
  have H : count (fun i => p i = v) =
      count (fun j => p (l (.inl j)) = v) + count (fun j => p (l (.inr j)) = v) := by
    unfold count
    rw [← Fintype.sum_equiv l (fun x => if p (l x) = v then 1 else 0) _ (fun _ => rfl),
      Fintype.sum_sum_type]
  have hv := hc v
  unfold extdeg at hv
  simp only [deg, Fintype.sum_sum_type, capT, capH, Sum.elim_inl, Sum.elim_inr] at *
  rw [H, ← Nat.add_assoc] at hv
  simp only [count, sum_add_distrib, Nat.add_assoc] at hv ⊢
  convert hv using 1
  congr!

def pairCross {J : Type} [Fintype J] (l : J ⊕ J ≃ I) (U : Finset V) :=
  count (fun j => ¬(p (l (.inl j)) ∈ U ↔ p (l (.inr j)) ∈ U))

def pairInside {J : Type} [Fintype J] (l : J ⊕ J ≃ I) (U : Finset V) :=
  count (fun j => p (l (.inl j)) ∈ U ∧ p (l (.inr j)) ∈ U)

omit [Fintype V] in
theorem pairParity {J : Type} [Fintype J] (l : J ⊕ J ≃ I) (U : Finset V) :
    incid p U = pairCross p l U + 2 * pairInside p l U := by
  unfold incid count pairCross pairInside
  unfold count
  rw [← Fintype.sum_equiv l (fun x => if p (l x) ∈ U then 1 else 0) _ (fun x => by by_cases hx : p (l x) ∈ U <;> simp [hx]),
    Fintype.sum_sum_type, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hl : p (l (.inl j)) ∈ U <;> by_cases hr : p (l (.inr j)) ∈ U <;> simp [hl, hr]

omit [Fintype V] [Fintype I] in
theorem pairCut {J : Type} [Fintype J] (l : J ⊕ J ≃ I) (U : Finset V) :
    cut (capT t p l) (capH h p l) U = cut t h U + pairCross p l U := by
  unfold cut pairCross count
  rw [Fintype.sum_sum_type]
  simp only [capT, capH, Sum.elim_inl, Sum.elim_inr]
  congr!
  exact congrArg (fun d => @ite ℕ _ d) (Subsingleton.elim _ _)

omit [Fintype V] in
theorem pairedPatch {J : Type} [Fintype J] (l : J ⊕ J ≃ I)
    (H : full (capT t p l) (capH h p l)) :
    ∃ b : I → K, (∀ i, b i ≠ 0) ∧
      (∀ j, b (l (.inl j)) + b (l (.inr j)) = 0) ∧ patch t h p b := by
  obtain ⟨f, hf, hn⟩ := H
  let g : J ⊕ J → K := Sum.elim (fun j => -f (.inr j)) (fun j => f (.inr j))
  let b : I → K := g ∘ l.symm
  refine ⟨b, ?_, ?_, ⟨fun e => f (.inl e), fun e => hn _, fun v => ?_⟩⟩
  · intro i
    obtain ⟨i, rfl⟩ := l.surjective i
    rcases i with j | j
    · simpa [b, g] using hn (.inr j)
    · simpa [b, g] using hn (.inr j)
  · intro j
    simp [b, g]
  · have H := hf v
    simp only [bi, capT, capH, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at H
    rw [bi, eq_neg_of_add_eq_zero_left H, ← Fintype.sum_equiv l _ _ (fun _ => rfl),
      Fintype.sum_sum_type, ← sum_add_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    simp only [b, Function.comp_apply, Equiv.symm_apply_apply, g, Sum.elim_inl, Sum.elim_inr]
    by_cases hx : p (l (.inl j)) = v <;> by_cases hy : p (l (.inr j)) = v <;>
      simp [spike, hx, hy]

def capClosedHyp : Prop := ∀ U, cut t h U + incid p U ≠ 1

def capThreeHyp : Prop := ∀ U, cut t h U + incid p U = 3 → U.card ≤ 1

theorem pairClosed {J : Type} [Fintype J] (l : J ⊕ J ≃ I)
    (hcl : capClosedHyp t h p)
    (hsmall : Fintype.card I = 0 ∨ Fintype.card I = 2 ∨
      (Fintype.card I = 4 ∧ capThreeHyp t h p ∧ 3 ≤ Fintype.card V)) :
    closed (capT t p l) (capH h p l) := by
  intro U hu
  rw [pairCut] at hu
  have ha := pairParity p l U
  have hb := incid_compl p U
  have hc := hcl U
  have hd := hcl (univ \ U)
  rw [cut_compl] at hd
  rcases hsmall with h0 | h2 | ⟨h4, h3, hv⟩
  · omega
  · omega
  · have hcards : U.card + (univ \ U).card = Fintype.card V := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
      have H := card_le_card (subset_univ U)
      rw [card_univ] at H
      omega
    have hx : cut t h U + incid p U = 3 := by omega
    have hy : cut t h (univ \ U) + incid p (univ \ U) = 3 := by
      rw [cut_compl]
      omega
    have := h3 U hx
    have := h3 (univ \ U) hy
    omega

theorem starPatch
    (hc : ∀ v, extdeg t h p v = 3) (hcl : capClosedHyp t h p) (hi : Fintype.card I = 3)
    {n : ℕ} (hmin : Smaller n) (hv : Fintype.card V + 1 < n) :
    ∃ b : I → K, (∀ i, b i ≠ 0) ∧ patch t h p b := by
  let u : Empty → Unit := Empty.elim
  let q : I → Unit := fun _ => ()
  have hdeg : cubic (gT t u p) (gH h u q) := by
    rintro (v | v)
    · rw [glue_degL]
      exact hc v
    · rw [glue_degR]
      simpa [deg, count, q] using hi
  have hclosed : closed (gT t u p) (gH h u q) := by
    intro S HS
    let U : Finset V := univ.filter (fun v => Sum.inl v ∈ S)
    have hU (v : V) : v ∈ U ↔ Sum.inl v ∈ S := by simp [U]
    have ha : count (fun e => ¬(Sum.inl (t e) ∈ S ↔ Sum.inl (h e) ∈ S)) = cut t h U := by
      unfold count cut
      apply sum_congr rfl
      intro e _
      by_cases ht : t e ∈ U <;> by_cases hh : h e ∈ U <;> simp [← hU, ht, hh]
    rw [glue_cut, ha] at HS
    simp only [count, Fintype.sum_empty, Nat.add_zero] at HS
    by_cases hx : Sum.inr () ∈ S
    · have H := hcl (univ \ U)
      rw [cut_compl] at H
      apply H
      rw [← HS]
      congr 1
      unfold incid count
      apply sum_congr rfl
      intro i _
      by_cases hp : p i ∈ U <;> simp [q, hx, ← hU, hp]
    · apply hcl U
      rw [← HS]
      congr 1
      unfold incid count
      apply sum_congr rfl
      intro i _
      by_cases hp : p i ∈ U <;> simp [q, hx, ← hU, hp]
  have hfull := hmin (V ⊕ Unit) (E ⊕ (Empty ⊕ I)) _ _ (by simpa using hv) hclosed hdeg
  obtain ⟨b, hb, hp, _⟩ := (glue_full t h u u p q).mp hfull
  exact ⟨b, hb, hp⟩

end Cap

section Profiles
variable {V E I : Type} [Fintype E] [Fintype I] (t h : E → V) (p : I → V)

def imageCut (S : Finset V) : Finset I := univ.filter (fun i => p i ∈ S)
def occurs (T : Finset E) (A : Finset I) : Prop :=
  ∃ S, active t h T S ∧ imageCut p S = A

omit [Fintype E] in
theorem occurs_iff (T : Finset E) (b : I → K) :
    admissible t h p T b ↔ ∀ A, occurs t h p T A → ∑ i ∈ A, b i = 0 := by
  constructor
  · rintro H A ⟨S, hs, rfl⟩
    exact H S hs
  · intro H S hs
    exact H _ ⟨S, hs, rfl⟩

omit [Fintype E] in
theorem occurs_inter [DecidableEq I] {T : Finset E} {A B : Finset I}
    (hA : occurs t h p T A) (hB : occurs t h p T B) :
    occurs t h p T (A ∩ B) := by
  obtain ⟨S, hS, rfl⟩ := hA
  obtain ⟨U, hU, rfl⟩ := hB
  refine ⟨S ∩ U, fun e he => ?_, ?_⟩
  · simp only [mem_inter]
    rw [hS e he, hU e he]
  · ext i
    simp [imageCut]

omit [Fintype I] in
theorem zero_on_compl [DecidableEq I] {b : I → K} [Fintype I] {A : Finset I} (hb : ∑ i, b i = 0) :
    (∑ i ∈ univ \ A, b i = 0) ↔ ∑ i ∈ A, b i = 0 := by
  have H := sum_sdiff (f := b) (subset_univ A)
  rw [hb] at H
  constructor <;> intro h0 <;> simp_all

end Profiles

def valid {I : Type} [Fintype I] (b : I → K) : Prop :=
  (∀ i, b i ≠ 0) ∧ ∑ i, b i = 0

def pair (j : Fin 3) : Finset (Fin 4) := {0, j.succ}

def matching (b : Fin 4 → K) (j : Fin 3) : Prop := ∑ i ∈ pair j, b i = 0

def ref0 : Fin 4 → K := ![1, 1, 1, 2]
def refP (j : Fin 3) : Fin 4 → K :=
  ![![1, 4, 2, 3], ![1, 2, 4, 3], ![1, 2, 3, 4]] j

theorem ref0Valid : valid ref0 := by unfold valid; decide
theorem refPValid (j : Fin 3) : valid (refP j) := by fin_cases j <;> unfold valid <;> decide
theorem ref0NoPair (j : Fin 3) : ¬ matching ref0 j := by fin_cases j <;> unfold matching <;> decide
theorem refPPair (i j : Fin 3) : matching (refP i) j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> unfold matching <;> decide

theorem pair_inter (i j : Fin 3) (H : i ≠ j) : pair i ∩ pair j = {0} := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

theorem classifyFour (A : Finset (Fin 4)) :
    A = ∅ ∨ A = univ ∨ (∃ i, A = {i}) ∨ (∃ i, A = univ \ {i}) ∨
      (∃ j, A = pair j) ∨ (∃ j, A = univ \ pair j) := by
  revert A
  decide

section Four
variable {V E : Type} [Fintype V] [Fintype E] (t h : E → V) (p : Fin 4 → V)

omit [Fintype E] in
theorem four_options (T : Finset E) :
    (∀ b, valid b → ¬ admissible t h p T b) ∨
    (∀ b, valid b → admissible t h p T b) ∨
    (∃ j, ∀ b, valid b → (admissible t h p T b ↔ matching b j)) := by
  have hc (S : Finset V) (hs : active t h T S) : active t h T (univ \ S) := by
    intro e he
    simp [hs e he]
  have hocc (A : Finset (Fin 4)) (hh : occurs t h p T A) : occurs t h p T (univ \ A) := by
    obtain ⟨S, hs, rfl⟩ := hh
    refine ⟨univ \ S, hc S hs, ?_⟩
    ext i
    simp [imageCut]
  by_cases hbad : ∃ i, occurs t h p T {i}
  · left
    obtain ⟨i, hi⟩ := hbad
    intro b hb H
    have H := (occurs_iff t h p T b).mp H _ hi
    exact hb.1 i (by simpa using H)
  · right
    have get (b : Fin 4 → K) (hb : valid b)
        (hh : ∀ j, occurs t h p T (pair j) → matching b j) :
        admissible t h p T b := by
      apply (occurs_iff t h p T b).mpr
      intro A hA
      rcases classifyFour A with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
        ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simp
      · exact hb.2
      · exact False.elim (hbad ⟨_, hA⟩)
      · exact False.elim (hbad ⟨i, by simpa using hocc _ hA⟩)
      · exact hh j hA
      · exact (zero_on_compl hb.2).mpr (hh j (by simpa using hocc _ hA))
    by_cases hex : ∃ j, occurs t h p T (pair j)
    · obtain ⟨j, hj⟩ := hex
      right
      refine ⟨j, fun b hb => ⟨fun H => (occurs_iff t h p T b).mp H _ hj, fun H => ?_⟩⟩
      apply get b hb
      intro i hi
      by_cases hij : i = j
      · simpa [hij] using H
      · exact False.elim (hbad ⟨0, by simpa only [pair_inter i j hij] using occurs_inter t h p hi hj⟩)
    · exact Or.inl (fun b hb => get b hb (fun j hj => False.elim (hex ⟨j, hj⟩)))

-- For four terminals, each fiber imposes either no condition or a single pairing.
theorem four_count (b : Fin 4 → K) (hb : valid b) :
    nflows t h p b = nflows t h p ref0 +
      ∑ j : Fin 3, if matching b j then nflows t h p (refP j) - nflows t h p ref0 else 0 := by
  let D (T : Finset E) (x : Fin 4 → K) : ℤ :=
    if admissible t h p T x then (-1 : ℤ) ^ T.card * (eqFiber t h p T 0).card else 0
  have exp (x : Fin 4 → K) : nflows t h p x = ∑ T ∈ (univ : Finset E).powerset, D T x :=
    nflows_expansion t h p x
  have flatten (j : Fin 3) :
      (if matching b j then (∑ T ∈ (univ : Finset E).powerset, D T (refP j)) -
        (∑ T ∈ (univ : Finset E).powerset, D T ref0) else 0) =
      ∑ T ∈ (univ : Finset E).powerset, if matching b j then D T (refP j) - D T ref0 else 0 := by
    by_cases H : matching b j <;> simp [H, sum_sub_distrib]
  simp_rw [exp, flatten]
  rw [sum_comm (s := (univ : Finset (Fin 3))), ← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  rcases four_options t h p T with h0 | ha | ⟨j, hj⟩
  · have hP (i : Fin 3) := h0 (refP i) (refPValid i)
    simp [D, h0 b hb, h0 ref0 ref0Valid, hP]
  · have hP (i : Fin 3) := ha (refP i) (refPValid i)
    simp [D, ha b hb, ha ref0 ref0Valid, hP]
  · have hP (i : Fin 3) : admissible t h p T (refP i) ↔ i = j :=
      (hj _ (refPValid i)).trans (refPPair _ _)
    have h0 : ¬ admissible t h p T ref0 := (hj _ ref0Valid).not.mpr (ref0NoPair j)
    simp only [D, hj b hb, h0, hP, ite_false, zero_add, sub_zero]
    rw [sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp

theorem four_overlap {W F : Type} [Fintype W] [Fintype F]
    (u w : F → W) (q : Fin 4 → W)
    (hL : ∀ j, ∃ b, valid b ∧ matching b j ∧ patch t h p b)
    (hR : ∀ j, ∃ b, valid b ∧ matching b j ∧ patch u w q b) :
    ∃ b, valid b ∧ patch t h p b ∧ patch u w q b := by
  have aux {V E W F : Type} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
      (t h : E → V) (p : Fin 4 → V) (u w : F → W) (q : Fin 4 → W)
      (h0 : nflows t h p ref0 = 0)
      (ha : ∃ b, valid b ∧ patch t h p b)
      (hm : ∀ j, ∃ b, valid b ∧ matching b j ∧ patch u w q b) :
      ∃ b, valid b ∧ patch t h p b ∧ patch u w q b := by
    obtain ⟨b, hb, hp⟩ := ha
    have hex : ∃ j, 0 < nflows t h p (refP j) := by
      by_contra H
      have hz (j : Fin 3) : nflows t h p (refP j) = 0 := by
        have H' : ¬ 0 < nflows t h p (refP j) := fun hp => H ⟨j, hp⟩
        have := nflows_nonneg t h p (refP j)
        omega
      have := (nflows_pos t h p b).mpr hp
      rw [four_count t h p b hb] at this
      simp [hz, h0] at this
    obtain ⟨j, hj⟩ := hex
    obtain ⟨c, hc, hm, hpc⟩ := hm j
    refine ⟨c, hc, (nflows_pos t h p c).mp ?_, hpc⟩
    rw [four_count t h p c hc, h0, zero_add]
    simp only [sub_zero]
    have H := Finset.single_le_sum (f := fun i : Fin 3 =>
      if matching c i then nflows t h p (refP i) else 0)
        (fun i _ => by split_ifs; exact nflows_nonneg t h p _; exact le_rfl) (mem_univ j)
    simp only [hm, ite_true] at H
    exact lt_of_lt_of_le hj H
  by_cases h0 : nflows t h p ref0 = 0
  · obtain ⟨b, hb, _, hp⟩ := hL 0
    exact aux t h p u w q h0 ⟨b, hb, hp⟩ hR
  · by_cases h1 : nflows u w q ref0 = 0
    · obtain ⟨b, hb, _, hp⟩ := hR 0
      obtain ⟨b, hb, hr, hl⟩ := aux u w q t h p h1 ⟨b, hb, hp⟩ hL
      exact ⟨b, hb, hl, hr⟩
    · have hL0 := nflows_nonneg t h p ref0
      have hR0 := nflows_nonneg u w q ref0
      exact ⟨ref0, ref0Valid, (nflows_pos t h p ref0).mp (by omega),
        (nflows_pos u w q ref0).mp (by omega)⟩

end Four

theorem small_agree {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (t h : E → V) (p : I → V) (hI : Fintype.card I ≤ 3)
    {a b : I → K} (ha : valid a) (hb : valid b) :
    patch t h p a ↔ patch t h p b := by
  have H : nflows t h p a = nflows t h p b := by
    rw [nflows_expansion, nflows_expansion]
    apply sum_congr rfl
    intro T _
    have hcond (S : Finset I) : (∑ i ∈ S, a i = 0) ↔ ∑ i ∈ S, b i = 0 := by
      let U : Finset I := univ \ S
      have hc : S.card + U.card = Fintype.card I := by
        have hh := card_le_card (subset_univ S)
        rw [card_univ] at hh
        simp only [U, card_sdiff_of_subset (subset_univ S), card_univ]
        omega
      have zero_agree (A : Finset I) (hA : A.card ≤ 1) :
          (∑ i ∈ A, a i = 0) ↔ ∑ i ∈ A, b i = 0 := by
        rcases (show A.card = 0 ∨ A.card = 1 by omega) with h0 | h1
        · simp [card_eq_zero.mp h0]
        · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
          simp [ha.1 i, hb.1 i]
      by_cases hS : S.card ≤ 1
      · exact zero_agree S hS
      · rw [← zero_on_compl ha.2, ← zero_on_compl hb.2]
        exact zero_agree U (by omega)
    have hiff : admissible t h p T a ↔ admissible t h p T b := by
      simp_rw [admissible, hcond]
    simp only [hiff]
  rw [← nflows_pos, ← nflows_pos, H]

theorem patch_reindex {V E I J : Type} [Fintype E] [Fintype I] [Fintype J]
    (t h : E → V) (p : I → V) (a : I ≃ J) (b : J → K) :
    patch t h (p ∘ a.symm) b ↔ patch t h p (b ∘ a) := by
  have H (v : V) : (∑ j, spike (p (a.symm j)) (b j) v) =
      ∑ i, spike (p i) (b (a i)) v := by
    refine (Fintype.sum_equiv a _ _ (fun i => ?_)).symm
    rw [Equiv.symm_apply_apply]
  simp only [patch, Function.comp_apply, H]

def pairingFn (j : Fin 3) : Fin 2 ⊕ Fin 2 → Fin 4 :=
  Sum.elim (![![0, 2], ![0, 1], ![0, 1]] j) (![![1, 3], ![2, 3], ![3, 2]] j)

theorem pairingBij (j : Fin 3) : Function.Bijective (pairingFn j) := by
  fin_cases j <;> decide

def pairing (j : Fin 3) : Fin 2 ⊕ Fin 2 ≃ Fin 4 := Equiv.ofBijective _ (pairingBij j)

theorem pairing_first (j : Fin 3) : pairing j (.inl 0) = 0 := by fin_cases j <;> rfl
theorem pairing_second (j : Fin 3) : pairing j (.inr 0) = j.succ := by fin_cases j <;> rfl

theorem pairedFour {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (t h : E → V) (p : I → V) (a : I ≃ Fin 4)
    (hcl : capClosedHyp t h p) (h3 : capThreeHyp t h p) (hc : ∀ v, extdeg t h p v = 3)
    {n : ℕ} (hmin : Smaller n) (hV : Fintype.card V < n) (hV3 : 3 ≤ Fintype.card V) :
    ∀ j, ∃ b, valid b ∧ matching b j ∧ patch t h (p ∘ a.symm) b := by
  intro j
  let l := (pairing j).trans a.symm
  have hI : Fintype.card I = 4 := by simpa using Fintype.card_congr a
  have hfull := hmin V (E ⊕ Fin 2) _ _ hV
    (pairClosed t h p l hcl (Or.inr (Or.inr ⟨hI, h3, hV3⟩)))
    (capCubic t h p l hc)
  obtain ⟨b, hb, hm, hp⟩ := pairedPatch t h p l hfull
  let c : Fin 4 → K := b ∘ a.symm
  have H : c ∘ a = b := by funext i; simp [c]
  have hcp := (patch_reindex t h p a c).mpr (by rwa [H])
  refine ⟨c, ⟨fun j => hb (a.symm j), patch_sum hcp⟩, ?_, hcp⟩
  have hh := hm 0
  change c (pairing j (.inl 0)) + c (pairing j (.inr 0)) = 0 at hh
  rw [pairing_first, pairing_second] at hh
  have hn : (0 : Fin 4) ≠ j.succ := by fin_cases j <;> decide
  simpa [matching, pair, hn] using hh

section Reduction
variable {V W E F I : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype I]
variable (t h : E → V) (u w : F → W) (p : I → V) (q : I → W)

omit [Fintype V] [Fintype W] in
theorem left_cut (U : Finset V) :
    cut (gT t u p) (gH h w q) (U.map Function.Embedding.inl) = cut t h U + incid p U := by
  rw [glue_cut]
  unfold cut incid count
  simp [mem_map, Function.Embedding.inl_apply]
  rw [card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : p i ∈ U <;> simp [hi]

omit [Fintype V] [Fintype W] in
theorem right_cut (U : Finset W) :
    cut (gT t u p) (gH h w q) (U.map Function.Embedding.inr) = cut u w U + incid q U := by
  rw [glue_cut]
  unfold cut incid count
  simp [mem_map, Function.Embedding.inr_apply]
  rw [card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : q i ∈ U <;> simp [hi]

theorem left_size (U : Finset V) :
    Fintype.card W ≤ ((univ : Finset (V ⊕ W)) \ U.map Function.Embedding.inl).card := by
  rw [← card_univ (α := W), ← card_map Function.Embedding.inr (s := (univ : Finset W))]
  apply card_le_card
  intro x hx
  rcases x with x | x
  · simp at hx
  · simp

theorem right_size (U : Finset W) :
    Fintype.card V ≤ ((univ : Finset (V ⊕ W)) \ U.map Function.Embedding.inr).card := by
  rw [← card_univ (α := V), ← card_map Function.Embedding.inl (s := (univ : Finset V))]
  apply card_le_card
  intro x hx
  rcases x with x | x
  · simp
  · simp at hx

theorem reduction {n : ℕ} (hn : Fintype.card V + Fintype.card W = n)
    (hmin : Smaller n) (hV : 0 < Fintype.card V) (hW : 0 < Fintype.card W)
    (hcl : closed (gT t u p) (gH h w q))
    (hc : cubic (gT t u p) (gH h w q))
    (hcases : Fintype.card I = 0 ∨ Fintype.card I = 2 ∨
      (Fintype.card I = 3 ∧ 2 ≤ Fintype.card V ∧ 2 ≤ Fintype.card W) ∨
      (Fintype.card I = 4 ∧ 3 ≤ Fintype.card V ∧ 3 ≤ Fintype.card W ∧
        ∀ S : Finset (V ⊕ W), 2 ≤ S.card → 2 ≤ (univ \ S).card →
          cut (gT t u p) (gH h w q) S ≠ 3)) :
    full (gT t u p) (gH h w q) := by
  have hL : capClosedHyp t h p := by
    intro U
    rw [← left_cut t h u w p q]
    exact hcl _
  have hR : capClosedHyp u w q := by
    intro U
    rw [← right_cut t h u w p q]
    exact hcl _
  have hLc (v : V) : extdeg t h p v = 3 := by
    rw [extdeg, ← glue_degL t h u w p q]
    exact hc _
  have hRc (v : W) : extdeg u w q v = 3 := by
    rw [extdeg, ← glue_degR t h u w p q]
    exact hc _
  have mergeSmall (hi : Fintype.card I ≤ 3)
      (hp : ∃ b, (∀ i, b i ≠ 0) ∧ patch t h p b)
      (hq : ∃ b, (∀ i, b i ≠ 0) ∧ patch u w q b) :
      full (gT t u p) (gH h w q) := by
    obtain ⟨b, hb, hp⟩ := hp
    obtain ⟨c, hc, hq⟩ := hq
    have HH := small_agree u w q hi (a := c) (b := b) ⟨hc, patch_sum hq⟩ ⟨hb, patch_sum hp⟩
    exact (glue_full t h u w p q).mpr ⟨b, hb, hp, patch_neg (HH.mp hq)⟩
  have mergePairs {J : Type} [Fintype J] (l : J ⊕ J ≃ I)
      (hi : Fintype.card I = 0 ∨ Fintype.card I = 2) :
      full (gT t u p) (gH h w q) := by
    have hfl := hmin V (E ⊕ J) _ _ (by omega)
      (pairClosed t h p l hL (hi.imp_right Or.inl)) (capCubic t h p l hLc)
    have hfr := hmin W (F ⊕ J) _ _ (by omega)
      (pairClosed u w q l hR (hi.imp_right Or.inl)) (capCubic u w q l hRc)
    obtain ⟨b, hb, _, hp⟩ := pairedPatch t h p l hfl
    obtain ⟨c, hc, _, hq⟩ := pairedPatch u w q l hfr
    exact mergeSmall (by omega) ⟨b, hb, hp⟩ ⟨c, hc, hq⟩
  rcases hcases with h0 | h2 | ⟨h3, hv, hw⟩ | ⟨h4, hv, hw, hno⟩
  · let l : Fin 0 ⊕ Fin 0 ≃ I :=
      (Fintype.equivFinOfCardEq (by simp)).trans (Fintype.equivFinOfCardEq h0).symm
    exact mergePairs l (Or.inl h0)
  · let l : Fin 1 ⊕ Fin 1 ≃ I :=
      (Fintype.equivFinOfCardEq (by simp)).trans (Fintype.equivFinOfCardEq h2).symm
    exact mergePairs l (Or.inr h2)
  · exact mergeSmall (by omega) (starPatch t h p hLc hL h3 hmin (by omega))
      (starPatch u w q hRc hR h3 hmin (by omega))
  · have hL3 : capThreeHyp t h p := by
      intro U hU
      by_contra H
      rw [← left_cut t h u w p q] at hU
      apply hno _ _ _ hU
      · simpa using (show 2 ≤ U.card by omega)
      · exact le_trans (by omega) (left_size U)
    have hR3 : capThreeHyp u w q := by
      intro U hU
      by_contra H
      rw [← right_cut t h u w p q] at hU
      apply hno _ _ _ hU
      · simpa using (show 2 ≤ U.card by omega)
      · exact le_trans (by omega) (right_size U)
    let a := Fintype.equivFinOfCardEq h4
    obtain ⟨b, hb, hp, hq⟩ := four_overlap t h (p ∘ a.symm) u w (q ∘ a.symm)
      (pairedFour t h p a hL hL3 hLc hmin (by omega) hv)
      (pairedFour u w q a hR hR3 hRc hmin (by omega) hw)
    exact (glue_full t h u w p q).mpr
      ⟨b ∘ a, fun i => hb.1 (a i), (patch_reindex t h p a b).mp hp,
        patch_neg ((patch_reindex u w q a b).mp hq)⟩

end Reduction

theorem split_exclude {V E : Type} [Fintype V] [Fintype E] (t h : E → V)
    (hcl : closed t h) (hc : cubic t h) (hnf : ¬ full t h) (hmin : Smaller (Fintype.card V))
    (S : Finset V) (hl : 0 < S.card) (hr : 0 < (univ \ S).card)
    (hcases : cut t h S = 0 ∨ cut t h S = 2 ∨
      (cut t h S = 3 ∧ 2 ≤ S.card ∧ 2 ≤ (univ \ S).card) ∨
      (cut t h S = 4 ∧ 3 ≤ S.card ∧ 3 ≤ (univ \ S).card ∧
        ∀ U : Finset V, 2 ≤ U.card → 2 ≤ (univ \ U).card → cut t h U ≠ 3)) :
    False := by
  apply hnf
  apply (splitFull t h S).mp
  refine reduction _ _ _ _ _ _ ?_ hmin ?_ ?_ ?_ (splitCubic t h S hc) ?_
  · simpa only [Fintype.card_sum] using Fintype.card_congr (sV S)
  · rwa [cardL]
  · rwa [cardR]
  · intro U
    rw [splitCut]
    exact hcl _
  · rw [cardL, cardR, cardX]
    rcases hcases with h0 | h2 | h3 | ⟨h4, hl', hr', H⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · right; right; right
      refine ⟨h4, hl', hr', fun U hul hur => ?_⟩
      rw [splitCut]
      apply H
      · simpa only [card_map] using hul
      · have Hmap : (univ \ U).map (sV S).toEmbedding =
            univ \ U.map (sV S).toEmbedding := by
          ext v
          simp
        rw [← Hmap, card_map]
        convert hur using 2
        ext v
        simp only [mem_sdiff]


def ends {V E : Type} (t h : E → V) (D : Finset E) (v : V) : ℕ :=
  ∑ e ∈ D, ((if t e = v then 1 else 0) + (if h e = v then 1 else 0))

def inside {V E : Type} (t h : E → V) (D : Finset E) (S : Finset V) :=
  D.filter (fun e => t e ∈ S ∧ h e ∈ S)

def cross {V E : Type} (t h : E → V) (D : Finset E) (S : Finset V) :=
  D.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))

theorem sumEnds {V E : Type} (t h : E → V) (D : Finset E) (S : Finset V) :
    ∑ v ∈ S, ends t h D v = 2 * (inside t h D S).card + (cross t h D S).card := by
  unfold ends inside cross
  rw [sum_comm]
  conv_rhs => rw [card_eq_sum_ones, sum_filter, card_eq_sum_ones, sum_filter,
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;>
    simp [sum_add_distrib, ht, hh, eq_comm]

theorem closedSupport {V E : Type} [Fintype V] [Fintype E] (t h : E → V)
    {D : Finset E} (hD : ∀ S, (cross t h D S).card ≠ 1)
    {d : E} (hd : d ∈ D) :
    ∃ f : E → K, bi t h f = 0 ∧ (∀ e, e ∉ D → f e = 0) ∧ f d = 1 := by
  let T : Finset E := univ \ D.erase d
  let b : V → K := fun v => -bi t h (spike d 1) v
  have hB : admissible t h id T b := by
    intro S hS
    have hkeep (e : E) (he : e ∈ D) (hed : e ≠ d) : t e ∈ S ↔ h e ∈ S :=
      hS e (by simp [T, he, hed])
    have hdS : t d ∈ S ↔ h d ∈ S := by
      by_contra H
      have hs : cross t h D S = {d} := by
        ext e
        simp only [cross, mem_filter, mem_singleton]
        constructor
        · rintro ⟨he, hne⟩
          by_contra hed
          exact hne (hkeep e he hed)
        · rintro rfl
          exact ⟨hd, H⟩
      exact hD S (by rw [hs, card_singleton])
    have hid : univ.filter (fun v => id v ∈ S) = S := by ext v; simp
    rw [hid]
    change (∑ v ∈ S, -bi t h (spike d 1) v) = 0
    rw [sum_neg_distrib, sum_bi_on, neg_eq_zero]
    apply sum_eq_zero
    intro e _
    by_cases he : e = d
    · subst e
      by_cases ht : t d ∈ S
      · simp [ht, hdS.mp ht]
      · have hh : h d ∉ S := fun H => ht (hdS.mpr H)
        simp [ht, hh]
    · simp [spike, Ne.symm he]
  obtain ⟨g, hg⟩ := (eqFiber_nonempty t h id T b).mpr hB
  simp only [eqFiber, mem_filter, mem_univ, true_and] at hg
  have Hb : rhs id b = b := by
    funext v
    simp [rhs, spike]
  refine ⟨g + spike d 1, ?_, ?_, ?_⟩
  · rw [bi_add, hg.2, Hb]
    ext v
    exact neg_add_cancel (bi t h (spike d 1) v)
  · intro e he
    have hne : e ≠ d := fun H => he (H.symm ▸ hd)
    simp [hg.1 e (by simp [T, he]), spike, Ne.symm hne]
  · simp [hg.1 d (by simp [T]), spike]

theorem bi_smul {V E : Type} [Fintype E] (t h : E → V) (c : K) (f : E → K) :
    bi t h (c • f) = c • bi t h f := by
  simpa [flowLinear, Pi.smul_def] using (flowLinear t h ∅).map_smul c f

theorem avoidSmall {E : Type} (A : Finset E) (f g : E → K)
    (hf : ∀ e ∈ A, g e = 0 → f e ≠ 0)
    (hA : (A.filter (fun e => g e ≠ 0)).card < 5) :
    ∃ c : K, ∀ e ∈ A, (f + c • g) e ≠ 0 := by
  let B := (A.filter (fun e => g e ≠ 0)).image (fun e => -f e / g e)
  have hB : B.card < (univ : Finset K).card := by
    have H : B.card ≤ (A.filter (fun e => g e ≠ 0)).card := card_image_le
    rw [card_univ, ZMod.card]
    omega
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card hB
  refine ⟨c, fun e he hz => ?_⟩
  change f e + c * g e = 0 at hz
  by_cases hg : g e = 0
  · exact hf e he hg (by simpa [hg] using hz)
  · apply hc
    apply mem_image.mpr
    refine ⟨e, mem_filter.mpr ⟨he, hg⟩, ?_⟩
    exact (div_eq_iff hg).mpr (eq_neg_of_add_eq_zero_right hz).symm

-- Each required coordinate excludes one scalar on a line of circulations.
theorem partialFlow {V E : Type} [Fintype V] [Fintype E] (t h : E → V)
    (D P : Finset E) (hD : ∀ S, (cross t h D S).card ≠ 1)
    (hp : P ⊆ D) (hs : P.card ≤ 5) :
    ∃ f : E → K, bi t h f = 0 ∧ (∀ e, e ∉ D → f e = 0) ∧ ∀ e ∈ P, f e ≠ 0 := by
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨0, bi_zero t h, by simp, by simp⟩
  | insert e P he ih =>
    have hP : P ⊆ D := fun d hd => hp (mem_insert_of_mem hd)
    have hsP : P.card ≤ 5 := by rw [card_insert_of_notMem he] at hs; omega
    obtain ⟨f, hfb, hfs, hfn⟩ := ih hP hsP
    obtain ⟨g, hgb, hgs, hge⟩ := closedSupport t h hD (hp (mem_insert_self e P))
    by_cases hg : ∀ d ∈ insert e P, g d ≠ 0
    · exact ⟨g, hgb, hgs, hg⟩
    · push Not at hg
      obtain ⟨d, hd, hdg⟩ := hg
      have hsA : ((insert e P).filter (fun d => g d ≠ 0)).card < 5 := by
        refine lt_of_lt_of_le (card_lt_card ?_) hs
        exact (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨d, hd, by simp [hdg]⟩
      obtain ⟨c, hc⟩ := avoidSmall (insert e P) f g
        (fun d hd hdg => by
          rcases mem_insert.mp hd with rfl | hd
          · exact False.elim (by rw [hge] at hdg; exact one_ne_zero hdg)
          · exact hfn d hd) hsA
      refine ⟨f + c • g, ?_, fun d hd => ?_, hc⟩
      · rw [bi_add, bi_smul, hfb, hgb, smul_zero, add_zero]
      · simp [hfs d hd, hgs d hd]

theorem closeUniv {V E : Type} [Fintype E] (t h : E → V) (H : closed t h) :
    ∀ S, (cross t h univ S).card ≠ 1 := by
  intro S
  unfold cross
  rw [← cut_eq]
  exact H S

theorem allEnds {V E : Type} [Fintype V] (t h : E → V) (D : Finset E) :
    ∑ v, ends t h D v = 2 * D.card := by
  rw [sumEnds]
  simp [inside, cross]

theorem ends_mono {V E : Type} (t h : E → V) {A B : Finset E} (H : A ⊆ B) (v : V) :
    ends t h A v ≤ ends t h B v :=
  sum_le_sum_of_subset H

theorem ends_univ {V E : Type} [Fintype E] (t h : E → V) (v : V) :
    ends t h univ v = deg t h v := rfl

theorem cubic_size {V E : Type} [Fintype V] [Fintype E]
    (t h : E → V) (hc : cubic t h) : 2 * Fintype.card E = 3 * Fintype.card V := by
  calc
    2 * Fintype.card E = ∑ v, ends t h (univ : Finset E) v := by
      rw [allEnds, card_univ]
    _ = ∑ _ : V, 3 := sum_congr rfl (fun v _ => hc v)
    _ = 3 * Fintype.card V := by simp [Nat.mul_comm]

def twoBI {V E : Type} [Fintype E] (t h : E → V) (g : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e, ((if t e = v then g e else 0) + (if h e = v then g e else 0))

def circTwo {V E : Type} [Fintype E] (t h : E → V) (g : E → ZMod 2) : Prop :=
  ∀ v, twoBI t h g v = 0

def edgesOf {E : Type} [Fintype E] (g : E → ZMod 2) := univ.filter (fun e => g e ≠ 0)

def vertsOf {V E : Type} (t h : E → V) (D : Finset E) := D.image t ∪ D.image h

theorem edge_ends {V E : Type} (t h : E → V) {D : Finset E} {e : E} (he : e ∈ D) :
    t e ∈ vertsOf t h D ∧ h e ∈ vertsOf t h D :=
  ⟨mem_union_left _ (mem_image_of_mem t he), mem_union_right _ (mem_image_of_mem h he)⟩

theorem ends_positive {V E : Type} (t h : E → V) (D : Finset E) (v : V) :
    0 < ends t h D v ↔ v ∈ vertsOf t h D := by
  constructor
  · intro H
    by_contra hv
    have hz : ends t h D v = 0 := by
      apply sum_eq_zero
      intro e he
      have ht : t e ≠ v := fun H => hv (H ▸ (edge_ends t h he).1)
      have hh : h e ≠ v := fun H => hv (H ▸ (edge_ends t h he).2)
      simp [ht, hh]
    omega
  · intro hv
    obtain ⟨e, he, hv⟩ : ∃ e ∈ D, t e = v ∨ h e = v := by
      rcases mem_union.mp hv with H | H
      · obtain ⟨e, he, ht⟩ := mem_image.mp H
        exact ⟨e, he, Or.inl ht⟩
      · obtain ⟨e, he, hh⟩ := mem_image.mp H
        exact ⟨e, he, Or.inr hh⟩
    have H : ends t h {e} v ≤ ends t h D v := ends_mono t h (singleton_subset_iff.mpr he) v
    apply lt_of_lt_of_le _ H
    rcases hv with hv | hv
    · simp [ends, hv]
    · simp [ends, hv]

theorem even_ends {V E : Type} [Fintype E] (t h : E → V) {g : E → ZMod 2}
    (hg : circTwo t h g) (v : V) : Even (ends t h (edgesOf g) v) := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  calc
    (ends t h (edgesOf g) v : ZMod 2) =
        ∑ e, ((if t e = v then g e else 0) + (if h e = v then g e else 0)) := by
      unfold ends edgesOf
      rw [sum_filter, Nat.cast_sum]
      apply sum_congr rfl
      intro e _
      have H1 : g e ≠ 0 → g e = 1 := by
        generalize g e = z
        intro hz
        fin_cases z
        · exact False.elim (hz rfl)
        · rfl
      by_cases he : g e = 0 <;> by_cases ht : t e = v <;> by_cases hh : h e = v <;>
        simp [he, ht, hh, H1]
      decide
    _ = 0 := hg v

theorem even_support_cut {V E : Type} [Fintype E] (t h : E → V) {g : E → ZMod 2}
    (hg : circTwo t h g) (S : Finset V) : (cross t h (edgesOf g) S).card ≠ 1 := by
  have H : (∑ v ∈ S, (ends t h (edgesOf g) v : ZMod 2)) = 0 :=
    sum_eq_zero fun v _ => ZMod.natCast_eq_zero_iff_even.mpr (even_ends t h hg v)
  rw [← Nat.cast_sum, sumEnds, Nat.cast_add, Nat.cast_mul] at H
  intro he
  rw [he] at H
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  simp only [h2, zero_mul, zero_add, Nat.cast_one, one_ne_zero] at H

theorem support_size {V E : Type} [Fintype V] [Fintype E]
    (t h : E → V) (hc : cubic t h) {g : E → ZMod 2} (hg : circTwo t h g) :
    (vertsOf t h (edgesOf g)).card = (edgesOf g).card ∧
    cut t h (vertsOf t h (edgesOf g)) ≤ (edgesOf g).card := by
  let D := edgesOf g
  let S := vertsOf t h D
  have hdeg (v : V) (hv : v ∈ S) : ends t h D v = 2 := by
    have H := ends_mono t h (subset_univ D) v
    rw [ends_univ, hc] at H
    have H2 := (ends_positive t h D v).mpr hv
    obtain ⟨k, hk⟩ := even_ends t h hg v
    change ends t h D v = k + k at hk
    omega
  have H : ∑ v ∈ S, ends t h D v = 2 * S.card := by
    rw [sum_congr rfl (fun v hv => hdeg v hv)]
    simp [Nat.mul_comm]
  have hi : inside t h D S = D := by
    exact filter_eq_self.mpr fun e he => edge_ends t h he
  have hx : cross t h D S = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro e he hn
    exact hn (iff_of_true (edge_ends t h he).1 (edge_ends t h he).2)
  have H1 := sumEnds t h D S
  rw [H, hi, hx, card_empty, Nat.add_zero] at H1
  have hcard : S.card = D.card := by omega
  refine ⟨hcard, ?_⟩
  have HU : ∑ v ∈ S, ends t h (univ : Finset E) v = 3 * S.card := by
    simp [ends_univ, show ∀ v, deg t h v = 3 from hc, Nat.mul_comm]
  have H2 := sumEnds t h (univ : Finset E) S
  rw [HU] at H2
  have hle : D.card ≤ (inside t h univ S).card := card_le_card (by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, edge_ends t h he⟩)
  rw [cut_eq]
  change (cross t h univ S).card ≤ D.card
  omega

theorem cut_empty {V E : Type} [Fintype E] (t h : E → V) : cut t h ∅ = 0 := by
  simp [cut]

theorem cut_univ {V E : Type} [Fintype V] [Fintype E] (t h : E → V) :
    cut t h univ = 0 := by
  simp [cut]

def girthFive {V E : Type} [Fintype E] (t h : E → V) : Prop :=
  ∀ g : E → ZMod 2, circTwo t h g → (∃ e, g e ≠ 0) → 5 ≤ (edgesOf g).card

def hasCycle {V E : Type} [Fintype E] (t h : E → V) (S : Finset V) : Prop :=
  ∃ g : E → ZMod 2, (∃ e, g e ≠ 0) ∧
    (∀ e, g e ≠ 0 → t e ∈ S ∧ h e ∈ S) ∧ circTwo t h g

theorem cycle_size {V E : Type} [Fintype V] [Fintype E] (t h : E → V)
    (hc : cubic t h) (hg : girthFive t h) {S : Finset V} (hs : hasCycle t h S) :
    5 ≤ S.card := by
  obtain ⟨g, hne, hs, hg'⟩ := hs
  have hh := hg g hg' hne
  have hcard := (support_size t h hc hg').1
  rw [← hcard] at hh
  apply hh.trans
  apply card_le_card
  intro v hv
  simp only [vertsOf, mem_union, mem_image] at hv
  rcases hv with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact (hs e (mem_filter.mp he).2).1
  · exact (hs e (mem_filter.mp he).2).2

theorem reductions {V E : Type} [Fintype V] [Fintype E] (t h : E → V)
    (hcl : closed t h) (hc : cubic t h) (hnf : ¬ full t h)
    (hmin : Smaller (Fintype.card V)) :
    (∀ S, cut t h S ≠ 2) ∧
    (∀ S : Finset V, 2 ≤ S.card → 2 ≤ (univ \ S).card → cut t h S ≠ 3) ∧
    (∀ S : Finset V, hasCycle t h S → hasCycle t h (univ \ S) → 5 ≤ cut t h S) ∧
    girthFive t h := by
  have no0 (S : Finset V) (hl : 0 < S.card) (hr : 0 < (univ \ S).card) :
      cut t h S ≠ 0 := fun H => split_exclude t h hcl hc hnf hmin S hl hr (Or.inl H)
  have no2 (S : Finset V) : cut t h S ≠ 2 := by
    intro H
    have hl : 0 < S.card := by
      by_contra H'
      have he := card_eq_zero.mp (show S.card = 0 by omega)
      rw [he, cut_empty] at H
      omega
    have hr : 0 < (univ \ S).card := by
      by_contra H'
      have he := card_eq_zero.mp (show (univ \ S).card = 0 by omega)
      have hU : S = univ := eq_univ_of_forall fun v => by
        by_contra hv
        have hm : v ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hv⟩
        simp [he] at hm
      rw [hU, cut_univ] at H
      omega
    exact split_exclude t h hcl hc hnf hmin S hl hr (Or.inr (Or.inl H))
  have no3 (S : Finset V) (hl : 2 ≤ S.card) (hr : 2 ≤ (univ \ S).card) :
      cut t h S ≠ 3 := fun H =>
        split_exclude t h hcl hc hnf hmin S (by omega) (by omega)
          (Or.inr (Or.inr (Or.inl ⟨H, hl, hr⟩)))
  have no4 (S : Finset V) (hl : 3 ≤ S.card) (hr : 3 ≤ (univ \ S).card) :
      cut t h S ≠ 4 := fun H =>
        split_exclude t h hcl hc hnf hmin S (by omega) (by omega)
          (Or.inr (Or.inr (Or.inr ⟨H, hl, hr, no3⟩)))
  have hlarge (S : Finset V) (hl : 3 ≤ S.card) (hr : 3 ≤ (univ \ S).card) :
      5 ≤ cut t h S := by
    have H0 := no0 S (by omega) (by omega)
    have H1 := hcl S
    have H2 := no2 S
    have H3 := no3 S (by omega) (by omega)
    have H4 := no4 S hl hr
    omega
  have hgirth : girthFive t h := by
    intro g hg hne
    let D := edgesOf g
    let S := vertsOf t h D
    change 5 ≤ D.card
    by_contra H
    have hD : D.card < 5 := by omega
    have hDpos : 0 < D.card := by
      obtain ⟨e, he⟩ := hne
      exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    obtain ⟨hsize, hcut⟩ := support_size t h hc hg
    change S.card = D.card at hsize
    change cut t h S ≤ D.card at hcut
    have hsmall : (univ \ S).card ≤ 2 := by
      by_contra H'
      have Hr : 3 ≤ (univ \ S).card := by omega
      by_cases Hl : 3 ≤ S.card
      · have := hlarge S Hl Hr
        omega
      · have H0 := no0 S (by omega) (by omega)
        have H1 := hcl S
        have H2 := no2 S
        omega
    have hrem : ((univ : Finset E) \ D).card ≤ 5 := by
      have H1 : D.card + ((univ : Finset E) \ D).card = Fintype.card E := by
        rw [card_sdiff_of_subset (subset_univ D), card_univ]
        have Hd := card_le_card (subset_univ D)
        rw [card_univ] at Hd
        omega
      have H2 : S.card + ((univ : Finset V) \ S).card = Fintype.card V := by
        rw [card_sdiff_of_subset (subset_univ S), card_univ]
        have Hs := card_le_card (subset_univ S)
        rw [card_univ] at Hs
        omega
      have H3 := cubic_size t h hc
      omega
    obtain ⟨f, hf, _, hfn⟩ :=
      partialFlow t h univ (univ \ D) (closeUniv t h hcl) (subset_univ _) hrem
    obtain ⟨j, hj, hjs, hjn⟩ :=
      partialFlow t h D D (even_support_cut t h hg) (Subset.rfl) (by omega)
    obtain ⟨c, hcn⟩ := avoidSmall D f j
      (fun e he hz => False.elim (hjn e he hz))
      (lt_of_le_of_lt (card_filter_le _ _) hD)
    apply hnf
    refine ⟨f + c • j, ?_, fun e => ?_⟩
    · have hf' : bi t h (f + c • j) = 0 := by
        rw [bi_add, bi_smul, hf, hj, smul_zero, add_zero]
      exact congrFun hf'
    · by_cases he : e ∈ D
      · exact hcn e he
      · simpa [hjs e he] using hfn e (mem_sdiff.mpr ⟨mem_univ _, he⟩)
  refine ⟨no2, no3, fun S hS hSc => ?_, hgirth⟩
  exact hlarge S (by have := cycle_size t h hc hgirth hS; omega)
    (by have := cycle_size t h hc hgirth hSc; omega)

def compClassic {V : Type} [Fintype V] (S : Finset V) : Finset V :=
  univ \ S

theorem comp_eq_dec {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    compClassic S = univ \ S := by
  unfold compClassic
  ext v
  simp only [mem_sdiff]

theorem cut_eq_dec {V E : Type} [DecidableEq V] [Fintype E] (t h : E → V) (S : Finset V) :
    cut t h S = (univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))).card := by
  rw [cut_eq]
  congr 1
  ext e
  simp only [mem_filter]

theorem deg_eq_dec {V E : Type} [DecidableEq V] [Fintype E] (t h : E → V) (v : V) :
    deg t h v = (univ.filter (fun e => t e = v)).card +
      (univ.filter (fun e => h e = v)).card := by
  have H (g : E → V) :
      (univ.filter (fun e => g e = v)).card =
        (@Finset.filter E (fun e => g e = v) (fun e => Classical.propDecidable (g e = v)) univ).card := by
    congr 1
    ext e
    simp only [mem_filter]
  rw [H t, H h, deg_eq]

theorem bi_eq_dec {V E : Type} [DecidableEq V] [Fintype E]
    (t h : E → V) (f : E → K) (v : V) :
    bi t h f v = ∑ e, ((if t e = v then f e else 0) - (if h e = v then f e else 0)) := by
  unfold bi
  apply sum_congr rfl
  intro e _
  by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [spike, ht, hh]

theorem twoBI_eq_dec {V E : Type} [DecidableEq V] [Fintype E]
    (t h : E → V) (g : E → ZMod 2) (v : V) :
    twoBI t h g v = ∑ e, ((if t e = v then g e else 0) + (if h e = v then g e else 0)) := by
  unfold twoBI
  apply sum_congr rfl
  intro e _
  by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [ht, hh]


end

end FiveFlowCutProof

open FiveFlowCutProof in
theorem Conjectures.FiveFlow.ThreeAndFourCutReduction : (by
  classical
  let K : Type := ZMod 5
  let BI (n m : ℕ) (t h : Fin m → Fin n) (f : Fin m → K) (x : Fin n) : K :=
    ∑ e : Fin m, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Full (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∃ f : Fin m → K, (∀ v : Fin n, BI n m t h f v = (0 : K)) ∧ ∀ e : Fin m, f e ≠ (0 : K)
  let Cut (n m : ℕ) (t h : Fin m → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter (fun e : Fin m => ¬ (t e ∈ S ↔ h e ∈ S))
  let Closed (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ S : Finset (Fin n), (Cut n m t h S).card ≠ 1
  let Deg (n m : ℕ) (t h : Fin m → Fin n) (v : Fin n) : ℕ :=
    ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => t e = v)).card +
    ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => h e = v)).card
  let Cubic (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ v : Fin n, Deg n m t h v = 3
  let Circ2 (n m : ℕ) (t h : Fin m → Fin n) (g : Fin m → ZMod 2) : Prop :=
    ∀ v : Fin n, (∑ e : Fin m, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let HasCycle (n m : ℕ) (t h : Fin m → Fin n) (S : Finset (Fin n)) : Prop :=
    ∃ g : Fin m → ZMod 2, (∃ e : Fin m, g e ≠ (0 : ZMod 2)) ∧
      (∀ e : Fin m, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 n m t h g
  let CycConn (n m : ℕ) (k : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ S : Finset (Fin n), HasCycle n m t h S →
      HasCycle n m t h ((Finset.univ : Finset (Fin n)) \ S) → k ≤ (Cut n m t h S).card
  let GirthGe (n m : ℕ) (k : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ g : Fin m → ZMod 2, Circ2 n m t h g → (∃ e : Fin m, g e ≠ (0 : ZMod 2)) →
      k ≤ ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => g e ≠ (0 : ZMod 2))).card
  exact ∀ (n m : ℕ) (t h : Fin m → Fin n),
    Closed n m t h → Cubic n m t h → ¬ Full n m t h →
    (∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'),
      n' < n → Closed n' m' t' h' → Cubic n' m' t' h' → Full n' m' t' h') →
    (∀ S : Finset (Fin n), (Cut n m t h S).card ≠ 2) ∧
    (∀ S : Finset (Fin n), 2 ≤ S.card → 2 ≤ ((Finset.univ : Finset (Fin n)) \ S).card →
      (Cut n m t h S).card ≠ 3) ∧
    CycConn n m 5 t h ∧ GirthGe n m 5 t h) := by
  classical
  dsimp only
  intro n m t h hcl hc hnf hmin
  have Hcl : closed t h := by
    intro S
    rw [cut_eq_dec]
    exact hcl S
  have Hc : cubic t h := by
    intro v
    rw [deg_eq_dec]
    exact hc v
  have Hnf : ¬ full t h := by
    intro H
    exact hnf (by simpa only [full, bi_eq_dec] using H)
  have Hmin : Smaller n := by
    apply smaller_of_fin
    intro n' m' t' h' hn' Hcl' Hc'
    have H := hmin n' m' t' h' hn' (fun S => by simpa only [cut_eq_dec] using Hcl' S)
      (fun v => by simpa only [deg_eq_dec] using Hc' v)
    simpa only [full, bi_eq_dec] using H
  have Hmin' : Smaller (Fintype.card (Fin n)) := by simpa using Hmin
  obtain ⟨h2, h3, hcyc, hgi⟩ := reductions t h Hcl Hc Hnf Hmin'
  refine ⟨fun S => ?_, fun S hl hr => ?_, fun S hs hr => ?_, fun g hg hn => ?_⟩
  · simpa only [cut_eq_dec] using h2 S
  · have hr' : 2 ≤ (compClassic S).card := by rwa [comp_eq_dec]
    simpa only [cut_eq_dec] using h3 S hl hr'
  · rw [← cut_eq_dec]
    apply hcyc S
    · simpa only [hasCycle, circTwo, twoBI_eq_dec] using hs
    · change hasCycle t h (compClassic S)
      rw [comp_eq_dec]
      simpa only [hasCycle, circTwo, twoBI_eq_dec] using hr
  · exact hgi g (by simpa only [circTwo, twoBI_eq_dec] using hg) hn
