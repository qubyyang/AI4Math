import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation

open scoped BigOperators

namespace FiveFlowCubic

private abbrev Field := ZMod 5

private def balance {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (f : E → Field) (v : V) : Field :=
  ∑ e, ((if t e = v then f e else 0) - (if h e = v then f e else 0))

private def degree {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (v : V) : ℕ :=
  (Finset.univ.filter (fun e => t e = v)).card +
  (Finset.univ.filter (fun e => h e = v)).card

private theorem degree_sum {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (v : V) :
    degree t h v = ∑ e, ((if t e = v then 1 else 0) + (if h e = v then 1 else 0)) := by
  rw [degree, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp

private def NoSingle {V E : Type} (t h : E → V) : Prop :=
  ∀ (P : V → Prop) (d : E), (∀ e, e ≠ d → (P (t e) ↔ P (h e))) →
    (P (t d) ↔ P (h d))

private theorem noSingle_of_walks {V E : Type} (t h : E → V)
    (walks : ∀ d : E, Relation.ReflTransGen
      (fun x y => ∃ e, (e ≠ d ∧ t e = x ∧ h e = y) ∨
        (e ≠ d ∧ h e = x ∧ t e = y)) (h d) (t d)) : NoSingle t h := by
  intro P d other
  have step : ∀ x y, (∃ e, (e ≠ d ∧ t e = x ∧ h e = y) ∨
      (e ≠ d ∧ h e = x ∧ t e = y)) → (P x ↔ P y) := by
    rintro x y ⟨e, ⟨hne, rfl, rfl⟩ | ⟨hne, rfl, rfl⟩⟩
    · exact other e hne
    · exact (other e hne).symm
  have path : ∀ x y, Relation.ReflTransGen
      (fun x y => ∃ e, (e ≠ d ∧ t e = x ∧ h e = y) ∨
        (e ≠ d ∧ h e = x ∧ t e = y)) x y → (P x ↔ P y) := by
    intro x y r
    induction r with
    | refl => exact Iff.rfl
    | tail _ hxy ih => exact ih.trans (step _ _ hxy)
  exact (path _ _ (walks d)).symm

private theorem closed_of_noSingle {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (ok : NoSingle t h) (S : Finset V) :
    (Finset.univ.filter (fun e => ¬ (t e ∈ S ↔ h e ∈ S))).card ≠ 1 := by
  classical
  intro hc
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hc
  have cross : ∀ e, (¬ (t e ∈ S ↔ h e ∈ S)) ↔ e = d := by
    intro e
    have hm := Finset.ext_iff.mp hd e
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using hm
  apply (cross d).mpr rfl
  exact ok (fun v => v ∈ S) d (fun e he => by
    by_contra hn
    exact he ((cross e).mp hn))

private def spin {V : Type} (n : V → ℕ) : Equiv.Perm (Σ v, Fin (n v)) :=
  Equiv.sigmaCongrRight (fun v => finRotate (n v))

private theorem rotate_constant {n : ℕ} (P : Fin n → Prop)
    (step : ∀ i, P i ↔ P (finRotate n i)) (i j : Fin n) : P i ↔ P j := by
  have reach : ∀ (k : ℕ) (hk : k < n), P ⟨0, Nat.zero_lt_of_lt hk⟩ ↔ P ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact Iff.rfl
    | succ k ih =>
      intro hk
      have hprev : k < n := Nat.lt_trans (Nat.lt_succ_self k) hk
      have hs := step ⟨k, hprev⟩
      have inst : NeZero n := i.neZero
      have next : finRotate n ⟨k, hprev⟩ = ⟨k + 1, hk⟩ := by
        rw [finRotate_apply]
        exact Fin.ext (Fin.val_add_one_of_lt' hk)
      rw [next] at hs
      exact (ih hprev).trans hs
  exact (reach i.val i.isLt).symm.trans (reach j.val j.isLt)

private theorem perm_cross {W : Type} [Fintype W] (s : Equiv.Perm W)
    (P : W → Prop) (d : W) (other : ∀ w, w ≠ d → (P w ↔ P (s w))) :
    P d ↔ P (s d) := by
  classical
  let a (w : W) : ℤ := if P w then 1 else 0
  have hs : (∑ w, (a w - a (s w))) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp s a, sub_self]
  have hone : (∑ w, (a w - a (s w))) = a d - a (s d) := by
    apply Finset.sum_eq_single d
    · intro w _ hw
      simp [a, (other w hw).eq]
    · simp
  rw [hone, sub_eq_zero] at hs
  by_cases hd : P d <;> by_cases hr : P (s d) <;> simp_all [a]

private theorem expand_closed {V E : Type} [Fintype V] (n : V → ℕ)
    (a b : E → Σ v, Fin (n v)) (t h : E → V)
    (ha : ∀ e, (a e).1 = t e) (hb : ∀ e, (b e).1 = h e) (old : NoSingle t h) :
    NoSingle (Sum.elim a id) (Sum.elim b (spin n)) := by
  classical
  intro P d other
  cases d with
  | inr w =>
    exact perm_cross (spin n) P w (fun z hz => other (Sum.inr z) (by simpa using hz))
  | inl d =>
    have step (v : V) (i : Fin (n v)) :
        P ⟨v, i⟩ ↔ P ⟨v, finRotate (n v) i⟩ :=
      other (Sum.inr ⟨v, i⟩) (by simp)
    let Q (v : V) := ∃ i : Fin (n v), P ⟨v, i⟩
    have convert (w : Σ v, Fin (n v)) : Q w.1 ↔ P w := by
      rcases w with ⟨v, i⟩
      exact ⟨fun ⟨j, hj⟩ => (rotate_constant (fun k => P ⟨v, k⟩) (step v) j i).mp hj,
        fun hi => ⟨i, hi⟩⟩
    have atTail (e : E) : Q (t e) ↔ P (a e) := ha e ▸ convert (a e)
    have atHead (e : E) : Q (h e) ↔ P (b e) := hb e ▸ convert (b e)
    have hold := old Q d (fun e he =>
      (atTail e).trans ((other (Sum.inl e) (by simpa using he)).trans (atHead e).symm))
    exact (atTail d).symm.trans (hold.trans (atHead d))

private theorem fiber_indicator {V W : Type} [Fintype W] [DecidableEq V] [DecidableEq W]
    (p : W → V) (v : V) (z : W) (c : Field) :
    (∑ w ∈ Finset.univ.filter (fun w => p w = v), if z = w then c else 0) =
      if p z = v then c else 0 := by
  rw [Finset.sum_ite_eq]
  simp

private theorem collapse_balance {V E W : Type} [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq W] (p : W → V)
    (a b : E → W) (s : W → W) (hs : ∀ w, p (s w) = p w)
    (f : E ⊕ W → Field) (hf : ∀ w, balance (Sum.elim a id) (Sum.elim b s) f w = 0)
    (v : V) : balance (p ∘ a) (p ∘ b) (fun e => f (Sum.inl e)) v = 0 := by
  have hsum : (∑ w ∈ Finset.univ.filter (fun w => p w = v),
      balance (Sum.elim a id) (Sum.elim b s) f w) = 0 := by simp [hf]
  unfold balance at hsum ⊢
  rw [Finset.sum_comm] at hsum
  simp only [Finset.sum_sub_distrib, fiber_indicator, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, id_eq, hs] at hsum
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (add_right_cancel (sub_eq_zero.mp hsum))

private theorem expand_degree {E W : Type} [Fintype E] [Fintype W] [DecidableEq W]
    (port : E × Bool ≃ W) (s : Equiv.Perm W) (w : W) :
    degree (Sum.elim (fun e => port (e, false)) id)
      (Sum.elim (fun e => port (e, true)) s) w = 3 := by
  rw [degree_sum, Fintype.sum_sum_type]
  change (∑ e : E, ((if port (e, false) = w then 1 else 0) +
      (if port (e, true) = w then 1 else 0))) +
    (∑ z : W, ((if z = w then 1 else 0) + (if s z = w then 1 else 0))) = 3
  have ho : (∑ e : E, ((if port (e, false) = w then 1 else 0) +
      (if port (e, true) = w then 1 else 0))) = 1 := by
    let a (z : W) : ℕ := if z = w then 1 else 0
    have hh : (∑ eb : E × Bool, a (port eb)) = 1 := by
      rw [port.sum_comp a]
      simp [a]
    rw [Fintype.sum_prod_type] at hh
    simpa [a, Fintype.sum_bool, Nat.add_comm] using hh
  rw [ho, Finset.sum_add_distrib]
  let flag (z : W) : ℕ := if z = w then 1 else 0
  change 1 + ((∑ z, flag z) + ∑ z, flag (s z)) = 3
  rw [Equiv.sum_comp s flag]
  simp [flag]

private theorem balance_reindex {V E V' E' : Type} [Fintype E] [Fintype E']
    [DecidableEq V] [DecidableEq V'] (iv : V ≃ V') (ie : E ≃ E') (t h : E → V)
    (f : E' → Field) (v : V) :
    balance (iv ∘ t ∘ ie.symm) (iv ∘ h ∘ ie.symm) f (iv v) =
      balance t h (f ∘ ie) v := by
  unfold balance
  rw [← ie.sum_comp]
  simp

private theorem degree_reindex {V E V' E' : Type} [Fintype E] [Fintype E']
    [DecidableEq V] [DecidableEq V'] (iv : V ≃ V') (ie : E ≃ E') (t h : E → V)
    (v : V) : degree (iv ∘ t ∘ ie.symm) (iv ∘ h ∘ ie.symm) (iv v) = degree t h v := by
  rw [degree_sum, degree_sum, ← ie.sum_comp]
  simp

private theorem noSingle_reindex {V E V' E' : Type} (iv : V ≃ V') (ie : E ≃ E')
    (t h : E → V) (ok : NoSingle t h) :
    NoSingle (iv ∘ t ∘ ie.symm) (iv ∘ h ∘ ie.symm) := by
  intro P d others
  have hh := ok (P ∘ iv) (ie.symm d) (fun e he => by
    have hne : ie e ≠ d := fun eq => he (by simpa using congrArg ie.symm eq)
    simpa using others (ie e) hne)
  exact hh

end FiveFlowCubic

open FiveFlowCubic

theorem Conjectures.FiveFlow.CubicSplittingReduction : (by
  classical
  let K : Type := ZMod 5
  let BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Circ (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) : Prop :=
    ∀ v : V, BI V E t h f v = (0 : K)
  let Full (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∃ f : E → K, Circ V E t h f ∧ ∀ e : E, f e ≠ (0 : K)
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let Closed (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, (Cut V E t h S).card ≠ 1
  let Deg (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
  let Cubic (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ v : V, Deg V E t h v = 3
  let Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Reach (V E : Type) (t h : E → V) (p q : E → Prop) : V → V → Prop :=
    Relation.ReflTransGen (Arc V E t h p q)
  let Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Reach V E t h (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d)
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    Alt V E t h → ¬ Full V E t h →
    ∃ (n m : ℕ) (t' h' : Fin m → Fin n),
      Closed (Fin n) (Fin m) t' h' ∧ Cubic (Fin n) (Fin m) t' h' ∧ ¬ Full (Fin n) (Fin m) t' h') := by
  classical
  dsimp only
  intro V E _ _ _ _ t h walks noFlow
  -- The two ends of every edge occupy distinct positions, including for loops.
  let endpoint (z : E × Bool) : V := if z.2 then h z.1 else t z.1
  let n (v : V) := Fintype.card {z : E × Bool // endpoint z = v}
  let W := Σ v : V, Fin (n v)
  let port : E × Bool ≃ W :=
    (Equiv.sigmaFiberEquiv endpoint).symm.trans
      (Equiv.sigmaCongrRight (fun v => Fintype.equivFin {z : E × Bool // endpoint z = v}))
  have hport (z : E × Bool) : (port z).1 = endpoint z := rfl
  let a (e : E) : W := port (e, false)
  let b (e : E) : W := port (e, true)
  have ha (e : E) : (a e).1 = t e := hport (e, false)
  have hb (e : E) : (b e).1 = h e := hport (e, true)
  let T : E ⊕ W → W := Sum.elim a id
  let H : E ⊕ W → W := Sum.elim b (spin n)
  let iv := Fintype.equivFin W
  let ie := Fintype.equivFin (E ⊕ W)
  let t' := iv ∘ T ∘ ie.symm
  let h' := iv ∘ H ∘ ie.symm
  have good : NoSingle T H := expand_closed n a b t h ha hb (noSingle_of_walks t h walks)
  refine ⟨Fintype.card W, Fintype.card (E ⊕ W), t', h', ?_, ?_, ?_⟩
  · exact closed_of_noSingle t' h' (noSingle_reindex iv ie T H good)
  · intro v
    obtain ⟨w, rfl⟩ := iv.surjective v
    change degree t' h' (iv w) = 3
    rw [degree_reindex iv ie T H]
    exact expand_degree port (spin n) w
  · rintro ⟨f, hf, hn⟩
    apply noFlow
    refine ⟨fun e => f (ie (Sum.inl e)), ?_, fun e => hn _⟩
    intro v
    have hf' (w : W) : balance T H (f ∘ ie) w = 0 :=
      (balance_reindex iv ie T H f w).symm.trans (hf (iv w))
    have result := collapse_balance (fun w : W => w.1) a b (spin n)
      (fun _ => rfl) (f ∘ ie) hf' v
    change balance t h (fun e => f (ie (Sum.inl e))) v = 0
    simpa only [Function.comp_apply, ha, hb, balance] using result
