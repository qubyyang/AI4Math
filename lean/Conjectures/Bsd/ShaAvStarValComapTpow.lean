import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarPureVal
import Conjectures.Bsd.ShaAvStarValDirect

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarValComapTpow : (((∀ {S X X' : Type} [Finite X] [Finite X'] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (e : X' ≃ X) (t : X → ℚ), p.val (L.comap e) (t ∘ e) = p.val L t) ∧ (∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (n : ℕ), p.val (L.pow n) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow t n) = n • p.val L t) ∧ (∀ {S X : Type} [Finite X] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (n : ℕ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.toFlexPrice (L.pow n) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow t n) = n * Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.toFlexPrice L t) ∧ (∀ {S X Y : Type} [Finite X] [Finite Y] {W : Finset S → ℝ} (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (t : X → ℚ) (u : Y → ℚ) (n : ℕ), p.val ((L.prod N).pow n) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul t u) n) = p.val (L.pow n) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow t n) + p.val (N.pow n) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow u n)))) := by
  classical
  have hpull : ∀ {S X Y : Type} [Finite X] [Finite Y] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (M : Layout S Y)
      (f : Y → X) (t : X → ℚ), M.Local L f → p.val M (t ∘ f) ≤ p.val L t := by
    intro S X Y _ _ W p L M f t hf
    let _ := Fintype.ofFinite X
    apply p.mono_kernel (f := fun q : X × Y => if q.1 = f q.2 then (1 : ℚ) else 0)
    · exact Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M))
    · intro q
      by_cases h : q.1 = f q.2 <;> simp [h, trivAV]
    · intro y
      simp [Function.comp_apply, mul_ite]
  have hcomap : ∀ {S X X' : Type} [Finite X] [Finite X'] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (e : X' ≃ X) (t : X → ℚ),
      p.val (L.comap e) (t ∘ e) = p.val L t := by
    intro S X X' _ _ W p L e t
    refine le_antisymm (hpull p L (L.comap e) e t (L.local_comap e)) ?_
    have h := hpull p (L.comap e) L e.symm (t ∘ e) (L.local_comap_symm e)
    have he : (t ∘ e) ∘ e.symm = t := by funext x; simp
    rw [he] at h
    exact h
  have hpow : ∀ {S X : Type} [Finite X] {W : Finset S → ℝ}
      (p : Price W (trivAV ℚ)) (L : Layout S X) (t : X → ℚ) (n : ℕ),
      p.val (L.pow n) (tpow t n) = n • p.val L t := by
    intro S X _ W p L t n
    induction n with
    | zero =>
      let e : (Fin 0 → X) ≃ PUnit :=
        ⟨fun _ => PUnit.unit, fun _ i => Fin.elim0 i,
          fun _ => funext fun i => Fin.elim0 i, fun _ => Subsingleton.elim _ _⟩
      have hL : L.pow 0 = (Layout.subsingle S PUnit).comap e := by
        apply Layout.ext
        intro s x y
        exact ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩
      have ht : tpow t 0 = (fun _ : PUnit => (1 : ℚ)) ∘ e := by
        funext x
        simp
      rw [hL, ht, hcomap, Conjectures.Bsd.ShaAvStarPureVal.1 p, zero_smul]
    | succ n ih =>
      let e : (Fin (n + 1) → X) ≃ X × (Fin n → X) :=
        (Fin.consEquiv (fun _ : Fin (n + 1) => X)).symm
      have hL : L.pow (n + 1) = (L.prod (L.pow n)).comap e := by
        apply Layout.ext
        intro s x y
        change (∀ i, L.rel s (x i) (y i)) ↔
          L.rel s (x 0) (y 0) ∧ ∀ i : Fin n, L.rel s (x i.succ) (y i.succ)
        exact ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun h i => Fin.cases h.1 h.2 i⟩
      have ht : tpow t (n + 1) = tmul t (tpow t n) ∘ e := by
        funext x
        exact Fin.prod_univ_succ (fun i => t (x i))
      rw [hL, ht, hcomap, p.val_tmul, ih, succ_nsmul, add_comm]
  refine ⟨hcomap, hpow, ?_, ?_⟩
  · intro S X _ W p L t n
    unfold FlexPrice.real
    rw [hpow]
    by_cases h : p.val L t = ⊥
    · rw [h]
      cases n with
      | zero =>
        rw [zero_smul, Nat.cast_zero, zero_mul]
        rfl
      | succ n => rw [succ_nsmul, WithBot.add_bot, WithBot.unbotD_bot, mul_zero]
    · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp h
      rw [← ha, ← WithBot.coe_nsmul, WithBot.unbotD_coe, WithBot.unbotD_coe,
        nsmul_eq_mul]
  · intro S X Y _ _ W p L N t u n
    rw [hpow, hpow, hpow, p.val_tmul, smul_add]
