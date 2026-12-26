import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarApproxTmul

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

theorem Conjectures.Bsd.ShaAvStarComparisonTmul : (((∀ {S X Y X' Y' : Type} (b k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ) (e : X' ≃ X) (e' : Y' ≃ Y), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r L t N u → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r (L.comap e) (t ∘ e) (N.comap e') (u ∘ e')) ∧ (∀ {Z : Type} (v : Z → ℚ), (∀ z, v z = 0 ∨ v z = 1 ∨ v z = -1) → ∀ (n : ℕ) (w : Fin n → Z), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow v n w = 0 ∨ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow v n w = 1 ∨ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tpow v n w = -1) ∧ (∀ {S X Y Z : Type} [Finite S] [Finite X] [Finite Y] [Finite Z] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ) (P : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Z) (v : Z → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison L t N u → (∀ z, v z = 0 ∨ v z = 1 ∨ v z = -1) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Comparison (L.prod P) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul t v) (N.prod P) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul u v)))) := by
  classical
  have reindex : ∀ {S X Y X' Y' : Type} (b k r : ℕ) (L : Layout S X) (t : X → ℚ)
      (N : Layout S Y) (u : Y → ℚ) (e : X' ≃ X) (e' : Y' ≃ Y),
      Approx b k r L t N u →
        Approx b k r (L.comap e) (t ∘ e) (N.comap e') (u ∘ e') := by
    rintro S X Y X' Y' b k r L t N u e e' ⟨f, hf, herr⟩
    let d := Equiv.prodCongr e e'
    refine ⟨f ∘ d, ?_, ?_⟩
    · exact Conjectures.Bsd.ShaAvStarApproxTmul.2.1 k r (L.prod N) d f hf
    · intro x
      have h : applyK (f ∘ d) (u ∘ e') x = applyK f u (e x) :=
        finsum_comp_equiv e' (f := fun y => f (e x, y) * u y)
      rw [h]
      exact herr (e x)
  have signs : ∀ {Z : Type} (v : Z → ℚ), (∀ z, v z = 0 ∨ v z = 1 ∨ v z = -1) →
      ∀ (n : ℕ) (w : Fin n → Z), tpow v n w = 0 ∨ tpow v n w = 1 ∨ tpow v n w = -1 := by
    intro Z v hv n w
    refine Finset.prod_induction (s := Finset.univ) (fun i => v (w i))
      (fun a => a = 0 ∨ a = 1 ∨ a = -1) ?_ (Or.inr (Or.inl rfl)) (fun i _ => hv (w i))
    rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> norm_num
  refine ⟨reindex, signs, ?_⟩
  intro S X Y Z _ _ _ _ L t N u P v hcomp hv c hc
  obtain ⟨k, hk⟩ := hcomp c hc
  refine ⟨k, hk.mono ?_⟩
  intro n hn
  let splitIdx (A : Type) : (Fin n → A × Z) ≃ (Fin n → A) × (Fin n → Z) :=
    Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => Z)
  have layoutEq {A : Type} (M : Layout S A) :
      ((M.pow n).prod (P.pow n)).comap (splitIdx A) = (M.prod P).pow n := by
    apply Layout.ext
    intro s a b
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have tensorEq {A : Type} (f : A → ℚ) :
      tmul (tpow f n) (tpow v n) ∘ splitIdx A = tpow (tmul f v) n := by
    funext w
    change (∏ i, f (w i).1) * (∏ i, v (w i).2) = ∏ i, f (w i).1 * v (w i).2
    rw [Finset.prod_mul_distrib]
  have hp := Conjectures.Bsd.ShaAvStarApproxTmul.2.2 (c * n) (k * n) (n / c)
    (L.pow n) (tpow t n) (N.pow n) (tpow u n) (P.pow n) (tpow v n) hn (signs v hv n)
  have h := reindex (c * n) (k * n) (n / c) _ _ _ _ (splitIdx X) (splitIdx Y) hp
  rw [layoutEq L, tensorEq t, layoutEq N, tensorEq u] at h
  exact h
