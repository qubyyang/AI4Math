import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarMixtureRankAlgebra
import Conjectures.Bsd.ShaAvStarComparisonRefl
import Conjectures.Bsd.ShaAvStarSmallError

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular

theorem Conjectures.Bsd.ShaAvStarApproxTmul : (((∀ {S X Y : Type} (k : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (e : Y ≃ X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k L t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Pure k (L.comap e) (t ∘ e)) ∧ (∀ {S X Y : Type} (k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (e : Y ≃ X) (t : X → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r L t → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Mixture k r (L.comap e) (t ∘ e)) ∧ (∀ {S X Y Z : Type} [Finite S] [Finite Y] [Finite Z] (b k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ) (P : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Z) (v : Z → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r L t N u → (∀ z, v z = 0 ∨ v z = 1 ∨ v z = -1) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b k r (L.prod P) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul t v) (N.prod P) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.tmul u v)))) := by
  classical
  have hp : ∀ {S X Y : Type} (k : ℕ) (L : Layout S X) (e : Y ≃ X) (t : X → ℚ),
      Pure k L t → Pure k (L.comap e) (t ∘ e) := by
    rintro S X Y k L e t ⟨f, hf, hs, ht⟩
    exact ⟨fun s => f s ∘ e, fun s x y h => hf s (e x) (e y) h,
      fun s y => hs s (e y), fun y => ht (e y)⟩
  have hm : ∀ {S X Y : Type} (k r : ℕ) (L : Layout S X) (e : Y ≃ X) (t : X → ℚ),
      Mixture k r L t → Mixture k r (L.comap e) (t ∘ e) := by
    rintro S X Y k r L e t ⟨I, d, f, hn, hf, ht⟩
    exact ⟨I, d, fun i => f i ∘ e, hn, fun i => hp k L e (f i) (hf i),
      fun y => ht (e y)⟩
  refine ⟨hp, hm, ?_⟩
  rintro S X Y Z _ _ _ b k r L t N u P v ⟨f, hf, herr⟩ hv
  letI := Fintype.ofFinite Y
  letI := Fintype.ofFinite Z
  let D : Z × Z → ℚ := fun p => if p.1 = p.2 then 1 else 0
  let e := Equiv.prodProdProdComm X Z Y Z
  let K := tmul f D ∘ e
  refine ⟨K, ?_, ?_⟩
  · have hd : Pure 0 (P.prod P) D := Conjectures.Bsd.ShaAvStarComparisonRefl.1 P
    have md := Conjectures.Bsd.ShaAvStarMixtureRankAlgebra.1 0 (P.prod P) D hd
    have hprod := Conjectures.Bsd.ShaAvStarMixtureRankAlgebra.2.2.2
      k 0 r 0 (L.prod N) (P.prod P) f D hf md
    have he : ((L.prod N).prod (P.prod P)).comap e = (L.prod P).prod (N.prod P) := by
      apply Layout.ext
      intro s a c
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩,
        fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩⟩
    rw [← he]
    exact hm k r _ e (tmul f D) hprod
  · rintro ⟨x, z⟩
    have happ : applyK K (tmul u v) (x, z) = applyK f u x * v z := by
      unfold applyK
      simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      change (∑ w : Z, f (x, y) * (if z = w then 1 else 0) * (u y * v w)) =
        f (x, y) * u y * v z
      rw [Finset.sum_eq_single z]
      · simp [mul_assoc]
      · intro w _ hw
        simp [Ne.symm hw]
      · simp
    rw [happ, tmul_apply, ← sub_mul]
    exact Conjectures.Bsd.ShaAvStarSmallError.2.2.2.2.2.2.2.2.2.2
      b _ (v z) (herr x) (hv z)
