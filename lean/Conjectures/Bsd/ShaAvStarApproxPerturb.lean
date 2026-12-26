import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarMixtureEntry
import Conjectures.Bsd.ShaAvStarErrorSum
import Conjectures.Bsd.ShaAvStarSmallError

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor

theorem Conjectures.Bsd.ShaAvStarApproxPerturb : (((∀ {S X Y : Type} [Fintype S] [Fintype Y] {b' k r m q : ℕ}, r + k * Fintype.card S ≤ m → Fintype.card Y ≤ 2 ^ q → ∀ (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u v : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx (b' + 1 + m + q) k r L t N u → (∀ y, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error (b' + 1 + m + q) (u y - v y)) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx b' k r L t N v) ∧ (∀ {S X Y : Type} [Fintype S] [Fintype Y] (k r : ℕ) (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S X) (t : X → ℚ) (N : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout S Y) (u : Y → ℚ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx (r + k * Fintype.card S + Fintype.card Y + 1) k r L t N u → ∀ v : Y → ℚ, (∀ y, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Error (r + k * Fintype.card S + Fintype.card Y + 1) (u y - v y)) → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Approx 0 k r L t N v))) := by
  have perturb {S X Y : Type} [Fintype S] [Fintype Y] {b' k r m q : ℕ}
      (hm : r + k * Fintype.card S ≤ m) (hq : Fintype.card Y ≤ 2 ^ q)
      (L : Layout S X) (t : X → ℚ) (N : Layout S Y) (u v : Y → ℚ)
      (hu : Approx (b' + 1 + m + q) k r L t N u)
      (huv : ∀ y, Error (b' + 1 + m + q) (u y - v y)) :
      Approx b' k r L t N v := by
    obtain ⟨f, hf, herr, hentry⟩ :=
      Conjectures.Bsd.ShaAvStarMixtureEntry.2.2.2.2 _ k r L t N u hu
    obtain ⟨_, _, _, _, _, hsmall, _, _, hmono, hadd, _⟩ :=
      Conjectures.Bsd.ShaAvStarSmallError
    have hcoeff (p : X × Y) :
        Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small m (f p) := by
      apply hsmall hm (f p)
      obtain ⟨hbound, a, ha⟩ := hentry p
      unfold Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.Small
      rw [pow_add, pow_mul]
      refine ⟨hbound, (2 : ℤ) ^ r * a, ?_⟩
      rw [mul_left_comm, ha]
      norm_num
    refine ⟨f, hf, ?_⟩
    intro x
    have hfirst := hmono (show b' + 1 ≤ b' + 1 + m + q by omega) _ (herr x)
    have hsecond := Conjectures.Bsd.ShaAvStarErrorSum.2.1
      (b' := b' + 1) (m := m) (q := q) hq f u v x
      (fun y => (hcoeff (x, y)).1) (fun y => (hcoeff (x, y)).2) huv
    simpa only [sub_add_sub_cancel] using hadd b' _ _ hfirst hsecond
  refine ⟨@perturb, ?_⟩
  intro S X Y instS instY k r L t N u hu v huv
  have heq : 0 + 1 + (r + k * Fintype.card S) + Fintype.card Y =
      r + k * Fintype.card S + Fintype.card Y + 1 := by omega
  have hcard : Fintype.card Y ≤ 2 ^ Fintype.card Y := Nat.lt_two_pow_self.le
  apply perturb (b' := 0) (m := r + k * Fintype.card S) (q := Fintype.card Y)
    le_rfl hcard L t N u v
  · rwa [heq]
  · rwa [heq]
