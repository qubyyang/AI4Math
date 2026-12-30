import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Defs

theorem Conjectures.LanglandsBridges.DanusSecondNormPolar : (by
  classical
  exact
    ∀ (k N P : Type) [Field k] [CharP k 2] [Group N]
      [AddCommGroup P] [Module k P] (δ : k) (v : N → P) (w : N → k) (β : P → k),
      (∀ a : k, a^2 ≠ δ) → Function.Surjective v →
      (∀ m n, v (m*n) = v m + v n) → (∀ a : k, ∀ x, β (a • x) = a^2 * β x) →
      let C := fun n => (w n)^2 + δ * (β (v n))^2
      (∀ m n, C (m*n) = C m + C n) →
      (∀ m n, w (m*n) = w m + w n) ∧
        ∀ (a b : k) (x y : P), β (a • x + b • y) = a^2 * β x + b^2 * β y) := by
  classical
  intro k N P _ _ _ _ _ δ v w β hδ hv_surj hv_mul hβ_smul
  dsimp only
  intro hC
  let normForm (s t : k) : k := s ^ 2 + δ * t ^ 2
  have norm_add (s t u z : k) :
      normForm (s + u) (t + z) = normForm s t + normForm u z := by
    simp only [normForm, CharTwo.add_sq, mul_add]
    exact add_add_add_comm _ _ _ _
  have norm_eq (s t u z : k) (h : normForm s t = normForm u z) :
      s = u ∧ t = z := by
    have hzero : normForm (s + u) (t + z) = 0 := by
      rw [norm_add, h, CharTwo.add_self_eq_zero]
    change (s + u) ^ 2 + δ * (t + z) ^ 2 = 0 at hzero
    have ht : t + z = 0 := by
      by_contra hne
      apply hδ ((s + u) / (t + z))
      rw [div_pow]
      exact (div_eq_iff (pow_ne_zero 2 hne)).2 (CharTwo.add_eq_zero.mp hzero)
    have hs : (s + u) ^ 2 = 0 := by
      simpa [ht] using hzero
    exact ⟨CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hs), CharTwo.add_eq_zero.mp ht⟩
  have hcoordinates (m n : N) :
      w (m * n) = w m + w n ∧ β (v (m * n)) = β (v m) + β (v n) := by
    apply norm_eq
    rw [norm_add]
    exact hC m n
  have hβ_add (x y : P) : β (x + y) = β x + β y := by
    obtain ⟨m, rfl⟩ := hv_surj x
    obtain ⟨n, rfl⟩ := hv_surj y
    simpa only [hv_mul m n] using (hcoordinates m n).2
  refine ⟨fun m n => (hcoordinates m n).1, ?_⟩
  intro a b x y
  rw [hβ_add, hβ_smul a x, hβ_smul b y]
