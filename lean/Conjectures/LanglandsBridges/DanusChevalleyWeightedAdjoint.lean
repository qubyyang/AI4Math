import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Matrix.Mul

theorem Conjectures.LanglandsBridges.DanusChevalleyWeightedAdjoint : (by
  classical
  exact
    ∀ (k X I P : Type) [Field k] [CharZero k] [Fintype X]
      (m : X → ℕ) (θ : P → P) (σ : P) (c : P → I → k)
      (A B : I → Matrix X X k) (f : X → k),
      Function.Involutive θ → (∀ x, 0 < m x) → f ≠ 0 →
      ∀ δ : I → I, (∀ p i, c (θ p) i = c p (δ i)) →
      (∀ i x y, (m y : k) * A i x y = (m x : k) * B i y x) →
      let L := fun v : X → k => ∑ x, v x * f x / (m x : k)
      let τ := θ σ
      (∀ i v, L ((A i).mulVec v) = c τ i * L v) →
      (∃ v, L v ≠ 0) ∧ ∀ i, (B (δ i)).mulVec f = c σ i • f) := by
  classical
  intro k X I P _ _ _ m θ σ c A B f hθ hm hf δ hc hAB
  dsimp only
  intro hL
  have hm0 (x : X) : (m x : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hm x))
  have hsingle (y : X) :
      (∑ x, (Pi.single y (1 : k) : X → k) x * f x / (m x : k)) =
        f y / (m y : k) := by
    calc
      _ = (Pi.single y (1 : k) : X → k) y * f y / (m y : k) :=
        Fintype.sum_eq_single y (fun x hxy => by
          simp only [Pi.single_eq_of_ne hxy, zero_mul, zero_div])
      _ = _ := by simp only [Pi.single_eq_same, one_mul]
  have hweights (i : I) (x y : X) :
      A i x y / (m x : k) = B i y x / (m y : k) := by
    apply (div_eq_div_iff (hm0 x) (hm0 y)).mpr
    calc
      A i x y * (m y : k) = (m y : k) * A i x y := mul_comm _ _
      _ = (m x : k) * B i y x := hAB i x y
      _ = B i y x * (m x : k) := mul_comm _ _
  have hB (i : I) (y : X) : (B i).mulVec f y = c (θ σ) i * f y := by
    have h := hL i (Pi.single y (1 : k))
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, hsingle y] at h
    apply (div_left_inj₀ (hm0 y)).mp
    calc
      (B i).mulVec f y / (m y : k) = ∑ x, B i y x * f x / (m y : k) := by
        rw [Matrix.mulVec_apply_eq_sum, Finset.sum_div]
      _ = ∑ x, A i x y * f x / (m x : k) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        simp only [← div_mul_eq_mul_div₀, hweights i x y]
      _ = c (θ σ) i * (f y / (m y : k)) := h
      _ = (c (θ σ) i * f y) / (m y : k) := (mul_div_assoc _ _ _).symm
  constructor
  · have hne : ¬ ∀ x, f x = 0 := by
      intro h
      apply hf
      funext x
      exact h x
    obtain ⟨y, hy⟩ := Classical.not_forall.mp hne
    refine ⟨Pi.single y (1 : k), ?_⟩
    rw [hsingle y]
    exact div_ne_zero hy (hm0 y)
  · intro i
    funext y
    change (B (δ i)).mulVec f y = c σ i * f y
    calc
      _ = c (θ σ) (δ i) * f y := hB (δ i) y
      _ = c σ i * f y := by rw [← hc (θ σ) i, hθ σ]
