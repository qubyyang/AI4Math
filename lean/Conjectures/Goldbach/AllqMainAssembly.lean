import Mathlib

theorem Conjectures.Goldbach.AllqMainAssembly : (∀ (Datum : Type) (deg len : Datum → ℕ) (count pred : Datum → ℝ) (p : ℕ),
  let allowance : ℝ := if p = 2 ∨ p = 3 then 0 else (397333503283433615 : ℝ) / 10 ^ 18
  (∀ A : Datum, 0 < pred A) →
  (∀ s : ℕ → Datum,
    (∀ N : ℕ, ∀ᶠ i in Filter.atTop, N ≤ deg (s i)) →
    (∀ δ : ℝ, 0 < δ → ∀ᶠ i in Filter.atTop, (len (s i) : ℝ) ≤ δ * deg (s i)) →
    ∀ η : ℝ, 0 < η → ∀ᶠ i in Filter.atTop, |count (s i) / pred (s i) - 1| ≤ allowance + 7 * η) →
  (∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ A : Datum, N ≤ deg A → (len A : ℝ) ≤ ε * deg A →
    (3 / 5 : ℝ) * pred A ≤ count A) ∧
  ((p = 2 ∨ p = 3) → ∀ (D : ℕ → ℝ),
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, D n ≤ δ * n) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ A : Datum, N ≤ deg A → (len A : ℝ) ≤ D (deg A) →
      |count A / pred A - 1| < ε)) := by
  classical
  intro Datum deg len count pred p
  dsimp only
  intro hpred htest
  let allowance : ℝ :=
    if p = 2 ∨ p = 3 then 0 else (397333503283433615 : ℝ) / 10 ^ 18
  have degEventually (s : ℕ → Datum) (hs : ∀ i, i ≤ deg (s i)) (N : ℕ) :
      ∀ᶠ i in Filter.atTop, N ≤ deg (s i) :=
    Filter.eventually_atTop.mpr ⟨N, fun i hi => hi.trans (hs i)⟩
  constructor
  · by_contra h
    push_neg at h
    have hex (i : ℕ) : ∃ A : Datum, i ≤ deg A ∧
        (len A : ℝ) ≤ (1 / ((i : ℝ) + 1)) * deg A ∧
        count A < (3 / 5 : ℝ) * pred A :=
      h _ (div_pos zero_lt_one (by positivity)) i
    choose s hsdeg hslen hsbad using hex
    have hlen (δ : ℝ) (hδ : 0 < δ) :
        ∀ᶠ i in Filter.atTop, (len (s i) : ℝ) ≤ δ * deg (s i) := by
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
      refine Filter.eventually_atTop.mpr ⟨k, fun i hi => ?_⟩
      have hki : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      have hden : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hsmall : 1 / ((i : ℝ) + 1) ≤ δ := by
        apply (div_le_iff₀ hden).2
        have hlt := (div_lt_iff₀ hδ).1 hk
        rw [mul_comm]
        exact hlt.le.trans (mul_le_mul_of_nonneg_right
          (hki.trans (le_add_of_nonneg_right zero_le_one)) hδ.le)
      exact (hslen i).trans (mul_le_mul_of_nonneg_right hsmall (by positivity))
    have hgap : allowance < (2 / 5 : ℝ) := by
      unfold allowance
      split <;> norm_num
    let η : ℝ := (2 / 5 - allowance) / 14
    have hη : 0 < η := div_pos (sub_pos.mpr hgap) (by norm_num)
    obtain ⟨M, hM⟩ :=
      Filter.eventually_atTop.mp (htest s (degEventually s hsdeg) hlen η hη)
    have herr : |count (s M) / pred (s M) - 1| ≤ allowance + 7 * η :=
      hM M le_rfl
    have hratio := (div_lt_iff₀ (hpred (s M))).2 (hsbad M)
    have hlower := (abs_le.mp herr).1
    dsimp [η] at hlower
    linarith
  · intro hp D hD ε hε
    by_contra h
    push_neg at h
    choose s hsdeg hslen hsbad using h
    have hlen (δ : ℝ) (hδ : 0 < δ) :
        ∀ᶠ i in Filter.atTop, (len (s i) : ℝ) ≤ δ * deg (s i) := by
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hD δ hδ)
      exact Filter.eventually_atTop.mpr
        ⟨K, fun i hi => (hslen i).trans (hK _ (hi.trans (hsdeg i)))⟩
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (htest s (degEventually s hsdeg) hlen (ε / 14) (div_pos hε (by norm_num)))
    have herr := hM M le_rfl
    simp [hp] at herr
    linarith [hsbad M]
