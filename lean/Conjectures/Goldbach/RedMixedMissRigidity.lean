import Conjectures.Goldbach.AtgQuarterMixedSaving

open Finset Real intervalIntegral AtgWheel

theorem Conjectures.Goldbach.RedMixedMissRigidity : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let F (n : ℕ) (f g : ℕ → ℝ) := ∫ t in (0:ℝ)..(1/4:ℝ), J n f g t
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let G (n : ℕ) := ∑ x ∈ S n, l x * l (n-x)
  exact ∀ ε : ℝ, 0 < ε → Ev fun n => S n = ∅ → |F n err err + F n model model| ≤ ε*n) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨N, hN, H⟩ := Conjectures.Goldbach.AtgQuarterMixedSaving (ε / 2) (by linarith)
  refine ⟨N, hN, ?_⟩
  intro n hn he hS
  change (Icc 3 (n - 3)).filter (fun x => x.Prime ∧ (n - x).Prime) = ∅ at hS
  have hno : ¬ ∃ x ∈ Icc 3 (n - 3), x.Prime ∧ (n - x).Prime := by
    rintro ⟨x, hx, hxp, hnp⟩
    have hxS : x ∈ (Icc 3 (n - 3)).filter (fun x => x.Prime ∧ (n - x).Prime) :=
      mem_filter.mpr ⟨hx, hxp, hnp⟩
    rw [hS] at hxS
    simp at hxS
  have hquarter : (∫ t in (0 : ℝ)..1/4, J n pr pr t) = 0 :=
    AtgWheel.quarter n he hno
  have hwave : ∀ t : ℝ, wave n pr t = wave n model t + wave n err t := by
    intro t
    unfold wave err
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by push_cast; ring)
  have hJ : J n pr pr = fun t => J n model model t + 2 * J n model err t + J n err err t := by
    funext t
    unfold J
    rw [hwave t]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring
  have hc_mm : Continuous (J n model model) := AtgWheel.cont n model model
  have hc_me : Continuous (J n model err) := AtgWheel.cont n model err
  have hc_ee : Continuous (J n err err) := AtgWheel.cont n err err
  let Imm := ∫ t in (0 : ℝ)..1/4, J n model model t
  let Ime := ∫ t in (0 : ℝ)..1/4, J n model err t
  let Iee := ∫ t in (0 : ℝ)..1/4, J n err err t
  have hint_mm := hc_mm.intervalIntegrable (0 : ℝ) (1/4) (μ := MeasureTheory.volume)
  have hint_me := (show Continuous (fun t : ℝ => (2 : ℝ) * J n model err t) from
    continuous_const.mul hc_me).intervalIntegrable (0 : ℝ) (1/4)
    (μ := MeasureTheory.volume)
  have hint_ee := hc_ee.intervalIntegrable (0 : ℝ) (1/4)
    (μ := MeasureTheory.volume)
  have hsplit : (∫ t in (0 : ℝ)..1/4, J n pr pr t) = Imm + 2 * Ime + Iee := by
    rw [hJ, integral_add (hint_mm.add hint_me) hint_ee, integral_add hint_mm hint_me,
      integral_const_mul]
  have hrel : Iee + Imm = (-2 : ℝ) * Ime := by
    linarith only [hquarter, hsplit]
  have hsave : |Ime| ≤ (ε / 2) * n := by
    exact H n hn he
  change |Iee + Imm| ≤ ε * (n : ℝ)
  calc
    |Iee + Imm| = |(-2 : ℝ) * Ime| := by rw [hrel]
    _ = 2 * |Ime| := by rw [abs_mul]; norm_num
    _ ≤ 2 * ((ε / 2) * (n : ℝ)) := by linarith only [hsave]
    _ = ε * (n : ℝ) := by ring
