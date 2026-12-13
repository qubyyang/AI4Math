import Conjectures.LonelyRunner.CoreForbiddenOverlap
import Conjectures.LonelyRunner.LargePrimeCommonShiftMeasure.TimeMeasure

theorem Conjectures.LonelyRunner.LargePrimeCommonShiftMeasure : (by
  classical
  exact
    let T : ℕ := 2609286180043468971676
    let Dsq : ℕ := 3 ^ 9 * 39 ^ 16 * 49 ^ 2
    ∀ (p : ℕ) (hprime : p.Prime), T ≤ p →
    letI : NeZero p := ⟨hprime.ne_zero⟩
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let Row := Fin 11 → ℤ
    let short : ℕ → ℕ → Row → Prop := fun H k r =>
      (∀ j, (r j).natAbs ≤ H) ∧ (Finset.univ.filter (fun j => r j ≠ 0)).card ≤ k
    let mix : (Fin 9 → Row) → Prop := fun R =>
      ∀ i, short (if i.val < 8 then 39 else 49) 3 (R i)
    let independent : {n : ℕ} → (Fin n → Row) → Prop := fun R =>
      LinearIndependent (ZMod p) (fun i j => (R i j : ZMod p))
    let zero : Row → (Fin 11 → ZMod p) → Prop := fun r u =>
      (∑ j, (r j : ZMod p) * u j) = 0
    (∀ (u : Fin 11 → ZMod p), (∀ i, u i ≠ 0) →
      (∀ (z : Fin 11 → ℝ),
        let good : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter (fun l : ZMod p =>
          ∀ i, (1 : ℝ) / 20 < ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)))
        1 / 4000 - 11 / (p : ℝ) ≤ (good.card : ℝ) / (p : ℝ)) ∨
      (∃ (U : ZMod p) (d : Fin 11 → ℤ), U ≠ 0 ∧
        (∀ i, d i ≠ 0 ∧ u i = (d i : ZMod p) * U) ∧
        (∑ i, (d i).natAbs) ^ 2 ≤ 22 * 378 ^ 2 * Dsq) ∨
      (∃ (J : Finset (Fin 11)) (U₁ U₂ : ZMod p) (d : Fin 11 → ℤ),
        J.Nonempty ∧ (∃ i, i ∉ J) ∧ U₁ ≠ 0 ∧ U₂ ≠ 0 ∧
        (∀ i, d i ≠ 0 ∧ u i = (d i : ZMod p) * (if i ∈ J then U₁ else U₂)) ∧
        ((∑ i ∈ J, (d i).natAbs) *
          (∑ i ∈ Finset.univ.filter (fun i => i ∉ J), (d i).natAbs)) ^ 2 ≤ 30 * Dsq)) ∧
    (∀ (v : Fin 19 → ℕ), Function.Injective v → (∀ i, 0 < v i) →
      (Finset.univ.filter (fun i => p ∣ v i)).card = 8 →
      (17 : ℝ) / (950 * (T : ℝ)) ≤ MeasureTheory.volume.real
        {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i, (1 : ℝ) / 20 < ρ ((v i : ℝ) * t)}) ∧
    (∀ (R : Fin 9 → Row) (e : Row) (u : Fin 11 → ZMod p),
      mix R → short 378 2 e → (∀ j, u j ≠ 0) →
      (∀ i, zero (R i) u) → zero e u →
      let A : Fin 10 → Row := Fin.snoc R e
      independent A →
      let d : Row := fun j => (-1 : ℤ)^j.val *
        Matrix.det (fun i k : Fin 10 => A i (j.succAbove k))
      (∀ i, (∑ j, A i j * d j) = 0) ∧
      (∑ j, (d j)^2) = Matrix.det (fun i k : Fin 10 => ∑ j, A i j * A k j) ∧
      (∑ j, ((d j).natAbs)^2) ≤ 2 * 378^2 * Dsq ∧
      (∑ j, (d j).natAbs)^2 ≤ 22 * 378^2 * Dsq ∧
      ∃ U : ZMod p, U ≠ 0 ∧ ∀ j, u j = (d j : ZMod p) * U) ∧
    (∀ (R E : Fin 9 → Row) (J : Finset (Fin 11)) (u : Fin 11 → ZMod p),
      mix R → independent R → independent E → (∀ j, u j ≠ 0) →
      J.Nonempty → (∃ j, j ∉ J) →
      (∀ i, zero (R i) u ∧ zero (E i) u ∧ short 378 2 (E i) ∧
        ((∀ j, j ∉ J → E i j = 0) ∨ (∀ j ∈ J, E i j = 0)) ∧
        ¬ independent (Fin.snoc R (E i))) →
      ∃ (a b : Row) (γ : ℤ)
        (skip : Fin 11 → Fin 11 → (Fin 9 ↪ Fin 11)),
        γ ≠ 0 ∧
        (∀ j, (j ∈ J ↔ a j ≠ 0) ∧ (j ∉ J ↔ b j ≠ 0)) ∧
        (List.ofFn (fun j => (a j).natAbs)).foldl Nat.gcd 0 = 1 ∧
        (List.ofFn (fun j => (b j).natAbs)).foldl Nat.gcd 0 = 1 ∧
        (∀ i, (∑ j, R i j * a j) = 0 ∧ (∑ j, R i j * b j) = 0) ∧
        (∀ i j, i < j →
          StrictMono (skip i j) ∧ (∀ k, skip i j k ≠ i ∧ skip i j k ≠ j) ∧
          (-1 : ℤ)^(i.val+j.val) *
            Matrix.det (fun r k : Fin 9 => R r (skip i j k)) =
            γ * (a i * b j - a j * b i)) ∧
        ((∑ j, (a j).natAbs) * (∑ j, (b j).natAbs))^2 ≤ 30 * Dsq ∧
        ∃ U₁ U₂ : ZMod p, U₁ ≠ 0 ∧ U₂ ≠ 0 ∧
          ∀ j, u j = (a j : ZMod p) * U₁ + (b j : ZMod p) * U₂) ∧
    (∀ (K₁ K₂ : ℕ) (U₁ U₂ : ZMod p) (s₁ s₂ : ℝ),
      0 < K₁ → 0 < K₂ → U₁ ≠ 0 → U₂ ≠ 0 → 60 * max K₁ K₂ < p →
      let noShort : Prop := ∀ a b : ℤ, a.natAbs < 60*K₁ → b.natAbs < 60*K₂ →
        (a : ZMod p)*U₁ + (b : ZMod p)*U₂ = 0 → a = 0 ∧ b = 0
      let hits : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter (fun l : ZMod p =>
        Int.fract (((l*U₁).val : ℝ) / (p : ℝ) - s₁) ≤ 1/(20*(K₁ : ℝ)) ∧
        Int.fract (((l*U₂).val : ℝ) / (p : ℝ) - s₂) ≤ 1/(20*(K₂ : ℝ)))
      (noShort → 1/(1200*(K₁ : ℝ)*(K₂ : ℝ)) ≤ (hits.card : ℝ)/(p : ℝ)) ∧
      (¬ noShort → ∃ (U : ZMod p) (a b : ℤ),
        U ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ U₁ = (a : ZMod p)*U ∧ U₂ = (b : ZMod p)*U ∧
        a.natAbs*K₁ + b.natAbs*K₂ < 120*K₁*K₂))) :=
  LargePrimeCommonShift.ofCoreOverlap Conjectures.LonelyRunner.CoreForbiddenOverlap.1
