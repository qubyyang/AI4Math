import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB47AnnulusVsSquarefreeParityJointSurvival : (letI := Classical.propDecidable;
∀ (N : ℕ) (S : Finset ℕ) (R2 : ℝ → ℝ) (C_S X alpha delta : ℝ),
  1 ≤ N → 0 < C_S → 1 ≤ X → 0 ≤ delta → delta < 1 →
  (6 * C_S / Real.pi < alpha) →
  let H : ℝ := alpha * X ^ ((1 : ℝ) / 3);
  H ≤ X →
  (∀ x : ℝ, 1 ≤ x → |R2 x - Real.pi * x| ≤ C_S * x ^ ((1 : ℝ) / 3)) →
  (∀ n ∈ S, Squarefree n ∧ 0 < n) →
  ((6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ) ≤ (S.card : ℝ)) →
  (|Finset.sum S (fun n => (ArithmeticFunction.moebius n : ℝ))| ≤ delta * (S.card : ℝ)) →
  let S_odd : Finset ℕ := S.filter (fun n => ¬ Even n.primeFactors.card);
  ((Real.pi / 2) * H ≤ R2 (X + H) - R2 X) ∧
  (3 * C_S * X ^ ((1 : ℝ) / 3) < R2 (X + H) - R2 X) ∧
  (0 < ((1 - delta) / 2) * (6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ)) ∧
  (((1 - delta) / 2) * (6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ) ≤ (S_odd.card : ℝ))) := by
  intro N S R2 C_S X alpha delta hN hCS hX _ hdelta1 halpha H hHX hR2 hsq hScard hmob S_odd
  have hpi : 0 < Real.pi := Real.pi_pos
  have halpha_pos : 0 < alpha := lt_trans (by positivity) halpha
  have hXpos : 0 < X := by linarith
  have hX13_pos : 0 < X ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hXpos _
  have hH_pos : 0 < H := mul_pos halpha_pos hX13_pos
  have hXH_1 : 1 ≤ X + H := by linarith
  have hpow2 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
    have hle : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa using hle
  have hXH_pow : (X + H) ^ ((1 : ℝ) / 3) ≤ 2 * X ^ ((1 : ℝ) / 3) := by
    calc
      (X + H) ^ ((1 : ℝ) / 3) ≤ (2 * X) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * X ^ ((1 : ℝ) / 3) :=
        Real.mul_rpow (by norm_num) hXpos.le
      _ ≤ 2 * X ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hpow2 hX13_pos.le
  have hR_X := abs_le.mp (hR2 X hX)
  have hR_XH := abs_le.mp (hR2 (X + H) hXH_1)
  have hmargin : 3 * C_S * X ^ ((1 : ℝ) / 3) < (Real.pi / 2) * H := by
    have h1 : 6 * C_S < alpha * Real.pi := (div_lt_iff₀ hpi).mp halpha
    have h2 : 3 * C_S < (Real.pi / 2) * alpha := by linarith
    have h3 := mul_lt_mul_of_pos_right h2 hX13_pos
    simpa only [H, mul_assoc] using h3
  have hdiff_ge : Real.pi * H - 3 * C_S * X ^ ((1 : ℝ) / 3) ≤ R2 (X + H) - R2 X := by
    have h1 : C_S * (X + H) ^ ((1 : ℝ) / 3) ≤ 2 * C_S * X ^ ((1 : ℝ) / 3) := by
      nlinarith [hXH_pow, hCS]
    linarith [hR_X.2, hR_XH.1]
  have hpart1 : (Real.pi / 2) * H ≤ R2 (X + H) - R2 X := by linarith
  have hpart2 : 3 * C_S * X ^ ((1 : ℝ) / 3) < R2 (X + H) - R2 X := by linarith
  have hpi_gap : 0 < 6 / Real.pi ^ 2 - (3 : ℝ) / 5 := by
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
    have h6 : (3 : ℝ) / 5 < 6 / Real.pi ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hpi)]
      linarith
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hpart3 : 0 < ((1 - delta) / 2) * (6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ) := by
    have h1d : 0 < (1 - delta) / 2 := by linarith
    positivity
  -- Part 4: squarefree Möbius parity split
  let S_even : Finset ℕ :=
    @Finset.filter ℕ (fun n => Even n.primeFactors.card) (fun _ => Classical.propDecidable _) S
  have hdisj : Disjoint S_even S_odd := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h2).2
      ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h1).2
  have hunion : S_even ∪ S_odd = S := by
    ext n
    simp only [Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h).1
      · exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h).1
    · intro hn
      by_cases he : Even n.primeFactors.card
      · exact Or.inl ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hn, he⟩)
      · exact Or.inr ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hn, he⟩)
  have hcard_split : (S.card : ℝ) = (S_even.card : ℝ) + (S_odd.card : ℝ) := by
    have hnat : S.card = S_even.card + S_odd.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast hnat
  have hmob_eq : ∀ n ∈ S,
      (ArithmeticFunction.moebius n : ℝ) = (-1 : ℝ) ^ n.primeFactors.card := by
    intro n hn
    have hsqn : Squarefree n := (hsq n hn).1
    have hn0 : n ≠ 0 := Nat.ne_of_gt (hsq n hn).2
    have hcard_eq : ArithmeticFunction.cardFactors n = n.primeFactors.card := by
      have hnodup : n.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hn0).mp hsqn
      rw [ArithmeticFunction.cardFactors_apply, ← List.toFinset_card_of_nodup hnodup]
      rfl
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsqn, hcard_eq]
    norm_cast
  have hsum_even : Finset.sum S_even (fun n => (ArithmeticFunction.moebius n : ℝ)) = (S_even.card : ℝ) := by
    have h1 : Finset.sum S_even (fun n => (ArithmeticFunction.moebius n : ℝ)) =
        Finset.sum S_even (fun _ => (1 : ℝ)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hn
      rw [hmob_eq n hn'.1, hn'.2.neg_one_pow]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_odd : Finset.sum S_odd (fun n => (ArithmeticFunction.moebius n : ℝ)) = -(S_odd.card : ℝ) := by
    have h1 : Finset.sum S_odd (fun n => (ArithmeticFunction.moebius n : ℝ)) =
        Finset.sum S_odd (fun _ => (-1 : ℝ)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hn
      have hodd : Odd n.primeFactors.card := Nat.not_even_iff_odd.mp hn'.2
      rw [hmob_eq n hn'.1, hodd.neg_one_pow]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum_mob : Finset.sum S (fun n => (ArithmeticFunction.moebius n : ℝ)) =
      (S.card : ℝ) - 2 * (S_odd.card : ℝ) := by
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj, hsum_even, hsum_odd]
    linarith
  have hmob_ub : (S.card : ℝ) - 2 * (S_odd.card : ℝ) ≤ delta * (S.card : ℝ) := by
    have h := (abs_le.mp hmob).2
    linarith
  have hSodd_lb : ((1 - delta) / 2) * (S.card : ℝ) ≤ (S_odd.card : ℝ) := by linarith
  have hpart4 : ((1 - delta) / 2) * (6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ) ≤ (S_odd.card : ℝ) := by
    have h1 : ((1 - delta) / 2) * ((6 / Real.pi ^ 2 - (3 : ℝ) / 5) * (N : ℝ)) ≤
        ((1 - delta) / 2) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hScard (by linarith)
    linarith
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩
