import Mathlib

theorem Conjectures.Goldbach.ExploreBuchstabIdentityTwoScaleExactSifting : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (w : ℕ → ℝ) (z₁ z₂ : ℝ),
  (∀ n ∈ A, 2 ≤ n) → 2 ≤ z₁ → z₁ < z₂ →
  let S_w : Finset ℕ → ℝ → ℝ := fun B z =>
    ∑ n ∈ B.filter (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → z ≤ (r : ℝ)), w n;
  let P_mid : Finset ℕ := (Finset.Icc 2 (Nat.ceil z₂)).filter
    (fun p : ℕ => Nat.Prime p ∧ z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂);
  S_w A z₂ = S_w A z₁ - ∑ p ∈ P_mid, S_w (A.filter (fun n : ℕ => p ∣ n)) (p : ℝ)) := by
  intro A w z₁ z₂ hA2 _ hzlt S_w P_mid
  let F₁ : Finset ℕ :=
    @Finset.filter ℕ (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → z₁ ≤ (r : ℝ))
      (fun _ => Classical.propDecidable _) A
  let F₂ : Finset ℕ :=
    @Finset.filter ℕ (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → z₂ ≤ (r : ℝ))
      (fun _ => Classical.propDecidable _) A
  let Ap : ℕ → Finset ℕ := fun p =>
    @Finset.filter ℕ (fun n : ℕ => p ∣ n) (fun _ => Classical.propDecidable _) A
  let Fp : ℕ → Finset ℕ := fun p =>
    @Finset.filter ℕ (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → (p : ℝ) ≤ (r : ℝ))
      (fun _ => Classical.propDecidable _) (Ap p)
  have memP {p : ℕ} : p ∈ P_mid ↔
      p ∈ Finset.Icc 2 (Nat.ceil z₂) ∧ Nat.Prime p ∧ z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂ :=
    @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
  have memF₁ {n : ℕ} : n ∈ F₁ ↔ n ∈ A ∧ ∀ r : ℕ, Nat.Prime r → r ∣ n → z₁ ≤ (r : ℝ) :=
    @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
  have memF₂ {n : ℕ} : n ∈ F₂ ↔ n ∈ A ∧ ∀ r : ℕ, Nat.Prime r → r ∣ n → z₂ ≤ (r : ℝ) :=
    @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
  have memAp {p n : ℕ} : n ∈ Ap p ↔ n ∈ A ∧ p ∣ n :=
    @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
  have memFp {p n : ℕ} : n ∈ Fp p ↔
      n ∈ Ap p ∧ ∀ r : ℕ, Nat.Prime r → r ∣ n → (p : ℝ) ≤ (r : ℝ) :=
    @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
  have hdisj_bi : Set.PairwiseDisjoint (P_mid : Set ℕ) Fp := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn₁ hn₂
    have hp₁' := (memP.mp (Finset.mem_coe.mp hp₁)).2.1
    have hp₂' := (memP.mp (Finset.mem_coe.mp hp₂)).2.1
    have h1 := memFp.mp hn₁
    have h2 := memFp.mp hn₂
    have hd1 : p₁ ∣ n := (memAp.mp h1.1).2
    have hd2 : p₂ ∣ n := (memAp.mp h2.1).2
    have hle1 : (p₁ : ℝ) ≤ (p₂ : ℝ) := h1.2 p₂ hp₂' hd2
    have hle2 : (p₂ : ℝ) ≤ (p₁ : ℝ) := h2.2 p₁ hp₁' hd1
    exact hne (Nat.cast_injective (le_antisymm hle1 hle2))
  have hdisj : Disjoint F₂ (P_mid.biUnion Fp) := by
    rw [Finset.disjoint_left]
    intro n hn₂ hnbi
    obtain ⟨p, hp, hnp⟩ := Finset.mem_biUnion.mp hnbi
    have hp' := (memP.mp hp).2
    have hpdvd : p ∣ n := (memAp.mp (memFp.mp hnp).1).2
    have hge : z₂ ≤ (p : ℝ) := (memF₂.mp hn₂).2 p hp'.1 hpdvd
    linarith [hp'.2.2]
  have hunion : F₁ = F₂ ∪ P_mid.biUnion Fp := by
    ext n
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro hn₁
      have hn₁' := memF₁.mp hn₁
      by_cases h2 : ∀ r : ℕ, Nat.Prime r → r ∣ n → z₂ ≤ (r : ℝ)
      · exact Or.inl (memF₂.mpr ⟨hn₁'.1, h2⟩)
      · right
        have hnot : ∃ r : ℕ, Nat.Prime r ∧ r ∣ n ∧ (r : ℝ) < z₂ := by
          by_contra hall
          apply h2
          intro r hr hrdvd
          by_contra hlt
          exact hall ⟨r, hr, hrdvd, lt_of_not_ge hlt⟩
        obtain ⟨r, hr, hrdvd, hrlt⟩ := hnot
        let p : ℕ := n.minFac
        have hn_ne1 : n ≠ 1 :=
          Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_lt_succ Nat.zero_lt_one) (hA2 n hn₁'.1))
        have hp : Nat.Prime p := Nat.minFac_prime hn_ne1
        have hpdvd : p ∣ n := Nat.minFac_dvd n
        have hpr : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrdvd
        have hp_lt : (p : ℝ) < z₂ := lt_of_le_of_lt (by exact_mod_cast hpr) hrlt
        have hp_ge : z₁ ≤ (p : ℝ) := hn₁'.2 p hp hpdvd
        have hp_ceil : p ≤ Nat.ceil z₂ := by
          exact_mod_cast (show (p : ℝ) ≤ (Nat.ceil z₂ : ℝ) from hp_lt.le.trans (Nat.le_ceil z₂))
        have hp_mid : p ∈ P_mid :=
          memP.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_ceil⟩, hp, hp_ge, hp_lt⟩
        have hn_fp : n ∈ Fp p :=
          memFp.mpr ⟨memAp.mpr ⟨hn₁'.1, hpdvd⟩, fun q hq hqdvd =>
            by exact_mod_cast Nat.minFac_le_of_dvd hq.two_le hqdvd⟩
        exact ⟨p, hp_mid, hn_fp⟩
    · rintro (hn₂ | ⟨p, hp, hnp⟩)
      · have hn₂' := memF₂.mp hn₂
        exact memF₁.mpr ⟨hn₂'.1, fun r hr hrdvd => hzlt.le.trans (hn₂'.2 r hr hrdvd)⟩
      · have hp' := (memP.mp hp).2
        have hnp' := memFp.mp hnp
        have hnA : n ∈ A := (memAp.mp hnp'.1).1
        exact memF₁.mpr ⟨hnA, fun r hr hrdvd => hp'.2.1.trans (hnp'.2 r hr hrdvd)⟩
  have hsum : S_w A z₁ = S_w A z₂ + ∑ p ∈ P_mid, S_w (Ap p) (p : ℝ) := by
    change ∑ n ∈ F₁, w n = (∑ n ∈ F₂, w n) + ∑ p ∈ P_mid, ∑ n ∈ Fp p, w n
    rw [hunion, Finset.sum_union hdisj, Finset.sum_biUnion hdisj_bi]
  change S_w A z₂ = S_w A z₁ - ∑ p ∈ P_mid, S_w (Ap p) (p : ℝ)
  linarith
