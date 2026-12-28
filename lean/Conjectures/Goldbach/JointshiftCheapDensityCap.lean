import Conjectures.Goldbach.RoughShiftCertificate

theorem Conjectures.Goldbach.JointshiftCheapDensityCap : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let miss (n : ℕ) := ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q
  let Y (n : ℕ) := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B (n : ℕ) := (Finset.Ico 2 n).filter fun x => (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let b (n : ℕ) := ((B n).card:ℝ) / Y n
  let F (n : ℕ) (A : Finset ℕ) := ∑ a ∈ A, ∑ c ∈ A.erase a,
    ((((B n) ×ˢ (B n)).filter fun uv => uv.1+a = uv.2+c).card:ℝ)
  let ok (n : ℕ) (A : Finset ℕ) := (∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*Y n
  let cheap (n : ℕ) (t : ℝ) := ∃ A : Finset ℕ, ok n A ∧ (n:ℝ)*F n A ≤ t*((A.card:ℝ)*Y n)^2
  exact Ev fun n => cheap n (6352452/1000000) → b n < 259/100) := by
  classical
  refine ⟨4, le_rfl, ?_⟩
  intro n hn _
  let Y := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1-1/((p.1:ℝ)-1)^2 else 1) *
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/(p-2:ℝ)) * (n:ℝ)/(Real.log n)^2
  let B := (Finset.Ico 2 n).filter fun x =>
    (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
  let F (A : Finset ℕ) := ∑ a ∈ A, ∑ c ∈ A.erase a,
    (((B ×ˢ B).filter fun uv => uv.1+a = uv.2+c).card:ℝ)
  change (∃ A : Finset ℕ, ((∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*Y) ∧
    (n:ℝ)*F A ≤ (6352452/1000000)*((A.card:ℝ)*Y)^2) → (B.card:ℝ)/Y < 259/100
  rintro ⟨A, ⟨ha, hw⟩, hf⟩
  let X := (A.card : ℝ) * Y
  let T := (A.card : ℝ) * B.card
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : 10 * (n : ℝ) ≤ X := hw
  have hx_pos : 0 < X := by linarith only [hn_pos, hx]
  have hy : 0 < Y := by
    by_contra! h
    have hnonpos : X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    exact (not_lt_of_ge hnonpos) hx_pos
  have hb : ∀ u ∈ B, u < n := fun u hu =>
    (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).2
  have he : T^2 ≤ (101/100 * (n:ℝ)) * (F A + T) :=
    RoughCertificate.energy n B A hb ha
  have hf' : (n:ℝ)*F A ≤ (6352452/1000000)*X^2 := hf
  apply lt_of_not_ge
  intro hbad
  have ht : (259/100 : ℝ) * X ≤ T := by
    calc
      (259/100 : ℝ) * X = (A.card : ℝ) * ((259/100 : ℝ) * Y) := by
        dsimp only [X]
        ring
      _ ≤ T := mul_le_mul_of_nonneg_left ((le_div_iff₀ hy).mp hbad) (Nat.cast_nonneg _)
  have ht_pos : 0 < T := by linarith only [hx_pos, ht]
  have hdiag := mul_le_mul_of_nonneg_right hx ht_pos.le
  have hmass := mul_le_mul_of_nonneg_right ht hx_pos.le
  have hsq := mul_le_mul_of_nonneg_right ht ht_pos.le
  nlinarith only [he, hf', hdiag, hmass, hsq, sq_pos_of_pos hx_pos]
