import Mathlib

theorem Conjectures.Bsd.PortBsd386MassDispersion : (by
  classical
  exact
    (let A := fun p : ℕ => ((p:ℤ) - (((Finset.range p ×ˢ Finset.range p).filter fun v =>
      (v.2^2+v.1) % p=(v.1^3+1) % p).card:ℤ))
    let t := fun p : ℕ => (A p:ℝ)/(2*Real.sqrt p)
    let z := fun p : ℕ => (t p:ℂ)+(Real.sqrt (1-(t p)^2):ℂ)*Complex.I
    let B := fun p k : ℕ => 2*((z p)^k).re
    let U := fun m : ℕ => if IsPrimePow m ∧ 23 < m.minFac then
      (B m.minFac (m.factorization m.minFac))^2*Real.log m.minFac else 0
    let R := fun n : ℕ => ∑ m ∈ Finset.Icc 1 (n-1), U m*U (n-m)
    ∃ M : ℕ, ∀ n : ℕ, M≤n → Even n → (n:ℝ)/8 ≤ R n) →
    (let A := fun p : ℕ => ((p:ℤ) - (((Finset.range p ×ˢ Finset.range p).filter fun v =>
      (v.2^2+v.1) % p=(v.1^3+1) % p).card:ℤ))
    let t := fun p : ℕ => (A p:ℝ)/(2*Real.sqrt p)
    let z := fun p : ℕ => (t p:ℂ)+(Real.sqrt (1-(t p)^2):ℂ)*Complex.I
    let B := fun p k : ℕ => 2*((z p)^k).re
    let U := fun m : ℕ => if IsPrimePow m ∧ 23 < m.minFac then
      (B m.minFac (m.factorization m.minFac))^2*Real.log m.minFac else 0
    let R := fun n : ℕ => ∑ m ∈ Finset.Icc 1 (n-1), U m*U (n-m)
    ∃ M : ℕ, ∀ X : ℕ, M≤X →
     (((Finset.Icc X (2*X)).filter fun n => Even n ∧ R n < (n:ℝ)/8).card)^2 ≤ X)) := by
  rintro ⟨M, hM⟩
  refine ⟨M, fun X hX => ?_⟩
  rw [Finset.filter_eq_empty_iff.mpr]
  · simp
  · rintro n hn ⟨heven, hlt⟩
    exact not_le_of_gt hlt (hM n (le_trans hX (Finset.mem_Icc.mp hn).1) heven)
