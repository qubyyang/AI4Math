import Mathlib

theorem Conjectures.ArxivProblems.EvenBandGcdAssembly : (∀ (s : Finset ℕ) (f : ℕ → ℕ) (m : ℕ), 0 < m → (∀ k ∈ s, m ∣ f k) → (∀ p : ℕ, p.Prime → ∃ k ∈ s, ¬ p ^ (m.factorization p + 1) ∣ f k) → s.gcd f = m) := by
  intro s f m hm hdiv hcond
  have hmdvd : m ∣ s.gcd f := Finset.dvd_gcd (fun k hk => hdiv k hk)
  obtain ⟨r, hdr⟩ := hmdvd
  have hr : r = 1 := by
    by_contra hrne
    obtain ⟨p, hp, hpdr⟩ := Nat.exists_prime_and_dvd hrne
    obtain ⟨k, hk, hnot⟩ := hcond p hp
    obtain ⟨q, rfl⟩ := hpdr
    have hvp : p ^ m.factorization p ∣ m :=
      (hp.pow_dvd_iff_le_factorization (ne_of_gt hm)).2 le_rfl
    have hpowd : p ^ (m.factorization p + 1) ∣ s.gcd f := by
      rw [hdr, pow_succ]
      exact mul_dvd_mul hvp (dvd_mul_right p q)
    exact hnot (hpowd.trans (Finset.gcd_dvd hk))
  rw [hdr, hr, mul_one]
