import Mathlib.Data.Nat.Prime.Defs

private lemma prime_mod_two_and_three {q : ℕ} (hq : q.Prime) (h3 : 3 < q) :
    q % 2 = 1 ∧ q % 3 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · by_contra h
    have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hq.eq_one_or_self_of_dvd 2 h2 with h1 | h2' <;> omega
  · intro h
    have h3d : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
    rcases hq.eq_one_or_self_of_dvd 3 h3d with h1 | h3' <;> omega

theorem Conjectures.Goldbach.AnfMinpGoldbachPrimeMod6GapSix : (by
  classical
  exact
    ∀ n p p' : ℕ, 4 ≤ n → (2 * n) % 3 ≠ 0 →
      p.Prime → p'.Prime → (2 * n - p).Prime → (2 * n - p').Prime →
      3 < p → p < p' → p' < 2 * n - 3 →
        6 ∣ (p' - p) ∧ 6 ≤ p' - p) := by
  intro n p p' _ hn3 hp hp' hnp hnp' hp3 hpp' hp'n
  have ⟨hp2, hp3m⟩ := prime_mod_two_and_three hp hp3
  have ⟨hp'2, hp'3m⟩ := prime_mod_two_and_three hp' (by omega)
  have ⟨_, hnp3m⟩ := prime_mod_two_and_three hnp (by omega)
  have ⟨_, hnp'3m⟩ := prime_mod_two_and_three hnp' (by omega)
  have hmod3 : p % 3 = p' % 3 := by
    have h1 : p % 3 ≠ (2 * n) % 3 := fun h => hnp3m (by omega)
    have h2 : p' % 3 ≠ (2 * n) % 3 := fun h => hnp'3m (by omega)
    have h2n : (2 * n) % 3 = 1 ∨ (2 * n) % 3 = 2 := by omega
    rcases h2n with h2n | h2n <;> omega
  exact ⟨Nat.dvd_of_mod_eq_zero (by omega), by omega⟩
