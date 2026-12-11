import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreSmoothRoughDickmanComplementConservation : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (y : ℕ), 2 ≤ y → (∀ n ∈ A, 2 ≤ n) → let S := A.filter (fun n => ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ y); let R := A.filter (fun n => ∀ p : ℕ, Nat.Prime p → p ∣ n → y < p); let M := A \ (S ∪ R); Disjoint S R ∧ A.card = S.card + R.card + M.card) := by
  intro A y _hy hA S R M
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro n hnS hnR
    simp only [S, Finset.mem_filter] at hnS
    simp only [R, Finset.mem_filter] at hnR
    have hn2 : 2 ≤ n := hA n hnS.1
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hle : p ≤ y := hnS.2 p hp hdvd
    have hgt : y < p := hnR.2 p hp hdvd
    omega
  refine ⟨hdisj, ?_⟩
  have hsub : S ∪ R ⊆ A := by
    intro n hn
    rcases Finset.mem_union.mp hn with hn | hn
    · simp only [S, Finset.mem_filter] at hn
      exact hn.1
    · simp only [R, Finset.mem_filter] at hn
      exact hn.1
  have hcard_union : (S ∪ R).card = S.card + R.card := Finset.card_union_of_disjoint hdisj
  have hcard_sdiff : (A \ (S ∪ R)).card + (S ∪ R).card = A.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hM : M = A \ (S ∪ R) := by
    ext n
    simp only [M, Finset.mem_sdiff, Finset.mem_union]
  rw [hM]
  omega
