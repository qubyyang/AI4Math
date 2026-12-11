import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.GCD.Basic

private lemma coprime_sub_of_dvd {M P x : ℕ} (hx : x ≤ M) (hPM : P ∣ M) (hcop : Nat.Coprime x P) :
    Nat.Coprime (M - x) P := by
  have hdvd_sub : Nat.gcd (M - x) P ∣ M - x := Nat.gcd_dvd_left _ _
  have hdvd_P : Nat.gcd (M - x) P ∣ P := Nat.gcd_dvd_right _ _
  have hdvd_M : Nat.gcd (M - x) P ∣ M := dvd_trans hdvd_P hPM
  have hdvd_add : Nat.gcd (M - x) P ∣ M - x + x := by
    rwa [Nat.sub_add_cancel hx]
  have hdvd_x : Nat.gcd (M - x) P ∣ x := (Nat.dvd_add_right hdvd_sub).1 hdvd_add
  have hdvd_one : Nat.gcd (M - x) P ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hdvd_x hdvd_P
  exact Nat.eq_one_of_dvd_one hdvd_one

theorem Conjectures.Goldbach.ExplorePrimorialReflectionSievedGoldbachClosure : (letI := Classical.propDecidable;
∀ (N P : ℕ) (A B : Finset ℕ), 1 ≤ N → 1 ≤ P → P ∣ 2 * N → let S : Finset ℕ := (Finset.Icc 1 (2 * N - 1)).filter (fun x => Nat.Coprime x P); (∀ x ∈ S, 2 * N - x ∈ S) ∧ (A ⊆ S → B ⊆ S → S.card < A.card + B.card → ∃ a ∈ A, ∃ b ∈ B, a + b = 2 * N)) := by
  intro N P A B hN _hP hPN
  dsimp only
  set S : Finset ℕ :=
    @Finset.filter ℕ (fun x => Nat.Coprime x P)
      (fun x => Classical.propDecidable (Nat.Coprime x P)) (Finset.Icc 1 (2 * N - 1))
  have hrefl : ∀ x ∈ S, 2 * N - x ∈ S := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨⟨by omega, by omega⟩, coprime_sub_of_dvd (by omega) hPN hx.2⟩
  refine ⟨hrefl, ?_⟩
  intro hA hB hcard
  let B' : Finset ℕ := B.image (fun b => 2 * N - b)
  have hB'_sub : B' ⊆ S := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨b, hb, rfl⟩
    exact hrefl b (hB hb)
  have hB'_card : B'.card = B.card := by
    refine Finset.card_image_of_injOn ?_
    intro b₁ hb₁ b₂ hb₂ h
    have h1 := hB hb₁
    have h2 := hB hb₂
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at h1 h2
    dsimp only at h
    omega
  have hndisj : ¬ Disjoint A B' := by
    intro hdisj
    have hunion_sub : A ∪ B' ⊆ S := Finset.union_subset hA hB'_sub
    have hle : (A ∪ B').card ≤ S.card := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj, hB'_card] at hle
    omega
  rcases Finset.not_disjoint_iff.1 hndisj with ⟨a, haA, haB'⟩
  rcases Finset.mem_image.1 haB' with ⟨b, hbB, hba⟩
  have hbS := hB hbB
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hbS
  exact ⟨a, haA, b, hbB, by omega⟩
