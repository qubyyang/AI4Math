import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma freiman_cs_nat {α : Type*} (S : Finset α) (f : α → ℕ) :
    (Finset.sum S f) ^ 2 ≤ S.card * Finset.sum S (fun s => f s ^ 2) := by
  suffices h : ((Finset.sum S f : ℕ) : ℤ) ^ 2 ≤
      ((S.card : ℕ) : ℤ) * ((Finset.sum S (fun s => f s ^ 2) : ℕ) : ℤ) by
    exact_mod_cast h
  have hnn : (0 : ℤ) ≤ ∑ x ∈ S, ∑ y ∈ S, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp :
      (∑ x ∈ S, ∑ y ∈ S, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
      2 * (S.card : ℤ) * (∑ x ∈ S, (f x : ℤ) ^ 2) - 2 * (∑ x ∈ S, (f x : ℤ)) ^ 2 := by
    have h1 : ∀ x ∈ S,
        (∑ y ∈ S, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
        (S.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (∑ y ∈ S, (f y : ℤ)) +
          ∑ y ∈ S, (f y : ℤ) ^ 2 := by
      intro x _
      have hsub : ∀ y ∈ S, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
          (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) + (f y : ℤ) ^ 2 := fun y _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ x ∈ S, 2 * (f x : ℤ)) = 2 * ∑ x ∈ S, (f x : ℤ) := by
      rw [← Finset.mul_sum]
    rw [h2]
    ring
  rw [hexp] at hnn
  simp only [Nat.cast_sum, Nat.cast_pow]
  linarith

private lemma freiman_dichotomy (A : Finset ℤ) (hA : 2 ≤ A.card) :
    let S : Finset ℤ := A.biUnion (fun a => A.image (fun b => a + b));
    let r : ℤ → ℕ := fun s => (A.filter (fun a => s - a ∈ A)).card;
    let E : ℕ := Finset.sum S (fun s => r s ^ 2);
    (Finset.sum S r = A.card ^ 2 ∧ A.card ^ 4 ≤ S.card * E) ∧
    (3 * A.card - 3 ≤ S.card ∨ A.card ^ 4 ≤ (3 * A.card - 4) * E) := by
  intro S r E
  have hsum_r : Finset.sum S r = A.card ^ 2 := by
    have h1 : Finset.sum S r = ∑ s ∈ S, ∑ a ∈ A, if s - a ∈ A then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [r]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [h1, Finset.sum_comm]
    have h2 : ∀ a ∈ A, (∑ s ∈ S, if s - a ∈ A then (1 : ℕ) else 0) = A.card := by
      intro a ha
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have heq : S.filter (fun s => s - a ∈ A) = A.image (fun b => a + b) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_image, S, Finset.mem_biUnion]
        constructor
        · rintro ⟨_, hs⟩
          exact ⟨s - a, hs, by omega⟩
        · rintro ⟨b, hb, rfl⟩
          exact ⟨⟨a, ha, b, hb, rfl⟩, by simpa using hb⟩
      rw [heq]
      change (A.image (fun b => a + b)).card = A.card
      refine Finset.card_image_of_injective A fun b₁ b₂ h => by omega
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, sq]
    rfl
  have hCS : A.card ^ 4 ≤ S.card * E := by
    have h1 := freiman_cs_nat S r
    rw [hsum_r] at h1
    have h4 : A.card ^ 4 = (A.card ^ 2) ^ 2 := by ring
    rw [h4]
    exact h1
  refine ⟨⟨hsum_r, hCS⟩, ?_⟩
  by_cases hbig : 3 * A.card - 3 ≤ S.card
  · exact Or.inl hbig
  · right
    have hle : S.card ≤ 3 * A.card - 4 := by omega
    exact le_trans hCS (Nat.mul_le_mul_right E hle)

theorem Conjectures.Goldbach.SynthFreiman3k4VsAdditiveEnergyDichotomy : (letI := Classical.propDecidable;
∀ (A : Finset ℤ), 2 ≤ A.card → let S : Finset ℤ := A.biUnion (fun a => A.image (fun b => a + b)); let r : ℤ → ℕ := fun s => (A.filter (fun a => s - a ∈ A)).card; let E : ℕ := Finset.sum S (fun s => r s ^ 2); (Finset.sum S r = A.card ^ 2 ∧ A.card ^ 4 ≤ S.card * E) ∧ (3 * A.card - 3 ≤ S.card ∨ A.card ^ 4 ≤ (3 * A.card - 4) * E)) := by
  intro A hA S r E
  have h := freiman_dichotomy A hA
  have hS_eq : S = A.biUnion (fun a => A.image (fun b => a + b)) := by
    ext x
    simp [S]
  have hr_eq : r = fun s => (A.filter (fun a => s - a ∈ A)).card := by
    funext s
    dsimp only [r]
    congr 1
    ext a
    simp
  have hE_eq : E = Finset.sum (A.biUnion (fun a => A.image (fun b => a + b)))
      (fun s => (A.filter (fun a => s - a ∈ A)).card ^ 2) := by
    dsimp only [E]
    rw [hS_eq, hr_eq]
  rw [hS_eq, hr_eq, hE_eq]
  exact h
