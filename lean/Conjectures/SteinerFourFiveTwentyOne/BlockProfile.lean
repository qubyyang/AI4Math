import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.BlockProfile : (by
    classical
    exact
      ∀ P : Finset (Finset (Fin 21)), P.card = 1197 →
        (∀ B ∈ P, B.card = 5) →
        (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) →
        ∀ A ∈ P,
          (∀ x ∈ A, (P.filter (fun B => x ∈ B)).card = 285) →
          (∀ e ∈ A.powersetCard 2, (P.filter (fun B => e ⊆ B)).card = 57) →
          (P.filter (fun B => (A ∩ B).card = 3)).card = 80 →
          (P.filter (fun B => (A ∩ B).card = 2)).card = 320 ∧
          (P.filter (fun B => (A ∩ B).card = 1)).card = 540 ∧
          (P.filter (fun B => (A ∩ B).card = 0)).card = 256) := by
  classical
  intro P hP size bound A hA points pairs h3
  have ha := size A hA
  let k := fun B : Finset (Fin 21) => (A ∩ B).card
  have doubleCount {α : Type} (S : Finset α) (r : α → Finset (Fin 21) → Prop)
      [∀ x B, Decidable (r x B)] (n : ℕ)
      (h : ∀ x ∈ S, (P.filter (r x)).card = n) :
      (∑ B ∈ P, (S.filter fun x => r x B).card) = S.card * n := by
    calc
      _ = ∑ B ∈ P, ∑ x ∈ S, if r x B then (1 : ℕ) else 0 := by
        simp only [Finset.sum_boole, Nat.cast_id]
      _ = ∑ x ∈ S, (P.filter (r x)).card := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_boole, Nat.cast_id]
      _ = ∑ _x ∈ S, n := Finset.sum_congr rfl h
      _ = _ := by simp
  have hp : (∑ B ∈ P, k B) = 1425 := by
    simpa [k, Finset.filter_mem_eq_inter, ha] using
      doubleCount A (fun x B => x ∈ B) 285 points
  have he : (∑ B ∈ P, (k B).choose 2) = 570 := by
    have eq (B : Finset (Fin 21)) :
        ((A.powersetCard 2).filter fun e => e ⊆ B) = (A ∩ B).powersetCard 2 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
      tauto
    have hh := doubleCount (A.powersetCard 2) (fun e B => e ⊆ B) 57 pairs
    simp only [eq, Finset.card_powersetCard, ha] at hh
    exact hh
  have self : k A = 5 := by simp [k, ha]
  have small (B) (hb : B ∈ P) (hne : B ≠ A) : k B ≤ 3 :=
    bound A hA B hb (Ne.symm hne)
  have five : (P.filter fun B => k B = 5) = {A} := by
    ext B
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hk⟩
      by_contra hne
      have := small B hb hne
      omega
    · rintro rfl
      exact ⟨hA, self⟩
  have maps : ∀ B ∈ P, k B ∈ ({0, 1, 2, 3, 5} : Finset ℕ) := by
    intro B hb
    by_cases h : B = A
    · simp [h, self]
    · have := small B hb h
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  let c := fun i : ℕ => (P.filter fun B => k B = i).card
  have profile (f : ℕ → ℕ) :
      c 0 * f 0 + (c 1 * f 1 + (c 2 * f 2 + (c 3 * f 3 + f 5))) =
        ∑ B ∈ P, f (k B) := by
    simpa [Finset.sum_insert, Finset.sum_const, smul_eq_mul, c, five] using
      Finset.sum_fiberwise_of_maps_to' maps f
  have total := profile (fun _ => 1)
  have first := profile (fun i => i)
  have second := profile (fun i => i.choose 2)
  rw [hp] at first
  rw [he] at second
  simp only [Finset.sum_const, smul_eq_mul, hP, mul_one] at total
  change c 0 * 0 + (c 1 * 0 + (c 2 * 1 + (c 3 * 3 + 10))) = 570 at second
  change c 3 = 80 at h3
  change c 2 = 320 ∧ c 1 = 540 ∧ c 0 = 256
  omega
