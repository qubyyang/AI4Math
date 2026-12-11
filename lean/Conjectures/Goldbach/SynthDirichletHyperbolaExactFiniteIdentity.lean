import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthDirichletHyperbolaExactFiniteIdentity : (letI := Classical.propDecidable;
∀ N : ℕ, 1 ≤ N → let M := Nat.sqrt N; Finset.sum (Finset.Icc 1 N) (fun n => (Nat.divisors n).card) + M ^ 2 = 2 * Finset.sum (Finset.Icc 1 M) (fun k => N / k)) := by
  intro N hN M
  let H : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)
  let A : Finset (ℕ × ℕ) := H.filter (fun p => p.1 ≤ M)
  let B : Finset (ℕ × ℕ) := H.filter (fun p => p.2 ≤ M)
  have hH_card : H.card = ∑ n ∈ Finset.Icc 1 N, (Nat.divisors n).card := by
    have hfib : ∑ n ∈ Finset.Icc 1 N, (H.filter (fun p => p.1 * p.2 = n)).card = H.card :=
      (Finset.sum_card_fiberwise_eq_card_filter H (Finset.Icc 1 N) (fun p => p.1 * p.2)).trans (by
        rw [Finset.filter_true_of_mem]
        intro p hp
        simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        rw [Finset.mem_Icc]
        exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      have hpos : 0 < p₁.1 := hp₁.1.1.1.1
      have h2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hpos (by rw [hp₁.2, ← hp₂.2, heq])
      exact Prod.ext heq h2
    · intro d hd
      rcases Nat.mem_divisors.mp hd with ⟨⟨q, hq⟩, hn0⟩
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ (by omega)
      have hqpos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        omega
      have hdle : d ≤ N := by nlinarith
      have hqle : q ≤ N := by nlinarith
      refine ⟨(d, q), ?_, rfl⟩
      simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hdpos, hdle⟩, ⟨hqpos, hqle⟩⟩, by omega⟩, hq.symm⟩
  have hAB_union : A ∪ B = H := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      by_cases h1 : p.1 ≤ M
      · exact Or.inl ⟨hp, h1⟩
      · right
        refine ⟨hp, ?_⟩
        by_contra h2
        have hp' := hp
        simp only [H, Finset.mem_filter] at hp'
        have hlt : N < (M + 1) * (M + 1) := Nat.lt_succ_sqrt N
        have hge1 : M + 1 ≤ p.1 := by omega
        have hge2 : M + 1 ≤ p.2 := by omega
        have hmul : (M + 1) * (M + 1) ≤ p.1 * p.2 := Nat.mul_le_mul hge1 hge2
        omega
  have hAB_inter : A ∩ B = (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M) := by
    ext p
    simp only [A, B, H, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, _⟩, h1M⟩, ⟨_, h2M⟩⟩
      exact ⟨⟨h1, h1M⟩, ⟨h2, h2M⟩⟩
    · rintro ⟨⟨h1, h1M⟩, ⟨h2, h2M⟩⟩
      have hMle : M ≤ N := Nat.sqrt_le_self N
      have hmul : p.1 * p.2 ≤ N := (Nat.mul_le_mul h1M h2M).trans (Nat.sqrt_le N)
      exact ⟨⟨⟨⟨⟨h1, h1M.trans hMle⟩, ⟨h2, h2M.trans hMle⟩⟩, hmul⟩, h1M⟩,
        ⟨⟨⟨⟨h1, h1M.trans hMle⟩, ⟨h2, h2M.trans hMle⟩⟩, hmul⟩, h2M⟩⟩
  have hAB_inter_card : (A ∩ B).card = M ^ 2 := by
    rw [hAB_inter, Finset.card_product, Nat.card_Icc, pow_two]
    simp
  have hA_card : A.card = ∑ k ∈ Finset.Icc 1 M, N / k := by
    have hfib : ∑ k ∈ Finset.Icc 1 M, (A.filter (fun p => p.1 = k)).card = A.card :=
      (Finset.sum_card_fiberwise_eq_card_filter A (Finset.Icc 1 M) Prod.fst).trans (by
        rw [Finset.filter_true_of_mem]
        intro p hp
        simp only [A, H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        exact Finset.mem_Icc.mpr ⟨hp.1.1.1.1, hp.2⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hkpos : 0 < k := by omega
    have hcard_eq : (A.filter (fun p => p.1 = k)).card = (Finset.Icc 1 (N / k)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [A, H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        rw [Finset.mem_Icc]
        refine ⟨hp.1.1.1.2.1, ?_⟩
        rw [Nat.le_div_iff_mul_le hkpos, mul_comm, ← hp.2]
        exact hp.1.1.2
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
      · intro b hb
        rw [Finset.mem_Icc] at hb
        have hkb : k * b ≤ N := by
          have := (Nat.le_div_iff_mul_le hkpos).mp hb.2
          linarith
        have hMle : M ≤ N := Nat.sqrt_le_self N
        have hble : b ≤ N := by nlinarith
        refine ⟨(k, b), ?_, rfl⟩
        simp only [A, H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨⟨hk.1, hk.2.trans hMle⟩, ⟨hb.1, hble⟩⟩, hkb⟩, hk.2⟩, trivial⟩
    rw [hcard_eq, Nat.card_Icc]
    simp
  have hB_card : B.card = A.card := by
    refine Finset.card_bij (fun p _ => Prod.swap p) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.swap_injective heq
    · intro p hp
      refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
      simp only [A, B, H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
  have hie := Finset.card_union_add_card_inter A B
  rw [hAB_union, hH_card, hAB_inter_card, hB_card, hA_card] at hie
  omega
