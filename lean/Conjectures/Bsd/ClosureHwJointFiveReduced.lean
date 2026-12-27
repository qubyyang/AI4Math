import Mathlib
import Conjectures.Bsd.ClosureHwSpanRecipeFactor
import Conjectures.Bsd.ClosureHwPairBoolBtSplit
import Conjectures.Bsd.ClosureHwCostUpperSource
import Conjectures.Bsd.ClosureHwJointExternals

theorem Conjectures.Bsd.ClosureHwJointFiveReduced : ((∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ k : ℕ, 5 ≤ k ∧ L.d.η = (2 * (k : ℝ))⁻¹ ∧ L.ret.p ∈ S ∧ ∀ ε K B P : ℝ, 0 < ε → 0 ≤ K → 0 ≤ B → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → (∀ j : I × Bool, ε ≤ (L.slot j).ℓ) → (∃ j : I × Bool, 0 < (L.slot j).b * (L.slot j).m) → S.Finite → (L.ret.p.val : ℝ) ≤ P → (∀ i : I, (L.slot (i, false)).b * (L.slot (i, false)).m ≤ K) → (∀ i : I, (L.slot (i, false)).b ≤ B) → L.cost / (L.d.N : ℝ) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) ∧ L.cost ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) * (L.d.N : ℝ) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * min (L.slot (L.step a).low).ℓ (L.slot (L.step a).high).ℓ * (((L.slot (L.step a).low).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).m * (L.slot (L.step a).high).b) + (2 + 2 * (L.d.η ^ 2 / 3)) * ((L.slot (L.step a).low).m * (L.slot (L.step a).high).m))) / Real.sqrt L.cover ≤ ((2 * Real.log P) / ε) ^ 2 * (S.ncard : ℝ) * (2 * Real.exp (-1)) * (451 / 150) * (Real.sqrt 2 * (Real.sqrt (((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) / (ε * Real.log 200)))) ∧ (∑ j, (L.slot j).b * (L.slot j).m) ≤ ((2 * Real.log P) / ε) * (Real.sqrt (((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) / (ε * Real.log 200))) ∧ (∑ j, ((L.slot j).b * (L.slot j).m) ^ 2) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((K ^ 2 * Real.log (4 * (k : ℝ) * (L.d.N : ℝ) / ε)) / 10 + (K * (B / (L.d.N : ℝ) + 2)) / (10 * (L.d.N : ℝ)) + 1 / (L.d.N : ℝ)) / (ε * Real.log 200) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (2 * Real.log P) / ε)) := by
  intro I E _ _ S L hL
  obtain ⟨k, hk, hη, -⟩ := ClosureHwSpanRecipeFactor.2.1 L.d
  refine ⟨k, hk, hη, hL.prime, ?_⟩
  intro ε K B P hε hK hB hfloorFalse hfloor hslot hS hP hcapFalse hbankFalse
  have hpair := ClosureHwPairBoolBtSplit L hL ε hε
  have hcap : ∀ j : I × Bool, (L.slot j).b * (L.slot j).m ≤ K := by
    rintro ⟨i, b⟩
    cases b
    · exact hcapFalse i
    · rw [(hpair.1 i).2.2.2.1, (hpair.1 i).2.2.1, ← mul_assoc]
      have hmass : 0 ≤ (L.slot (i, false)).b * (L.slot (i, false)).m :=
        mul_nonneg (zero_le_one.trans (L.slot (i, false)).bank_one)
          (L.slot (i, false)).weight.le
      have hexp : Real.exp (-L.ret.gap / 2) ≤ 1 :=
        hpair.2.2.2.2.1.trans (by norm_num)
      calc
        _ ≤ ((L.slot (i, false)).b * (L.slot (i, false)).m) * 1 :=
          mul_le_mul_of_nonneg_left hexp hmass
        _ ≤ K := by simpa only [mul_one] using hcapFalse i
  have hbank : ∀ j : I × Bool, (L.slot j).b ≤ B := by
    rintro ⟨i, b⟩
    cases b
    · exact hbankFalse i
    · rw [(hpair.1 i).2.2.2.1]
      exact hbankFalse i
  have hN : (0 : ℝ) < (L.d.N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one L.d.pos)
  have hkPos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (show 0 < k from lt_of_lt_of_le (by decide : 0 < 5) hk)
  have harg : 2 * (L.d.N : ℝ) / (L.d.η * ε) =
      4 * (k : ℝ) * (L.d.N : ℝ) / ε := by
    rw [hη]
    have htwoK : (2 : ℝ) * (k : ℝ) ≠ 0 := (mul_pos (by norm_num) hkPos).ne'
    field_simp [htwoK, hkPos.ne', hε.ne'] <;> ring
  have hratio :=
    ((ClosureHwCostUpperSource L hL).2.2.2.2 ε K B hε hK hB hfloor hcap hbank).1
  rw [harg] at hratio
  have hcost := (div_le_iff₀ hN).mp hratio
  obtain ⟨hreward, hmass, hsquares, hcard, -⟩ :=
    ClosureHwJointExternals L hL ε _ P hε hfloorFalse hslot hS hcost hP
  exact ⟨hratio, hcost, hreward, hmass, hsquares, hcard⟩
