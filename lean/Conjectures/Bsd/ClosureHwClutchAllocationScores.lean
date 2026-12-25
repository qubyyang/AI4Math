import Mathlib
import Conjectures.Bsd.ClosureUpperAirClutchV1.AcStadiumClutchIfaces
import Conjectures.Bsd.UpperAbLedgerClutchBudget

open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.UpperAirClutchV1.BoxTowBank
open Conjectures.Bsd.UpperAirClutchV1.TourRace

private theorem clutchBlemishNonneg (q : Strip) : 0 ≤ blemish q := by
  have hw : 0 ≤ invWidth q := by
    unfold invWidth
    apply sub_nonneg.mpr
    apply inv_anti₀ q.s_pos
    rw [Strip.s]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right q.pos.le)
  have hl : 0 ≤ Real.log (2 / q.ℓ) :=
    Real.log_nonneg ((le_div_iff₀ q.pos).mpr (by linarith only [q.short]))
  exact mul_nonneg (mul_nonneg q.amp_pos.le (mul_nonneg q.amp_pos.le hw)) hl

private theorem clutchAllocate {J : Type} [Fintype J] [Nonempty J]
    (w t : ℝ) (b : J → ℝ) (hw : 0 < w) :
    (∃ a : J → ℝ, (∑ i, a i) = t ∧ ∀ i, w * a i ≤ b i) ↔ w * t ≤ ∑ i, b i := by
  constructor
  · rintro ⟨a, ha, hb⟩
    rw [← ha, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hb i
  · intro h
    have hn : 0 < (Fintype.card J : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
    let slack := ((∑ i, b i) - w * t) / (Fintype.card J : ℝ)
    have hs : 0 ≤ slack := div_nonneg (sub_nonneg.mpr h) hn.le
    refine ⟨fun i => (b i - slack) / w, ?_, ?_⟩
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, div_eq_iff hw.ne']
      dsimp [slack]
      rw [mul_div_cancel₀ _ hn.ne']
      ring
    · intro i
      rw [mul_div_cancel₀ _ hw.ne']
      exact sub_le_self _ hs

private theorem clutchScores {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ) (A : I × Bool → ℝ)
    (hr : 0 < r) (hk : 0 ≤ K)
    (ha : ∑ i, A i = L.reward R χ - L.cover - K * layoutError L θ)
    (hb : ∀ i, wind L.d * A i ≤ G.charge * rush L.d none +
      K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass) :
    ∃ scores : I × Bool → Reg L.d → ℝ, LedgerCert L G R χ K scores ∧
      (∀ i, -(∑ j : Reg L.d, scores i j) ≤ K * loss (L.slot i) L.d) ∧
      (∀ i, BankReceipt L G K i (scores i none)) ∧
      (∀ j : Run L.d, TourReceipt L G R χ K j (fun i => scores i (some j))) := by
  have hw := (Conjectures.Bsd.UpperAbLedgerClutchBudget.1 L.d).1
  have hbuy (i : I × Bool) : 0 < buy (L.slot i) :=
    mul_pos (mul_pos (L.slot i).weight (L.slot i).s_pos) (L.slot i).pos
  let scores : I × Bool → Reg L.d → ℝ := fun i j =>
    match j with
    | none => wind L.d * (A i / buy (L.slot i)) - K * loss (L.slot i) L.d
    | some k => -(load L.d k ^ 2 / tag L.d k) * (A i / buy (L.slot i))
  have cert : LedgerCert L G R χ K scores := by
    constructor
    · intro i
      rw [Fintype.sum_option]
      change -(wind L.d * (A i / buy (L.slot i)) - K * loss (L.slot i) L.d +
        ∑ j : Run L.d, -(load L.d j ^ 2 / tag L.d j) * (A i / buy (L.slot i))) ≤
          K * loss (L.slot i) L.d
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, hw]
      exact le_of_eq (by ring)
    · intro i
      change buy (L.slot i) * (wind L.d * (A i / buy (L.slot i)) -
        K * loss (L.slot i) L.d) ≤ G.charge * rush L.d none +
          K * (blemish (L.slot i) + buy (L.slot i) * loss (L.slot i) L.d) -
            recipeEdge L.d G * (L.slot i).mass
      rw [mul_sub, mul_left_comm (buy (L.slot i)) (wind L.d),
        mul_div_cancel₀ _ (hbuy i).ne']
      linarith only [hb i]
    · intro j
      have ht : 0 < tag L.d j := by
        unfold tag
        positivity
      have hbl : 0 ≤ layoutBlemish L :=
        Finset.sum_nonneg fun i _ => clutchBlemishNonneg (L.slot i)
      have hp : 0 ≤ pulse L.d (some j) := by
        change 0 ≤ tag L.d j / (L.d.N : ℝ) / 4
        positivity
      have hg : 0 ≤ G.charge * rush L.d (some j) :=
        mul_nonneg (G.charge_nonneg hr) (sq_nonneg (peak L.d j))
      calc
        _ = ∑ i, -(load L.d j ^ 2) * A i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change tag L.d j * (buy (L.slot i) *
            (-(load L.d j ^ 2 / tag L.d j) * (A i / buy (L.slot i)))) =
              -(load L.d j ^ 2) * A i
          have hi := hbuy i
          field_simp <;> ring
        _ = load L.d j ^ 2 * (L.cover + K * layoutError L θ - L.reward R χ) := by
          rw [← Finset.mul_sum, ha]
          ring
        _ ≤ _ := le_add_of_nonneg_left (add_nonneg hg (mul_nonneg hp (mul_nonneg hk hbl)))
  exact ⟨scores, cert, cert.net, fun i => ⟨cert.bank i⟩, fun j => ⟨cert.pay j⟩⟩

theorem Conjectures.Bsd.ClosureHwClutchAllocationScores : ((∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (K : ℝ) (A : I × Bool → ℝ), 0 < r → 0 ≤ K → (∑ i, A i = L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) → (∀ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * A i ≤ G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) → ∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores ∧ (∀ i, -(∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d, scores i j) ≤ K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) ∧ (∀ i, Conjectures.Bsd.UpperAirClutchV1.BoxTowBank.BankReceipt L G K i (scores i none)) ∧ (∀ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirClutchV1.TourRace.TourReceipt L G R χ K j (fun i => scores i (some j)))) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] [Nonempty I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (K : ℝ), (∃ A : I × Bool → ℝ, (∑ i, A i = L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ∧ ∀ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * A i ≤ G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ↔ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ ∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) ∧ ((∀ (e : Conjectures.Bsd.SeedEc.Env) (G : OAI.NumberTheory.RankCircuits.Assembly.Gear (e.r : ℝ)), ∃ (R : Conjectures.Bsd.SeedTests.Window.Tracks (Conjectures.Bsd.PatchUpperBalletAirV4.Air.airspace e) e.θ) (fuel overhead K : ℝ), (∀ (p : Nat.Primes) (hp : p ∈ Conjectures.Bsd.PatchUpperBalletAirV4.Air.airspace e), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ 0 ≤ fuel ∧ 0 ≤ overhead ∧ 0 ≤ K ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal (Conjectures.Bsd.PatchUpperBalletAirV4.Air.airspace e) → (∃ A : I × Bool → ℝ, (∑ i, A i = L.reward R Conjectures.Bsd.SeedTests.Window.clear - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L e.θ) ∧ ∀ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * A i ≤ G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ∧ ((L.d.rank = true → e.flip = Conjectures.Bsd.SeedTests.Window.clear) → ∃ A : I × Bool → ℝ, (∑ i, A i = L.reward R e.flip - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L e.θ) ∧ ∀ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * A i ≤ G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) → ∀ e : Conjectures.Bsd.SeedEc.Env, Conjectures.Bsd.UpperAirClutchV1.StadiumSink.ClutchGameSupply e)) := by
  refine ⟨@clutchScores, ?_, ?_⟩
  · intro I E _ _ _ L r S θ G R χ K
    have hw := (Conjectures.Bsd.UpperAbLedgerClutchBudget.1 L.d).2.1.1
    exact clutchAllocate (wind L.d) (L.reward R χ - L.cover - K * layoutError L θ)
      (fun i : I × Bool => G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
          recipeEdge L.d G * (L.slot i).mass) (by linarith only [hw])
  · intro supply e
    refine ⟨fun G => ?_⟩
    obtain ⟨R, fuel, overhead, K, _, hf, ho, hk, alloc⟩ := supply e G
    have hr : 0 < (e.r : ℝ) := by exact_mod_cast e.r_pos
    refine ⟨R, fuel, overhead, K, hf, ho, ?_⟩
    intro I E _ _ L legal
    obtain ⟨hc, hf'⟩ := alloc L legal
    constructor
    · obtain ⟨A, ha, hb⟩ := hc
      obtain ⟨scores, _, receipts⟩ := clutchScores L G R clear K A hr hk ha hb
      exact ⟨scores, receipts⟩
    · intro hflip
      obtain ⟨A, ha, hb⟩ := hf' hflip
      obtain ⟨scores, _, receipts⟩ := clutchScores L G R e.flip K A hr hk ha hb
      exact ⟨scores, receipts⟩
