import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1

open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window

namespace Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

private theorem ledgerTagSum (n : ℕ) :
    (∑ j : Fin n, ((j.val : ℝ) + 1)) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

private theorem ledgerTagPos (d : Recipe) (j : Run d) : 0 < tag d j := by
  unfold tag
  positivity

private theorem ledgerRuns (d : Recipe) :
    (∑ j : Run d, load d j ^ 2 / tag d j = wind d) ∧
    (1 / 2 ≤ wind d ∧ wind d ≤ 1 ∧ (2 - 2 / (d.N : ℝ)) * wind d ≤ 1) ∧
    (∑ j : Run d, load d j / tag d j = 1) ∧
    (∑ j : Run d, peak d j ^ 2 / tag d j ≤ wind d * (1 + 30 / (d.N : ℝ))) := by
  have hn := d.casts
  have hn0 : 0 < (d.N : ℝ) := lt_of_lt_of_le zero_lt_one hn
  have hw : ∑ j : Run d, load d j ^ 2 / tag d j = wind d := by
    calc
      _ = ∑ j : Run d, tag d j * (1 / (d.N : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have ht := ledgerTagPos d j
        unfold load
        field_simp <;> ring
      _ = wind d := by
        rw [← Finset.sum_mul, show (∑ j : Run d, tag d j) =
          (d.N : ℝ) * (d.N + 1) / 2 from ledgerTagSum d.N]
        unfold wind
        field_simp <;> ring
  refine ⟨hw, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold wind
    field_simp <;> linarith only [hn]
  · unfold wind
    field_simp <;> linarith only [hn]
  · unfold wind
    field_simp <;> nlinarith only [hn]
  · calc
      _ = ∑ _j : Run d, 1 / (d.N : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have ht := ledgerTagPos d j
        unfold load
        field_simp
      _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Run, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  · calc
      _ ≤ ∑ j : Run d, (load d j ^ 2 / tag d j + 15 / (d.N : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have ht := ledgerTagPos d j
        have ht1 : 1 ≤ tag d j := le_add_of_nonneg_left (Nat.cast_nonneg _)
        unfold peak load
        field_simp <;> nlinarith only [ht1]
      _ ≤ wind d * (1 + 30 / (d.N : ℝ)) := by
        rw [Finset.sum_add_distrib, hw]
        simp only [Finset.sum_const, Finset.card_univ, Run, Fintype.card_fin, nsmul_eq_mul]
        unfold wind
        field_simp <;> nlinarith only [hn]

private theorem ledgerFee (d : Recipe) : 0 ≤ d.fee := by
  unfold Recipe.fee
  split <;> positivity

private theorem ledgerWidth (q : Strip) : invWidth q ≤ q.ℓ / q.s := by
  have he := Real.add_one_le_exp (-q.ℓ)
  rw [Real.exp_neg] at he
  unfold invWidth
  rw [Real.exp_add, mul_inv_rev, ← Strip.s, div_eq_mul_inv]
  have h : 1 - (Real.exp q.ℓ)⁻¹ ≤ q.ℓ := by linarith only [he]
  simpa only [sub_mul, one_mul] using
    mul_le_mul_of_nonneg_right h (inv_nonneg.mpr q.s_pos.le)

private theorem ledgerLoss (q : Strip) (d : Recipe) :
    buy q * loss q d = 8 * (d.N : ℝ) * q.diag d + q.lin d := by
  have hs := Real.sqrt_pos.mpr q.s_pos
  have hn := lt_of_lt_of_le zero_lt_one d.casts
  unfold buy loss store premium Strip.amp Strip.diag Strip.lin
  rw [← Real.sq_sqrt q.s_pos.le]
  simp only [Real.sqrt_sq hs.le]
  field_simp <;> ring

private theorem ledgerPrice (q : Strip) (d : Recipe) :
    blemish q ≤ 64 * q.cost d ∧
    buy q * loss q d + d.fee ≤ 8 * q.cost d ∧ d.fee ≤ q.cost d := by
  have hl := q.pos
  have hm := q.weight
  have hb := lt_of_lt_of_le zero_lt_one q.bank_one
  have hn := d.casts
  have hn0 := lt_of_lt_of_le zero_lt_one hn
  have hη := d.jitter
  have hlog : 0 ≤ Real.log (2 / q.ℓ) :=
    Real.log_nonneg ((le_div_iff₀ hl).mpr (by linarith only [q.short]))
  have htax : Real.log (2 / q.ℓ) ≤ q.taxLog d := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hl (mul_pos hη hl)]
    have hηn : d.η ≤ (d.N : ℝ) := by linarith only [d.small, hn]
    linarith only [mul_le_mul_of_nonneg_right hηn hl.le]
  have hd : 0 ≤ q.diag d :=
    mul_nonneg (mul_nonneg hl.le (sq_nonneg _)) (hlog.trans htax)
  have hlin : 0 ≤ q.lin d := by
    unfold Strip.lin Strip.tail
    positivity
  have hf := ledgerFee d
  have hdiag := le_mul_of_one_le_left hd hn
  refine ⟨?_, ?_, ?_⟩
  · have hamp : q.amp * (q.amp * (q.ℓ / q.s)) = 64 * (q.ℓ * (q.b * q.m)^2) := by
      have hs := Real.sqrt_pos.mpr q.s_pos
      unfold Strip.amp
      rw [← Real.sq_sqrt q.s_pos.le]
      simp only [Real.sqrt_sq hs.le]
      field_simp <;> ring
    calc
      blemish q ≤ q.amp * (q.amp * (q.ℓ / q.s)) * Real.log (2 / q.ℓ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (ledgerWidth q) q.amp_pos.le) q.amp_pos.le) hlog
      _ ≤ 64 * q.diag d := by
        rw [hamp, Strip.diag, mul_assoc (64 : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htax (by positivity)) (by norm_num)
      _ ≤ 64 * q.cost d := by
        unfold Strip.cost
        linarith only [hdiag, hlin, hf]
  · rw [ledgerLoss, Strip.cost]
    linarith only [hlin, hf]
  · unfold Strip.cost
    linarith only [hd, hdiag, hlin]

variable {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ)
    (scores : I × Bool → Reg L.d → ℝ)

private theorem ledgerLower (hk : 0 ≤ K) (hcharge : G.charge ≤ K)
    (cert : LedgerCert L G R χ K scores) :
    recipeEdge L.d G * L.mass - 256 * K * L.cost ≤
      ∑ j : Run L.d, ∑ i : I × Bool, buy (L.slot i) * scores i (some j) := by
  rw [Finset.sum_comm, Layout.mass, Layout.cost, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let q := L.slot i
  have hbuy : 0 ≤ buy q := (mul_pos (mul_pos q.weight q.s_pos) q.pos).le
  have net := cert.net i
  rw [Fintype.sum_option] at net
  have bank := cert.bank i
  simp only [rush] at bank
  obtain ⟨hb, hl, hf⟩ := ledgerPrice q L.d
  have hfee := ledgerFee L.d
  have hc := hfee.trans hf
  rw [← Finset.mul_sum]
  change recipeEdge L.d G * q.mass - 256 * K * q.cost L.d ≤
    buy q * ∑ j : Run L.d, scores i (some j)
  change buy q * scores i none ≤ G.charge * (16 * L.d.fee) +
    K * (blemish q + buy q * loss q L.d) - recipeEdge L.d G * q.mass at bank
  change -(scores i none + ∑ j : Run L.d, scores i (some j)) ≤ K * loss q L.d at net
  linarith only [bank, mul_le_mul_of_nonneg_left net hbuy,
    mul_le_mul_of_nonneg_right hcharge hfee, mul_le_mul_of_nonneg_left hb hk,
    mul_le_mul_of_nonneg_left hl hk, mul_le_mul_of_nonneg_left hf hk,
    mul_nonneg hk hc]

private theorem ledgerUpper (hg : 0 ≤ G.charge)
    (cert : LedgerCert L G R χ K scores) :
    (∑ j : Run L.d, ∑ i : I × Bool, buy (L.slot i) * scores i (some j)) ≤
      G.charge * (wind L.d * (1 + 30 / (L.d.N : ℝ))) + K * layoutBlemish L / 4 +
      wind L.d * (L.cover + K * layoutError L θ - L.reward R χ) := by
  obtain ⟨hw, _, hl, hp⟩ := ledgerRuns L.d
  calc
    _ ≤ ∑ j : Run L.d, (G.charge * (peak L.d j ^ 2 / tag L.d j) +
        load L.d j / tag L.d j * (K * layoutBlemish L / 4) +
        load L.d j ^ 2 / tag L.d j * (L.cover + K * layoutError L θ - L.reward R χ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      apply (mul_le_mul_iff_right₀ (ledgerTagPos L.d j)).mp
      refine (cert.pay j).trans_eq ?_
      simp only [rush, pulse]
      have ht := ledgerTagPos L.d j
      field_simp <;> ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.sum_mul, hl, hw, one_mul]
      exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hp hg) _) _

private theorem ledgerDebit (G : Gear r) :
    wind L.d * L.debit G ≤ recipeEdge L.d G * L.mass := by
  have hm : 0 ≤ L.mass := by
    unfold Layout.mass
    refine Finset.sum_nonneg fun i _ => ?_
    unfold Strip.mass
    apply MeasureTheory.integral_nonneg
    intro x
    exact mul_nonneg (L.slot i).weight.le (Real.exp_pos _).le
  unfold Layout.debit recipeEdge
  split
  · have hw := (ledgerRuns L.d).2.1.2.2
    linarith only [mul_le_mul_of_nonneg_right hw (mul_nonneg G.hg.le hm)]
  · simp

private theorem ledgerErrorNonneg (θ : Nat.Primes → ℝ) : 0 ≤ layoutError L θ := by
  have hm (a : ℝ) : 0 ≤ L.moment a := by
    unfold Layout.moment
    refine Finset.sum_nonneg fun i _ => ?_
    unfold Strip.moment
    apply MeasureTheory.integral_nonneg
    intro x
    have hb := lt_of_lt_of_le zero_lt_one (L.slot i).bank_one
    have hw := (L.slot i).weight
    change 0 ≤ (L.slot i).f x * (L.slot i).bankAt x * Real.exp (a * x)
    unfold Strip.f Strip.bankAt
    positivity
  have he : 0 ≤ L.ret.error L.d θ := by
    unfold Return.error
    have hj := L.d.jitter
    rcases L.ret.sign with h | h <;> rw [h] <;> norm_num <;> positivity
  exact mul_nonneg he (mul_nonneg (hm _) (hm _))

private theorem ledgerBound (hr : 0 < r) (hcharge : G.charge ≤ K)
    (cert : LedgerCert L G R χ K scores) : L.Bound G R χ (1024 * K) := by
  have hg := G.charge_nonneg hr
  have hk := hg.trans hcharge
  have hsum := (ledgerLower L G R χ K scores hk hcharge cert).trans
    (ledgerUpper L G R χ K scores hg cert)
  have hc : 0 ≤ L.cost := by
    unfold Layout.cost
    exact Finset.sum_nonneg fun i _ =>
      (ledgerFee L.d).trans (ledgerPrice (L.slot i) L.d).2.2
  have hb : layoutBlemish L ≤ 64 * L.cost := by
    unfold layoutBlemish Layout.cost
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (ledgerPrice (L.slot i) L.d).1
  have hw := (ledgerRuns L.d).2.1.1
  have hw0 : 0 < wind L.d := by linarith only [hw]
  have he := ledgerErrorNonneg L θ
  have hkc := mul_nonneg hk hc
  have hke := mul_nonneg hk he
  change L.reward R χ - L.cover ≤ G.charge * (1 + 30 / (L.d.N : ℝ)) - L.debit G +
    1024 * K * (L.cost + layoutError L θ)
  apply (mul_le_mul_iff_right₀ hw0).mp
  linarith only [hsum, ledgerDebit L G, mul_le_mul_of_nonneg_left hb hk,
    mul_le_mul_of_nonneg_right hw hkc, hkc, mul_nonneg hw0.le hke]

end Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.UpperAbLedgerClutchBudget : (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.AbLedgerClutchBudget) := by
  refine ⟨ledgerRuns, ?_, ?_⟩
  · intro q d
    obtain ⟨hb, hl, _⟩ := ledgerPrice q d
    exact ⟨hb, hl⟩
  · intro I E _ _ L r S θ G R χ K scores hr hcharge cert
    exact ledgerBound L G R χ K scores hr hcharge cert
