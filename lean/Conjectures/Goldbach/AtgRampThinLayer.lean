import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Filter

namespace RampThin

private def large (n k : ℕ) := k.primesLE.filter fun a => n < a ^ 5

private theorem large_bound (n k : ℕ) (hn : 0 < n) :
    ((large n k).card : ℝ) * Real.log n ≤ 5 * Real.log 4 * k := by
  calc
    _ = ∑ _a ∈ large n k, Real.log n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ large n k, 5 * Real.log a := by
      apply sum_le_sum
      intro a ha
      have h : (n : ℝ) ≤ (a : ℝ) ^ 5 := by
        exact_mod_cast (mem_filter.mp ha).2.le
      have ht := Real.log_le_log (by positivity) h
      rw [Real.log_pow] at ht
      norm_num at ht
      exact ht
    _ ≤ 5 * Chebyshev.theta k := by
      rw [← mul_sum, Chebyshev.theta_eq_sum_primesLE_log]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun a _ _ => Real.log_natCast_nonneg a)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg k)) (by norm_num)

-- Five distinct large prime divisors would already have product greater than n.
private theorem few (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    ((large n n).filter fun b => b ∣ m).card ≤ 4 := by
  let s := (large n n).filter fun b => b ∣ m
  change s.card ≤ 4
  by_contra! h
  have hs : s.Nonempty := card_pos.mp (by omega)
  let a := s.min' hs
  have ha : a ∈ s := s.min'_mem hs
  have hlarge : n < a ^ 5 := (mem_filter.mp (mem_filter.mp ha).1).2
  have hap := (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
  have hsub : s ⊆ m.primeFactors := by
    intro b hb
    obtain ⟨hbn, hbm⟩ := mem_filter.mp hb
    exact Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primesLE.mp (mem_filter.mp hbn).1).2, hbm, hm.ne'⟩
  have hd : (∏ b ∈ s, b) ∣ m :=
    (prod_dvd_prod_of_subset s m.primeFactors (fun b => b) hsub).trans
      (Nat.prod_primeFactors_dvd m)
  apply (not_lt_of_ge hmn)
  calc
    n < a ^ 5 := hlarge
    _ ≤ a ^ s.card := pow_le_pow_right₀ hap.one_le (by omega)
    _ = ∏ _b ∈ s, a := (Finset.prod_const (s := s) a).symm
    _ ≤ ∏ b ∈ s, b := prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun b hb => s.min'_le b hb)
    _ ≤ m := Nat.le_of_dvd hm hd

private theorem total_multiples (n : ℕ) :
    (∑ b ∈ large n n, n / b) ≤ 4 * n := by
  calc
    _ = ∑ b ∈ large n n, ∑ i ∈ range n, if b ∣ i + 1 then 1 else 0 := by
      simp only [sum_boole, Nat.card_multiples, Nat.cast_id]
    _ = ∑ i ∈ range n, ∑ b ∈ large n n, if b ∣ i + 1 then 1 else 0 := sum_comm
    _ ≤ ∑ _i ∈ range n, 4 := by
      apply sum_le_sum
      intro i hi
      simp only [sum_boole, Nat.cast_id]
      exact few n (i+1) (Nat.succ_pos _) (mem_range.mp hi)
    _ = 4 * n := by simp [mul_comm]

private theorem gap {a b c q L : ℝ} (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c)
    (hq : q ≤ b ∨ q = c) (hq0 : 0 ≤ q) (hL : 2 ≤ L)
    (h : |a*b*c - a*q^2| * L^2 ≤ a*b*c) :
    (c-b) * L^2 ≤ 2*b := by
  have hdiff : a*b*(c-b) ≤ |a*b*c - a*q^2| := by
    rcases hq with hqb | hqc
    · apply le_trans _ (le_abs_self _)
      have hsq := pow_le_pow_left₀ hq0 hqb 2
      linarith only [mul_le_mul_of_nonneg_left hsq ha.le]
    · rw [hqc]
      apply le_trans _ (neg_le_abs _)
      linarith only [mul_nonneg ha.le (sq_nonneg (c-b))]
  have hsmall : (c-b) * L^2 ≤ c := by
    apply (mul_le_mul_iff_right₀ (mul_pos ha hb)).mp
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hdiff (sq_nonneg L)).trans h
  have htwo : (2 : ℝ) ≤ L^2 := by nlinarith
  linarith only [hsmall, mul_le_mul_of_nonneg_left htwo (sub_nonneg.mpr hbc)]

private noncomputable def offsets (n b : ℕ) :=
  range (⌊2 * (b : ℝ) / (Real.log n)^2⌋₊ + 1)

private noncomputable def layer (n b : ℕ) :=
  ((large n (n / b^2)) ×ˢ offsets n b).image
    (fun t => n - t.1 * b * (b + t.2))

private theorem cover {n m q : ℕ} (hm : 1 < m) (hmn : m ≤ n)
    (hr : n < m.minFac ^ 5) (hlen : m.primeFactorsList.length = 3)
    (hq : q ∈ m.primeFactors) (hL : 2 ≤ Real.log n)
    (hnear : |(m:ℝ) - (m.minFac:ℝ)*q^2| * (Real.log n)^2 ≤ m) :
    n - m ∈ (large n n).biUnion (layer n) := by
  obtain ⟨a,b,c,he⟩ := List.length_eq_three.mp hlen
  have hmin : m.minFac = a := by
    have hf : m.primeFactorsList =
        m.minFac :: (m / m.minFac).primeFactorsList := by
      simpa only [show m - 2 + 2 = m by omega] using Nat.primeFactorsList_add_two (m-2)
    rw [hf] at he
    exact (List.cons.inj he).1
  have hp := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  rw [he] at hp
  have hprod : a * b * c = m := by simpa [mul_assoc] using hp
  have habc := Nat.isChain_primeFactorsList m
  rw [he, List.isChain_cons_cons, List.isChain_cons_cons] at habc
  have hab := habc.1
  have hbc := habc.2.1
  have ha : a ∈ m.primeFactorsList := by rw [he]; simp
  have hb : b ∈ m.primeFactorsList := by rw [he]; simp
  have pa := Nat.prime_of_mem_primeFactorsList ha
  have pb := Nat.prime_of_mem_primeFactorsList hb
  have hq' : q ∈ m.primeFactorsList := Nat.mem_primeFactorsList'.mpr
    (Nat.mem_primeFactors.mp hq)
  rw [he] at hq'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  have hcases : q ≤ b ∨ q = c := by omega
  rw [hmin] at hr hnear
  have hg : ((c:ℝ) - b) * (Real.log n)^2 ≤ 2 * b := by
    apply gap (a := (a:ℝ)) (q := (q:ℝ)) (by exact_mod_cast pa.pos)
      (by exact_mod_cast pb.pos) (by exact_mod_cast hbc)
      (by exact_mod_cast hcases) (by positivity) hL
    have heq : (a:ℝ) * b * c = m := by exact_mod_cast hprod
    rw [heq]
    exact hnear
  have hd : c-b ∈ offsets n b := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    rw [Nat.cast_sub hbc]
    have hpos : 0 < Real.log n := by linarith
    exact (le_div_iff₀ (pow_pos hpos 2)).mpr hg
  have ha' : a ≤ n / b^2 := by
    apply (Nat.le_div_iff_mul_le (pow_pos pb.pos 2)).mpr
    rw [sq, ← mul_assoc]
    exact (Nat.mul_le_mul_left _ hbc).trans (hprod.le.trans hmn)
  have hb' : b ∈ large n n := mem_filter.mpr
    ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactorsList hb).trans hmn, pb⟩,
      hr.trans_le (Nat.pow_le_pow_left hab 5)⟩
  refine mem_biUnion.mpr ⟨b, hb', ?_⟩
  refine mem_image.mpr ⟨(a,c-b), mem_product.mpr
    ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨ha',pa⟩,hr⟩, hd⟩, ?_⟩
  change n - a * b * (b + (c-b)) = n - m
  rw [Nat.add_sub_of_le hbc, hprod]

private theorem layer_bound {n b : ℕ} (hn : 0 < n) (hL : 2 ≤ Real.log n)
    (hpow : (Real.log n)^10 ≤ n) (hb : b ∈ large n n) :
    ((layer n b).card : ℝ) * (Real.log n)^3 ≤
      15 * Real.log 4 * ((n / b : ℕ) : ℝ) := by
  let L := Real.log n
  have hpos : 0 < L := by unfold L; linarith
  have hbp := (Nat.mem_primesLE.mp (mem_filter.mp hb).1).2.pos
  have hsq : L^2 ≤ (b:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    rw [← pow_mul]
    exact hpow.trans (by exact_mod_cast (mem_filter.mp hb).2.le)
  have hoff : ((offsets n b).card : ℝ) * L^2 ≤ 3*b := by
    have hfloor := Nat.floor_le (show 0 ≤ 2*(b:ℝ)/L^2 by positivity)
    have hf := (le_div_iff₀ (by positivity : 0 < L^2)).mp hfloor
    unfold offsets
    rw [card_range, Nat.cast_add, Nat.cast_one]
    change ((⌊2*(b:ℝ)/L^2⌋₊:ℝ) + 1) * L^2 ≤ 3*b
    linarith only [hsq, hf]
  let k := n / b^2
  have hk : k * b ≤ n / b := by
    apply (Nat.le_div_iff_mul_le hbp).mpr
    rw [mul_assoc, ← sq]
    exact Nat.div_mul_le_self n (b^2)
  have hcard : (layer n b).card ≤ (large n k).card * (offsets n b).card := by
    rw [← card_product]
    exact card_image_le
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  calc
    _ ≤ ((large n k).card : ℝ) * (offsets n b).card * L^3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity : 0 ≤ L^3)
    _ = (((large n k).card : ℝ) * L) * ((offsets n b).card * L^2) := by ring
    _ ≤ (5 * Real.log 4 * k) * (3*b) :=
      mul_le_mul (large_bound n k hn) hoff (by positivity) (by positivity)
    _ = 15 * Real.log 4 * ((k:ℝ) * b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)

private theorem count_bound (n : ℕ) (hn : 0 < n) (hL : 2 ≤ Real.log n)
    (hpow : (Real.log n)^10 ≤ n) (s : Finset ℕ)
    (hs : s ⊆ (large n n).biUnion (layer n)) :
    (s.card : ℝ) * Real.log n ≤ 180 * Real.log 4 * ((n:ℝ) / (3 * (Real.log n)^2)) := by
  have hpos : 0 < Real.log n := by linarith
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc : s.card ≤ ∑ b ∈ large n n, (layer n b).card :=
    (card_le_card hs).trans card_biUnion_le
  have htotal : (s.card : ℝ) * (Real.log n)^3 ≤ 60 * Real.log 4 * n := by
    calc
      _ ≤ (∑ b ∈ large n n, ((layer n b).card : ℝ)) * (Real.log n)^3 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = ∑ b ∈ large n n, ((layer n b).card : ℝ) * (Real.log n)^3 := sum_mul ..
      _ ≤ ∑ b ∈ large n n, 15 * Real.log 4 * ((n / b : ℕ) : ℝ) :=
        sum_le_sum fun _ hb => layer_bound hn hL hpow hb
      _ ≤ 15 * Real.log 4 * (4 * (n:ℝ)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast total_multiples n) (by positivity)
      _ = _ := by ring
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [htotal]

private theorem eventually_large :
    ∀ᶠ n : ℕ in atTop, 40003 ≤ n ∧ 2 ≤ Real.log n ∧ (Real.log n)^10 ≤ n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ho := (isLittleO_log_rpow_rpow_atTop (↑(10:ℕ) : ℝ)
    (show (0:ℝ) < 1 by norm_num)).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop 40003,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 2, ht.eventually ho] with n hn hl hp
  refine ⟨hn,hl,?_⟩
  change ‖Real.log (n:ℝ) ^ (↑(10:ℕ) : ℝ)‖ ≤ 1 * ‖(n:ℝ) ^ (1:ℝ)‖ at hp
  rw [Real.rpow_natCast, Real.rpow_one, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hp
  exact (le_abs_self _).trans hp

end RampThin

open RampThin

theorem Conjectures.Goldbach.AtgRampThinLayer : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let P (n : ℕ) := (R n).filter Nat.Prime
  let l (n : ℕ) := Real.log n
  let U (n : ℕ) := n / (3 * l n ^ 2) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  let om (m : ℕ) := m.primeFactorsList.length
  let T (n : ℕ) := (P n).filter fun p => om (n-p) = 3
  let near (n m : ℕ) : Prop := ∃ q ∈ m.primeFactors,
    |(m:ℝ) - (m.minFac:ℝ)*q^2| * l n ^ 2 ≤ m
  let nearCount (n : ℕ) := (@Finset.filter ℕ (fun p => near n (n-p)) (fun _ => Classical.propDecidable _) (T n)).card
  exact ∃ C : ℝ, 0 < C ∧ Ev fun n => (nearCount n:ℝ)*l n ≤ C*U n) := by
  classical
  intro Ev W R P l U om T near nearCount
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventually_large
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨180 * Real.log 4, by positivity, N, (hN N le_rfl).1, ?_⟩
  intro n hn _
  obtain ⟨hn0,hL,hpow⟩ := hN n hn
  let s := @Finset.filter ℕ (fun p => near n (n-p)) (fun _ => Classical.propDecidable _) (T n)
  have hs : s ⊆ (large n n).biUnion (layer n) := by
    intro p hp
    obtain ⟨ht,q,hq,hnear⟩ := (@Finset.mem_filter ℕ (fun x => near n (n-x))
      (fun _ => Classical.propDecidable _) (T n) p).mp hp
    obtain ⟨hp',hlen⟩ := mem_filter.mp ht
    obtain ⟨hr,_⟩ := mem_filter.mp hp'
    obtain ⟨hw,hm,hrough⟩ := mem_filter.mp hr
    have hpn := mem_range.mp (mem_filter.mp hw).1
    have hc := RampThin.cover hm (Nat.sub_le n p) hrough hlen hq hL hnear
    rwa [show n - (n-p) = p by omega] at hc
  have hprod : (1:ℝ) ≤ ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ) := by
    apply one_le_prod₀
    intro p hp
    have hp2 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    rw [le_div_iff₀ (sub_pos.mpr hp2)]
    linarith
  apply (count_bound n (by omega) hL hpow s hs).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_mul_of_one_le_right (by positivity) hprod
