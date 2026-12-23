import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace TmDescClock

def α (d t : ℕ) : ℕ := (d - t % d) % d

def g (d t : ℕ) : ℕ := 2 * α d t + (if α d t = 0 then d + 2 else 0)

def fee (m d z : ℕ) : ℕ :=
  let y := α d (z + m - 1)
  (∑ i ∈ Finset.range m, (2 * i + 2 * α d (z + i) + 7 +
    (if α d (z + i) = 0 then d + 2 else 0))) -
  (if y = 0 then d + 3 else if y = 1 then 2 else 0)

lemma mul_sum_nat (s : Finset ℕ) (c : ℕ) (f : ℕ → ℕ) :
    c * ∑ i ∈ s, f i = ∑ i ∈ s, c * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.mul_add, ih]

lemma single_le_sum_nat {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) (f : ℕ → ℕ) :
    f a ≤ ∑ i ∈ s, f i := by
  classical
  rw [← Finset.add_sum_erase s f ha]
  omega

lemma sum_tsub_nat (s : Finset ℕ) (a b : ℕ → ℕ) (h : ∀ i ∈ s, b i ≤ a i) :
    ∑ i ∈ s, (a i - b i) = (∑ i ∈ s, a i) - ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hxs : b x ≤ a x := h x (Finset.mem_insert_self x s)
    have hrest : ∀ i ∈ s, b i ≤ a i := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hsum_le : ∑ i ∈ s, b i ≤ ∑ i ∈ s, a i := by
      clear hx hxs ih h
      induction s using Finset.induction_on with
      | empty => simp
      | insert y t hy iht =>
        rw [Finset.sum_insert hy, Finset.sum_insert hy]
        have hy_le := hrest y (Finset.mem_insert_self y t)
        have ht_le := iht (fun i hi => hrest i (Finset.mem_insert_of_mem hi))
        omega
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ih hrest]
    omega

lemma α_zero_iff {d : ℕ} (hd : 0 < d) (t : ℕ) : α d t = 0 ↔ t % d = 0 := by
  have hlt := Nat.mod_lt t hd
  unfold α
  by_cases h : t % d = 0
  · simp [h]
  · have hlt2 : d - t % d < d := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    omega

lemma α_one_iff {d : ℕ} (hd : 2 ≤ d) (t : ℕ) : α d t = 1 ↔ (t + 1) % d = 0 := by
  have hlt := Nat.mod_lt t (by omega : 0 < d)
  unfold α
  by_cases h : t % d = 0
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.add_mod, h, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : 1 < d), Nat.mod_eq_of_lt (by omega : 1 < d)]
    omega
  · have hlt2 : d - t % d < d := by omega
    rw [Nat.mod_eq_of_lt hlt2, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)]
    constructor
    · intro h1
      have htd : t % d = d - 1 := by omega
      rw [htd]
      have : d - 1 + 1 = d := by omega
      rw [this, Nat.mod_self]
    · intro h1
      by_contra hne
      have hsmall : t % d + 1 < d := by omega
      rw [Nat.mod_eq_of_lt hsmall] at h1
      omega

lemma α_add_period (d t : ℕ) : α d (t + d) = α d t := by
  unfold α
  rw [Nat.add_mod_right]

lemma g_add_period (d t : ℕ) : g d (t + d) = g d t := by
  unfold g
  rw [α_add_period]

lemma sum_two_mul_range (m : ℕ) : ∑ i ∈ Finset.range m, (2 * i) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    cases k with
    | zero => simp
    | succ r => simp only [Nat.add_sub_cancel]; ring

lemma sum_range_id_two (m : ℕ) : 2 * ∑ i ∈ Finset.range m, i = m * (m - 1) := by
  rw [mul_sum_nat]
  exact sum_two_mul_range m

lemma sum_g_period {d : ℕ} (hd : 0 < d) :
    ∑ t ∈ Finset.range d, g d t = d * d + 2 := by
  cases d with
  | zero => omega
  | succ r =>
    rw [Finset.sum_range_succ']
    have h0 : g (r + 1) 0 = r + 3 := by
      unfold g α
      simp
    have hrest : ∀ t ∈ Finset.range r, g (r + 1) (t + 1) = 2 * (r - t) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hα : α (r + 1) (t + 1) = r - t := by
        unfold α
        rw [Nat.mod_eq_of_lt (by omega : t + 1 < r + 1)]
        have : r + 1 - (t + 1) = r - t := by omega
        rw [this, Nat.mod_eq_of_lt (by omega : r - t < r + 1)]
      unfold g
      rw [hα]
      have hne : r - t ≠ 0 := by omega
      simp [hne]
    rw [h0, Finset.sum_congr rfl hrest, ← mul_sum_nat]
    have href : ∑ t ∈ Finset.range r, (r - t) = ∑ t ∈ Finset.range r, (t + 1) := by
      have h1 := Finset.sum_range_reflect (fun i => i + 1) r
      have h2 : ∀ i ∈ Finset.range r, (r - 1 - i) + 1 = r - i := by
        intro i hi
        rw [Finset.mem_range] at hi
        omega
      rw [Finset.sum_congr rfl h2] at h1
      exact h1
    rw [href]
    have hsum : ∑ t ∈ Finset.range r, (t + 1) = ∑ t ∈ Finset.range (r + 1), t := by
      rw [Finset.sum_range_succ']
      simp
    rw [hsum, sum_range_id_two]
    simp only [Nat.add_sub_cancel]
    ring

lemma sum_g_mul_period {d : ℕ} (hd : 0 < d) (q : ℕ) :
    ∑ t ∈ Finset.range (q * d), g d t = q * (d * d + 2) := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hshift : ∑ t ∈ Finset.range d, g d (k * d + t) = ∑ t ∈ Finset.range d, g d t := by
      apply Finset.sum_congr rfl
      intro t _
      clear ih
      induction k with
      | zero => simp
      | succ s ihs =>
        rw [Nat.succ_mul]
        have heq : s * d + d + t = (s * d + t) + d := by ring
        rw [heq, g_add_period, ihs]
    rw [hshift, sum_g_period hd]
    ring

lemma sum_g_concat (d m k : ℕ) :
    ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range m, g d (i * m + j) =
      ∑ t ∈ Finset.range (k * m), g d t := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

lemma g_mul_period_zero {d : ℕ} (hd : 0 < d) (q : ℕ) : g d (q * d) = d + 2 := by
  unfold g
  have hα : α d (q * d) = 0 := (α_zero_iff hd (q * d)).mpr (Nat.mul_mod_left q d)
  simp [hα]

lemma exists_coprime_inv {m d : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime m d) :
    ∃ j : ℕ, 1 ≤ j ∧ (j * m) % d = 1 % d := by
  by_cases hd1 : d = 1
  · subst hd1
    exact ⟨1, le_rfl, by simp [Nat.mod_one]⟩
  · have hd2 : 2 ≤ d := by omega
    have hbez : (1 : ℤ) = (m : ℤ) * m.gcdA d + (d : ℤ) * m.gcdB d := by
      have h := Nat.gcd_eq_gcd_ab m d
      rw [hcop.gcd_eq_one] at h
      exact_mod_cast h
    have hdpos : (0 : ℤ) < (d : ℤ) := by omega
    let r : ℤ := m.gcdA d % (d : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos _ hdpos
    have hmod_int : ((r * (m : ℤ)) % (d : ℤ)) = 1 := by
      have h1 : (r * (m : ℤ)) % (d : ℤ) = (m.gcdA d * (m : ℤ)) % (d : ℤ) := by
        dsimp [r]
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      rw [h1]
      have h2 : m.gcdA d * (m : ℤ) = 1 - (d : ℤ) * m.gcdB d := by linarith
      rw [h2]
      have h3 : (1 - (d : ℤ) * m.gcdB d) % (d : ℤ) = 1 % (d : ℤ) := by
        have heq : 1 - (d : ℤ) * m.gcdB d = 1 + (d : ℤ) * (-m.gcdB d) := by ring
        rw [heq, Int.add_mul_emod_self_left]
      rw [h3, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < d)]
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hrz : r = 0 := by omega
      rw [hrz, zero_mul, Int.zero_emod] at hmod_int
      omega
    refine ⟨r.toNat, by omega, ?_⟩
    have hcast : ((r.toNat * m) % d : ℕ) = (1 % d : ℕ) := by
      rw [Nat.mod_eq_of_lt (by omega : 1 < d)]
      zify
      rw [Int.ofNat_toNat, max_eq_left hr_nonneg, hmod_int]
    exact hcast

lemma coprime_of_lt_u {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m)
    (hmu : m < if n.Prime then n - 1 else n.minFac) :
    Nat.Coprime m (n - m) := by
  by_contra hnc
  have hgt : 1 < Nat.gcd m (n - m) := by
    have hpos : 0 < Nat.gcd m (n - m) := Nat.gcd_pos_of_pos_left _ (by omega)
    have hne : Nat.gcd m (n - m) ≠ 1 := hnc
    omega
  set c := Nat.gcd m (n - m)
  have hcm : c ∣ m := Nat.gcd_dvd_left m (n - m)
  have hcd : c ∣ n - m := Nat.gcd_dvd_right m (n - m)
  have hmn : m ≤ n := by
    split_ifs at hmu with hp
    · omega
    · have hle := Nat.minFac_le (by omega : 0 < n)
      omega
  have hcn : c ∣ n := by
    have := Nat.dvd_add hcm hcd
    rwa [Nat.add_sub_of_le hmn] at this
  split_ifs at hmu with hp
  · rcases hp.eq_one_or_self_of_dvd c hcn with h1 | hself
    · omega
    · have : n ≤ m := Nat.le_of_dvd (by omega) (hself ▸ hcm)
      omega
  · have hp_c : c.minFac.Prime := Nat.minFac_prime (by omega)
    have hpc : c.minFac ∣ c := Nat.minFac_dvd c
    have hpn : c.minFac ∣ n := dvd_trans hpc hcn
    have hmin_le : n.minFac ≤ c.minFac := Nat.minFac_le_of_dvd hp_c.two_le hpn
    have hc_le_m : c ≤ m := Nat.le_of_dvd (by omega) hcm
    have hcm_le : c.minFac ≤ c := Nat.minFac_le (by omega)
    omega

lemma not_coprime_minFac {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nat.Coprime n.minFac (n - n.minFac) := by
  set u := n.minFac
  have hup : u.Prime := Nat.minFac_prime (by omega)
  have hun : u ∣ n := Nat.minFac_dvd n
  have hud : u ∣ n - u := Nat.dvd_sub hun (dvd_refl u)
  have hug : u ∣ Nat.gcd u (n - u) := Nat.dvd_gcd (dvd_refl u) hud
  intro hcop
  rw [Nat.Coprime] at hcop
  rw [hcop] at hug
  have := Nat.le_of_dvd (by omega) hug
  linarith [hup.two_le]

lemma fee_rewrite (m d z : ℕ) :
    fee m d z =
      (m * (m - 1) + 7 * m + ∑ i ∈ Finset.range m, g d (z + i)) -
      (if α d (z + m - 1) = 0 then d + 3 else if α d (z + m - 1) = 1 then 2 else 0) := by
  unfold fee g
  have h1 : ∀ i, 2 * i + 2 * α d (z + i) + 7 + (if α d (z + i) = 0 then d + 2 else 0) =
      (2 * i + 7) + (2 * α d (z + i) + (if α d (z + i) = 0 then d + 2 else 0)) := by
    intro i; ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_two_mul_range]
  simp [Finset.sum_const, mul_comm]

lemma penalty_le_body {m d z : ℕ} (hm : 1 ≤ m) :
    (if α d (z + m - 1) = 0 then d + 3 else if α d (z + m - 1) = 1 then 2 else 0) ≤
      m * (m - 1) + 7 * m + ∑ i ∈ Finset.range m, g d (z + i) := by
  split_ifs with h0 h1
  · have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hterm : g d (z + (m - 1)) = d + 2 := by
      unfold g
      have heq : z + (m - 1) = z + m - 1 := by omega
      rw [heq, h0]
      simp
    have hle : g d (z + (m - 1)) ≤ ∑ i ∈ Finset.range m, g d (z + i) :=
      single_le_sum_nat hmem (fun i => g d (z + i))
    omega
  · omega
  · omega

end TmDescClock

theorem Conjectures.Goldbach.TmDescendingCoprimeClock : (by
  classical
  exact
    let α := fun d t : ℕ => (d-t % d) % d
    let fee := fun m d z : ℕ =>
      let y := α d (z+m-1)
      (∑ i ∈ Finset.range m, (2*i+2*α d (z+i)+7+
        (if α d (z+i)=0 then d+2 else 0))) -
      (if y=0 then d+3 else if y=1 then 2 else 0)
    ∀ n : ℕ, 2 ≤ n →
    let u := if n.Prime then n-1 else n.minFac
    let δ := fun m : ℕ => if Nat.Coprime m (n-m) then (1 : ℕ) else 0
    ∃ k : ℕ → ℕ,
      (∀ m : ℕ, 1 ≤ m → m ≤ u →
        let d := n-m
        1 ≤ k m ∧ k m ≤ d ∧
        (∀ j : ℕ, 0 < j → j < k m → 1 < α d (j*m-1)) ∧
        (if Nat.Coprime m d then α d (k m*m-1)=0 ∧ k m*m % d=1 % d
          else α d (k m*m-1)=1 ∧ k m=d/Nat.gcd m d)) ∧
      let price := fun m : ℕ =>
        let d := n-m
        let L := k m*m
        L*(m+6)+((L-δ m)/d)*(d*d+2)+δ m-1
      (∀ m : ℕ, 1 ≤ m → m ≤ u →
        1 + (∑ i ∈ Finset.range (k m), fee m (n-m) (i*m)) = price m) ∧
      ∀ (A : Type) (R : A → A → ℕ → Prop)
        (D X : ℕ → A) (G : ℕ → ℕ → A),
      (∀ a, R a a 0) →
      (∀ a b c i j, R a b i → R b c j → R a c (i+j)) →
      (∀ m, 1 ≤ m → m < n → R (D m) (G m 0) 1) →
      (∀ m z, 1 ≤ m → m < n →
        let d := n-m
        let y := α d (z+m-1)
        R (G m z) (if y=0 then D (m+1) else if y=1 then X m else G m (z+m))
          (fee m d z)) →
      R (D 1) (if n.Prime then D n else X n.minFac)
        (∑ m ∈ Finset.Icc 1 u, price m)) := by
  classical
  dsimp only
  intro n hn
  set u := if n.Prime then n - 1 else n.minFac
  have hu_lt_n : u < n := by
    dsimp [u]
    split_ifs with hp
    · omega
    · exact lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hp (h ▸ Nat.minFac_prime (by omega)))
  let k : ℕ → ℕ := fun m =>
    if h : 1 ≤ n - m ∧ Nat.Coprime m (n - m) then
      Nat.find (TmDescClock.exists_coprime_inv h.1 h.2)
    else
      (n - m) / Nat.gcd m (n - m)
  have hk_spec : ∀ m : ℕ, 1 ≤ m → m ≤ u →
      let d := n - m
      1 ≤ k m ∧ k m ≤ d ∧
      (∀ j : ℕ, 0 < j → j < k m → 1 < TmDescClock.α d (j * m - 1)) ∧
      (if Nat.Coprime m d then TmDescClock.α d (k m * m - 1) = 0 ∧ k m * m % d = 1 % d
        else TmDescClock.α d (k m * m - 1) = 1 ∧ k m = d / Nat.gcd m d) := by
    intro m hm1 hmu d
    have hd_pos : 1 ≤ d := by omega
    by_cases hcop : Nat.Coprime m d
    · have hcond : 1 ≤ n - m ∧ Nat.Coprime m (n - m) := ⟨hd_pos, hcop⟩
      have hkm : k m = Nat.find (TmDescClock.exists_coprime_inv hd_pos hcop) := by
        simp only [k, dite_eq_left hcond]
      rw [hkm]
      set j₀ := Nat.find (TmDescClock.exists_coprime_inv hd_pos hcop)
      have hj₀_spec := Nat.find_spec (TmDescClock.exists_coprime_inv hd_pos hcop)
      have hj₀_le : j₀ ≤ d := by
        by_contra hgt
        push Not at hgt
        have hsub_pos : 1 ≤ j₀ - d := by omega
        have hsub_mod : ((j₀ - d) * m) % d = 1 % d := by
          have heq : j₀ * m = (j₀ - d) * m + d * m := by
            have : j₀ = (j₀ - d) + d := by omega
            calc j₀ * m = ((j₀ - d) + d) * m := by rw [← this]
              _ = (j₀ - d) * m + d * m := by ring
          rw [← hj₀_spec.2, heq, Nat.add_mul_mod_self_left]
        exact Nat.find_min (TmDescClock.exists_coprime_inv hd_pos hcop) (by omega : j₀ - d < j₀)
          ⟨hsub_pos, hsub_mod⟩
      have hmid : ∀ j : ℕ, 0 < j → j < j₀ → 1 < TmDescClock.α d (j * m - 1) := by
        intro j hjpos hjlt
        have hd2 : 2 ≤ d := by omega
        have hne0 : TmDescClock.α d (j * m - 1) ≠ 0 := by
          intro h0
          have hmod0 : (j * m - 1) % d = 0 := (TmDescClock.α_zero_iff (by omega) _).mp h0
          have hjm_pos : 1 ≤ j * m := Nat.mul_pos hjpos (by omega)
          have hjm_mod : (j * m) % d = 1 % d := by
            have heq : j * m = (j * m - 1) + 1 := by omega
            rw [heq, Nat.add_mod, hmod0, Nat.zero_add, Nat.mod_mod]
          exact Nat.find_min (TmDescClock.exists_coprime_inv hd_pos hcop) hjlt ⟨hjpos, hjm_mod⟩
        have hne1 : TmDescClock.α d (j * m - 1) ≠ 1 := by
          intro h1
          have hmod1 : (j * m - 1 + 1) % d = 0 := (TmDescClock.α_one_iff hd2 _).mp h1
          have hjm_pos : 1 ≤ j * m := Nat.mul_pos hjpos (by omega)
          have hjm_eq : j * m - 1 + 1 = j * m := by omega
          rw [hjm_eq] at hmod1
          have hdvd_jm : d ∣ j * m := Nat.dvd_of_mod_eq_zero hmod1
          have hdvd_j : d ∣ j := hcop.symm.dvd_of_dvd_mul_right hdvd_jm
          have : d ≤ j := Nat.le_of_dvd hjpos hdvd_j
          omega
        omega
      refine ⟨hj₀_spec.1, hj₀_le, hmid, ?_⟩
      rw [ite_eq_left hcop]
      refine ⟨?_, hj₀_spec.2⟩
      have hjm_pos : 1 ≤ j₀ * m := Nat.mul_pos hj₀_spec.1 (by omega)
      rw [TmDescClock.α_zero_iff (by omega)]
      by_cases hd1 : d = 1
      · simp [hd1, Nat.mod_one]
      · have hd2 : 2 ≤ d := by omega
        have hmod : (j₀ * m) % d = 1 := by
          rw [hj₀_spec.2, Nat.mod_eq_of_lt (by omega : 1 < d)]
        have heq : j₀ * m = (j₀ * m - 1) + 1 := by omega
        rw [heq, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)] at hmod
        have hlt := Nat.mod_lt (j₀ * m - 1) (by omega : 0 < d)
        by_contra hnz
        by_cases hlast : (j₀ * m - 1) % d = d - 1
        · rw [hlast] at hmod
          have : d - 1 + 1 = d := by omega
          rw [this, Nat.mod_self] at hmod
          omega
        · have hsmall : (j₀ * m - 1) % d + 1 < d := by omega
          rw [Nat.mod_eq_of_lt hsmall] at hmod
          omega
    · have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        exact hcop (hd1 ▸ Nat.coprime_one_right m)
      have hncond : ¬ (1 ≤ n - m ∧ Nat.Coprime m (n - m)) := fun h => hcop h.2
      have hkm : k m = d / Nat.gcd m d := by
        simp only [k, dite_eq_right hncond]
        rfl
      rw [hkm]
      set g := Nat.gcd m d
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m (by omega)
      have hg_gt1 : 1 < g := by
        have hne : g ≠ 1 := hcop
        omega
      have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m d
      have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right m d
      have hg_le_d : g ≤ d := Nat.le_of_dvd (by omega) hg_dvd_d
      set q := d / g
      have hq_pos : 1 ≤ q := Nat.div_pos hg_le_d hg_pos
      have hq_le : q ≤ d := Nat.div_le_self d g
      have hq_mul : q * g = d := Nat.div_mul_cancel hg_dvd_d
      have hmid : ∀ j : ℕ, 0 < j → j < q → 1 < TmDescClock.α d (j * m - 1) := by
        intro j hjpos hjlt
        have hjm_pos : 1 ≤ j * m := Nat.mul_pos hjpos (by omega)
        have hne0 : TmDescClock.α d (j * m - 1) ≠ 0 := by
          intro h0
          have hmod0 : (j * m - 1) % d = 0 := (TmDescClock.α_zero_iff (by omega) _).mp h0
          have hdvd_sub : d ∣ j * m - 1 := Nat.dvd_of_mod_eq_zero hmod0
          have hgd_sub : g ∣ j * m - 1 := dvd_trans hg_dvd_d hdvd_sub
          have hgd_jm : g ∣ j * m := dvd_trans hg_dvd_m (dvd_mul_left m j)
          have hgd_1 : g ∣ 1 := by
            have := Nat.dvd_sub hgd_jm hgd_sub
            have heq : j * m - (j * m - 1) = 1 := by omega
            rwa [heq] at this
          have := Nat.le_of_dvd (by omega) hgd_1
          omega
        have hne1 : TmDescClock.α d (j * m - 1) ≠ 1 := by
          intro h1
          have hmod1 : (j * m - 1 + 1) % d = 0 := (TmDescClock.α_one_iff hd2 _).mp h1
          have hjm_eq : j * m - 1 + 1 = j * m := by omega
          rw [hjm_eq] at hmod1
          have hdvd_jm : d ∣ j * m := Nat.dvd_of_mod_eq_zero hmod1
          have hcop_div : Nat.Coprime (m / g) q := Nat.coprime_div_gcd_div_gcd hg_pos
          have hd_eq : d = g * q := by rw [← hq_mul]; ring
          have hdvd_g : g * q ∣ g * (j * (m / g)) := by
            have : j * m = g * (j * (m / g)) := by
              calc j * m = j * (g * (m / g)) := by rw [Nat.mul_div_cancel' hg_dvd_m]
                _ = g * (j * (m / g)) := by ring
            rwa [← hd_eq, ← this]
          have hq_dvd_jm : q ∣ j * (m / g) := (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd_g
          have hq_dvd_j : q ∣ j := hcop_div.symm.dvd_of_dvd_mul_right hq_dvd_jm
          have : q ≤ j := Nat.le_of_dvd hjpos hq_dvd_j
          omega
        omega
      refine ⟨hq_pos, hq_le, hmid, ?_⟩
      rw [ite_eq_right hcop]
      refine ⟨?_, rfl⟩
      rw [TmDescClock.α_one_iff hd2]
      have hqm_pos : 1 ≤ q * m := Nat.mul_pos hq_pos (by omega)
      have heq : q * m - 1 + 1 = q * m := by omega
      rw [heq]
      have hdvd : d ∣ q * m := by
        refine ⟨m / g, ?_⟩
        calc q * m = q * (g * (m / g)) := by rw [Nat.mul_div_cancel' hg_dvd_m]
          _ = (q * g) * (m / g) := by ring
          _ = d * (m / g) := by rw [hq_mul]
      exact Nat.mod_eq_zero_of_dvd hdvd
  let δ : ℕ → ℕ := fun m => if Nat.Coprime m (n - m) then 1 else 0
  let price : ℕ → ℕ := fun m =>
    let d := n - m
    let L := k m * m
    L * (m + 6) + ((L - δ m) / d) * (d * d + 2) + δ m - 1
  have hprice : ∀ m : ℕ, 1 ≤ m → m ≤ u →
      1 + (∑ i ∈ Finset.range (k m), TmDescClock.fee m (n - m) (i * m)) = price m := by
    intro m hm1 hmu
    set d := n - m
    have hd_pos : 0 < d := by omega
    obtain ⟨hk_pos, _, hk_mid, hk_end⟩ := hk_spec m hm1 hmu
    have hsum_eq : ∑ i ∈ Finset.range (k m), TmDescClock.fee m d (i * m) =
        (∑ i ∈ Finset.range (k m),
          (m * (m - 1) + 7 * m + ∑ j ∈ Finset.range m, TmDescClock.g d (i * m + j))) -
        (∑ i ∈ Finset.range (k m),
          (if TmDescClock.α d (i * m + m - 1) = 0 then d + 3
            else if TmDescClock.α d (i * m + m - 1) = 1 then 2 else 0)) := by
      have hrew : ∀ i ∈ Finset.range (k m),
          TmDescClock.fee m d (i * m) =
            (m * (m - 1) + 7 * m + ∑ j ∈ Finset.range m, TmDescClock.g d (i * m + j)) -
            (if TmDescClock.α d (i * m + m - 1) = 0 then d + 3
              else if TmDescClock.α d (i * m + m - 1) = 1 then 2 else 0) :=
        fun i _ => TmDescClock.fee_rewrite m d (i * m)
      rw [Finset.sum_congr rfl hrew]
      rw [TmDescClock.sum_tsub_nat _ _ _ (fun i _ => TmDescClock.penalty_le_body hm1)]
    rw [hsum_eq]
    have hbody : ∑ i ∈ Finset.range (k m),
        (m * (m - 1) + 7 * m + ∑ j ∈ Finset.range m, TmDescClock.g d (i * m + j)) =
        (k m * m) * (m + 6) + ∑ t ∈ Finset.range (k m * m), TmDescClock.g d t := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        TmDescClock.sum_g_concat]
      change k m * (m * (m - 1) + 7 * m) + _ = _
      congr 1
      have hm_eq : m * (m - 1) + 7 * m = m * (m + 6) := by
        cases m with
        | zero => omega
        | succ r => simp only [Nat.add_sub_cancel]; ring
      rw [hm_eq]
      ring
    have hpen : ∑ i ∈ Finset.range (k m),
        (if TmDescClock.α d (i * m + m - 1) = 0 then d + 3
          else if TmDescClock.α d (i * m + m - 1) = 1 then 2 else 0) =
        (if TmDescClock.α d (k m * m - 1) = 0 then d + 3
          else if TmDescClock.α d (k m * m - 1) = 1 then 2 else 0) := by
      have hk_split : k m = (k m - 1) + 1 := by omega
      rw [hk_split, Finset.sum_range_succ]
      have hzeros : ∑ i ∈ Finset.range (k m - 1),
          (if TmDescClock.α d (i * m + m - 1) = 0 then d + 3
            else if TmDescClock.α d (i * m + m - 1) = 1 then 2 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        have hgt := hk_mid (i + 1) (by omega) (by omega)
        have heq : (i + 1) * m - 1 = i * m + m - 1 := by
          have : (i + 1) * m = i * m + m := by ring
          rw [this]
        rw [heq] at hgt
        have hne0 : TmDescClock.α d (i * m + m - 1) ≠ 0 := by dsimp [d] at *; omega
        have hne1 : TmDescClock.α d (i * m + m - 1) ≠ 1 := by dsimp [d] at *; omega
        simp [hne0, hne1]
      rw [hzeros, zero_add]
      have heq_last : (k m - 1) * m + m - 1 = (k m - 1 + 1) * m - 1 := by
        have : (k m - 1) * m + m = ((k m - 1) + 1) * m := by ring
        rw [this]
      rw [heq_last]
    rw [hbody, hpen]
    set L := k m * m
    have hL_pos : 1 ≤ L := Nat.mul_pos hk_pos hm1
    dsimp [price, δ]
    by_cases hcop : Nat.Coprime m d
    · rw [ite_eq_left hcop] at hk_end ⊢
      rw [hk_end.1]
      set q := (L - 1) / d
      have hL_eq : L = q * d + 1 := by
        by_cases hd1 : d = 1
        · dsimp only [q]
          rw [hd1, Nat.div_one, mul_one]
          omega
        · have hmod : L % d = 1 := by
            rw [hk_end.2, Nat.mod_eq_of_lt (by omega : 1 < d)]
          have hdvd : d ∣ L - 1 := by
            apply Nat.dvd_of_mod_eq_zero
            have heq : L = (L - 1) + 1 := by omega
            rw [heq, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)] at hmod
            have hlt := Nat.mod_lt (L - 1) hd_pos
            by_cases hlast : (L - 1) % d = d - 1
            · rw [hlast] at hmod
              have : d - 1 + 1 = d := by omega
              rw [this, Nat.mod_self] at hmod
              omega
            · have hsmall : (L - 1) % d + 1 < d := by omega
              rw [Nat.mod_eq_of_lt hsmall] at hmod
              omega
          have hmul : q * d = L - 1 := Nat.div_mul_cancel hdvd
          omega
      have hsum_g : ∑ t ∈ Finset.range L, TmDescClock.g d t = q * (d * d + 2) + (d + 2) := by
        rw [hL_eq, Finset.sum_range_add, TmDescClock.sum_g_mul_period hd_pos q,
          Finset.sum_range_one, add_zero, TmDescClock.g_mul_period_zero hd_pos q]
      rw [hsum_g]
      have hsum_eq' : q * ((n - m) * (n - m) + 2) = q * (d * d + 2) := rfl
      have hL_eq' : k m * m * (m + 6) = L * (m + 6) := rfl
      have hL_big : 1 ≤ L * (m + 6) := by nlinarith
      simp only [ite_true]
      rw [hL_eq', hsum_eq']
      omega
    · rw [ite_eq_right hcop] at hk_end ⊢
      rw [hk_end.1]
      have h10 : (1 : ℕ) ≠ 0 := by omega
      simp only [h10, ite_false, ite_true, Nat.sub_zero, Nat.add_zero]
      set q := L / d
      have hdvd : d ∣ L := by
        have hmod1 : (L - 1 + 1) % d = 0 := by
          have hd2 : 2 ≤ d := by
            by_contra hlt
            exact hcop ((by omega : d = 1) ▸ Nat.coprime_one_right m)
          exact (TmDescClock.α_one_iff hd2 _).mp hk_end.1
        have heq : L - 1 + 1 = L := by omega
        rw [heq] at hmod1
        exact Nat.dvd_of_mod_eq_zero hmod1
      have hL_eq : L = q * d := (Nat.div_mul_cancel hdvd).symm
      have hsum_g : ∑ t ∈ Finset.range L, TmDescClock.g d t = q * (d * d + 2) := by
        rw [hL_eq, TmDescClock.sum_g_mul_period hd_pos q]
      rw [hsum_g]
      have hL_big : 2 ≤ L * (m + 6) := by nlinarith
      have hsum_eq' : q * ((n - m) * (n - m) + 2) = q * (d * d + 2) := rfl
      have hL_eq' : k m * m * (m + 6) = L * (m + 6) := rfl
      rw [hL_eq', hsum_eq']
      omega
  refine ⟨k, hk_spec, hprice, ?_⟩
  intro A R D X G hrefl htrans hD hG
  have hstep : ∀ m : ℕ, 1 ≤ m → m ≤ u →
      R (D m) (if Nat.Coprime m (n - m) then D (m + 1) else X m) (price m) := by
    intro m hm1 hmu
    have hmn : m < n := by omega
    set d := n - m
    obtain ⟨hk_pos, _, hk_mid, hk_end⟩ := hk_spec m hm1 hmu
    have hchain : ∀ r : ℕ, r ≤ k m →
        R (G m 0)
          (if r = k m then (if Nat.Coprime m d then D (m + 1) else X m) else G m (r * m))
          (∑ i ∈ Finset.range r, TmDescClock.fee m d (i * m)) := by
      intro r hr
      induction r with
      | zero =>
        simp only [Nat.ne_of_lt (by omega : 0 < k m), ite_false, zero_mul, Finset.range_zero,
          Finset.sum_empty]
        exact hrefl (G m 0)
      | succ s ih =>
        have ih' := ih (by omega)
        simp only [Nat.ne_of_lt (by omega : s < k m), ite_false] at ih'
        have hg := hG m (s * m) hm1 hmn
        rw [Finset.sum_range_succ]
        have hcomp := htrans _ _ _ _ _ ih' hg
        have heq_idx : s * m + m - 1 = (s + 1) * m - 1 := by
          have : s * m + m = (s + 1) * m := by ring
          rw [this]
        have heq_next : s * m + m = (s + 1) * m := by ring
        by_cases hlast : s + 1 = k m
        · simp only [hlast, ite_true]
          by_cases hcop : Nat.Coprime m d
          · rw [ite_eq_left hcop] at hk_end ⊢
            have hα0 : TmDescClock.α d (s * m + m - 1) = 0 := by
              rw [heq_idx, hlast]; exact hk_end.1
            dsimp only [d] at hα0
            change R _ (if TmDescClock.α (n - m) (s * m + m - 1) = 0 then D (m + 1)
              else if TmDescClock.α (n - m) (s * m + m - 1) = 1 then X m else _) _ at hcomp
            rw [ite_eq_left hα0] at hcomp
            exact hcomp
          · rw [ite_eq_right hcop] at hk_end ⊢
            have h10 : (1 : ℕ) ≠ 0 := by omega
            have hα1 : TmDescClock.α d (s * m + m - 1) = 1 := by
              rw [heq_idx, hlast]; exact hk_end.1
            dsimp only [d] at hα1
            change R _ (if TmDescClock.α (n - m) (s * m + m - 1) = 0 then D (m + 1)
              else if TmDescClock.α (n - m) (s * m + m - 1) = 1 then X m else _) _ at hcomp
            rw [hα1, ite_eq_right h10, ite_eq_left rfl] at hcomp
            exact hcomp
        · simp only [hlast, ite_false]
          have hgt := hk_mid (s + 1) (by omega) (by omega)
          have hne0 : TmDescClock.α d (s * m + m - 1) ≠ 0 := by
            rw [heq_idx]; dsimp [d] at *; omega
          have hne1 : TmDescClock.α d (s * m + m - 1) ≠ 1 := by
            rw [heq_idx]; dsimp [d] at *; omega
          dsimp only [d] at hne0 hne1
          change R _ (if TmDescClock.α (n - m) (s * m + m - 1) = 0 then D (m + 1)
            else if TmDescClock.α (n - m) (s * m + m - 1) = 1 then X m
            else G m (s * m + m)) _ at hcomp
          rw [ite_eq_right hne0, ite_eq_right hne1] at hcomp
          exact (congrArg (fun x => R (G m 0) (G m x)
            (∑ i ∈ Finset.range s, TmDescClock.fee m d (i * m) +
              TmDescClock.fee m d (s * m))) heq_next).mp hcomp
    have hfull := hchain (k m) le_rfl
    simp only [ite_true] at hfull
    have htot := htrans _ _ _ _ _ (hD m hm1 hmn) hfull
    rwa [hprice m hm1 hmu] at htot
  have houter : ∀ l : ℕ, l ≤ u →
      R (D 1) (if l = u then (if n.Prime then D n else X n.minFac) else D (l + 1))
        (∑ m ∈ Finset.Icc 1 l, price m) := by
    intro l hl
    induction l with
    | zero =>
      have hu_pos : 1 ≤ u := by
        dsimp [u]
        split_ifs with hp
        · omega
        · exact le_trans (by omega : 1 ≤ 2) (Nat.minFac_prime (by omega)).two_le
      simp only [Nat.ne_of_lt (by omega : 0 < u), ite_false, zero_add]
      have hemp : Finset.Icc 1 0 = ∅ := by simp
      rw [hemp, Finset.sum_empty]
      exact hrefl (D 1)
    | succ s ih =>
      have ih' := ih (by omega)
      have hu_pos : 1 ≤ u := by omega
      simp only [Nat.ne_of_lt (by omega : s < u), ite_false] at ih'
      have hs := hstep (s + 1) (by omega) hl
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1)]
      have hcomp := htrans _ _ _ _ _ ih' hs
      by_cases hlast : s + 1 = u
      · simp only [hlast, ite_true]
        rw [hlast] at hcomp
        dsimp [u] at hcomp ⊢
        by_cases hp : n.Prime
        · simp only [hp, ite_true] at hcomp ⊢
          have hcop : Nat.Coprime (n - 1) (n - (n - 1)) := by
            have : n - (n - 1) = 1 := by omega
            rw [this]
            exact Nat.coprime_one_right _
          rw [ite_eq_left hcop] at hcomp
          have heq : n - 1 + 1 = n := by omega
          rwa [heq] at hcomp
        · simp only [hp, ite_false] at hcomp ⊢
          have hnc := TmDescClock.not_coprime_minFac hn
          rw [ite_eq_right hnc] at hcomp
          exact hcomp
      · simp only [hlast, ite_false]
        have hcop := TmDescClock.coprime_of_lt_u hn (by omega : 1 ≤ s + 1) (by omega : s + 1 < u)
        rw [ite_eq_left hcop] at hcomp
        exact hcomp
  have hfin := houter u le_rfl
  simpa using hfin
