import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval

namespace WangDeterminantSpacing

theorem dvd_sub {p q : ℕ} (hp : 0 < p) (_hq : 0 < q) {x y x₀ y₀ : ℤ}
    (h : x*(q : ℤ)-y*(p : ℤ) = x₀*(q : ℤ)-y₀*(p : ℤ)) :
    ((p / p.gcd q : ℕ) : ℤ) ∣ x-x₀ := by
  let d := p.gcd q
  let p' := p/d
  let q' := q/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hp' : (p : ℤ) = (d : ℤ)*(p' : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
  have hq' : (q : ℤ) = (d : ℤ)*(q' : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
  have he : (x-x₀)*(q : ℤ) = (y-y₀)*(p : ℤ) := by
    calc
      _ = (x*(q : ℤ)-y*(p : ℤ))-(x₀*(q : ℤ)-y₀*(p : ℤ))+(y-y₀)*(p : ℤ) := by ring
      _ = _ := by rw [h, sub_self, zero_add]
  have hdiv : (p : ℤ) ∣ (x-x₀)*(q : ℤ) := ⟨y-y₀, he.trans (mul_comm _ _)⟩
  have hred : (p' : ℤ) ∣ (x-x₀)*(q' : ℤ) := by
    apply (mul_dvd_mul_iff_left hd0).mp
    rwa [← hp', mul_left_comm, ← hq']
  have hcop : p'.Coprime q' := Nat.coprime_div_gcd_div_gcd (m := p) (n := q) hd
  have hgcd : Int.gcd (p' : ℤ) (q' : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hcop
  exact Int.dvd_of_dvd_mul_left_of_gcd_one hred hgcd

end WangDeterminantSpacing

namespace WangProgressionCount

theorem card_le (s : Finset ℤ) (K m : ℕ) (hm : 0 < m)
    (hin : ∀ x ∈ s, -(K : ℤ) ≤ x ∧ x ≤ K)
    (hstep : ∀ x ∈ s, ∀ y ∈ s, (m : ℤ) ∣ x-y) :
    s.card ≤ 1+(2*K)/m := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let x₀ := s.min' hs
  have hx₀ : x₀ ∈ s := s.min'_mem hs
  have hdiff (x : ℤ) (hx : x ∈ s) : 0 ≤ x-x₀ := by
    have hmin : x₀ ≤ x := s.min'_le x hx
    omega
  have hcast (x : ℤ) (hx : x ∈ s) : ((x-x₀).toNat : ℤ) = x-x₀ :=
    Int.toNat_of_nonneg (hdiff x hx)
  let f (x : ℤ) : ℕ := (x-x₀).toNat/m
  have hmul (x : ℤ) (hx : x ∈ s) : f x*m = (x-x₀).toNat := by
    have hd : (m : ℤ) ∣ ((x-x₀).toNat : ℤ) := by
      rw [hcast x hx]
      exact hstep x hx x₀ hx₀
    exact Nat.div_mul_cancel (Int.ofNat_dvd.mp hd)
  have hmap : Set.MapsTo f (s : Set ℤ) (Finset.range (1+(2*K)/m) : Set ℕ) := by
    intro x hx
    change x ∈ s at hx
    change f x ∈ Finset.range _
    rw [Finset.mem_range]
    have hxbound : (x-x₀).toNat ≤ 2*K := by
      have hu := (hin x hx).2
      have hl := (hin x₀ hx₀).1
      omega
    have hq : f x ≤ (2*K)/m :=
      (Nat.le_div_iff_mul_le hm).mpr (by simpa only [hmul x hx] using hxbound)
    omega
  have hinj : (s : Set ℤ).InjOn f := by
    intro x hx y hy hxy
    change x ∈ s at hx
    change y ∈ s at hy
    have hxy' : (x-x₀).toNat = (y-x₀).toNat := by
      rw [← hmul x hx, ← hmul y hy, hxy]
    have he : ((x-x₀).toNat : ℤ) = ((y-x₀).toNat : ℤ) := congrArg Nat.cast hxy'
    rw [hcast x hx, hcast y hy] at he
    omega
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f hmap hinj

end WangProgressionCount

namespace WangDeterminantFiber

private theorem card_bound (S : Finset (ℤ × ℤ)) (p q K : ℕ) (d : ℤ)
    (hp : 0 < p) (hq : 0 < q)
    (hbox : ∀ v ∈ S, -(K : ℤ) ≤ v.1 ∧ v.1 ≤ K)
    (hdet : ∀ v ∈ S, v.1*(q : ℤ)-v.2*(p : ℤ) = d) :
    S.card ≤ 1+(2*K*(p.gcd q))/p := by
  have hpin : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hproj : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)) := by
    intro u hu v hv huv
    have h := (hdet u hu).trans (hdet v hv).symm
    change u.1 = v.1 at huv
    rw [huv] at h
    exact Prod.ext huv (mul_right_cancel₀ hpin (sub_right_inj.mp h))
  have hbox' (x : ℤ) (hx : x ∈ S.image Prod.fst) : -(K : ℤ) ≤ x ∧ x ≤ K := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact hbox v hv
  have hstep (x : ℤ) (hx : x ∈ S.image Prod.fst) (y : ℤ) (hy : y ∈ S.image Prod.fst) :
      ((p/p.gcd q : ℕ) : ℤ) ∣ x-y := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact WangDeterminantSpacing.dvd_sub hp hq ((hdet u hu).trans (hdet v hv).symm)
  have hg : 0 < p.gcd q := Nat.gcd_pos_of_pos_left q hp
  have hm : 0 < p/p.gcd q := Nat.div_pos (Nat.gcd_le_left q hp) hg
  have hcount := WangProgressionCount.card_le (S.image Prod.fst) K (p/p.gcd q) hm hbox' hstep
  rw [Finset.card_image_of_injOn hproj] at hcount
  have hdiv : (2*K)/(p/p.gcd q) = 2*K*(p.gcd q)/p := by
    calc
      _ = (2*K*(p.gcd q))/((p/p.gcd q)*(p.gcd q)) := (Nat.mul_div_mul_right _ _ hg).symm
      _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left p q)]
  rwa [hdiv] at hcount

end WangDeterminantFiber

theorem Conjectures.Goldbach.AlpogeWangDeterminantFiberBudget : (by
  classical
  exact
    ∀ (p q K : ℕ), 0 < p → 0 < q → ∀ d : ℤ,
      let box := Finset.Icc (-(K : ℤ)) (K : ℤ)
      let fiber := (box.product box).filter (fun v => v.1*(q : ℤ)-v.2*(p : ℤ)=d)
      fiber.card ≤ 1+(2*K*(p.gcd q))/(max p q)) := by
  classical
  intro p q K hp hq d box fiber
  have hproperty (v : ℤ × ℤ) (hv : v ∈ fiber) :
      (-(K : ℤ) ≤ v.1 ∧ v.1 ≤ K) ∧ (-(K : ℤ) ≤ v.2 ∧ v.2 ≤ K) ∧
      v.1*(q : ℤ)-v.2*(p : ℤ) = d := by
    have hv' := Finset.mem_filter.mp hv
    have hb := Finset.mem_product.mp hv'.1
    exact ⟨Finset.mem_Icc.mp hb.1, Finset.mem_Icc.mp hb.2, hv'.2⟩
  by_cases hqp : q ≤ p
  · simpa only [max_eq_left hqp] using
      WangDeterminantFiber.card_bound fiber p q K d hp hq (fun v hv => (hproperty v hv).1)
        (fun v hv => (hproperty v hv).2.2)
  · have hpq : p ≤ q := (lt_of_not_ge hqp).le
    let swapped := fiber.image Prod.swap
    have hswapBox (v : ℤ × ℤ) (hv : v ∈ swapped) : -(K : ℤ) ≤ v.1 ∧ v.1 ≤ K := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      exact (hproperty u hu).2.1
    have hswapDet (v : ℤ × ℤ) (hv : v ∈ swapped) : v.1*(p : ℤ)-v.2*(q : ℤ) = -d := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      change u.2*(p : ℤ)-u.1*(q : ℤ) = -d
      exact (neg_sub _ _).symm.trans (congrArg Neg.neg (hproperty u hu).2.2)
    have h := WangDeterminantFiber.card_bound swapped q p K (-d) hq hp hswapBox hswapDet
    change (fiber.image Prod.swap).card ≤ _ at h
    rw [Finset.card_image_of_injOn Prod.swap_injective.injOn, Nat.gcd_comm q p] at h
    simpa only [max_eq_right hpq] using h
