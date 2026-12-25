import Mathlib

open Finset

namespace CubicPlateauProof

noncomputable section

private def elem (s : Finset ℕ) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, (x i)^3

private lemma elem_congr {s : Finset ℕ} {x y : ℕ → ℝ}
    (h : ∀ i ∈ s, x i = y i) (k : ℕ) : elem s k x = elem s k y := by
  unfold elem
  refine sum_congr rfl fun t ht => prod_congr rfl fun i hi => ?_
  rw [h i ((mem_powersetCard.mp ht).1 hi)]

private lemma elem_nonneg {s : Finset ℕ} {x : ℕ → ℝ}
    (h : ∀ i ∈ s, 0 ≤ x i) (k : ℕ) : 0 ≤ elem s k x := by
  unfold elem
  exact sum_nonneg fun t ht => prod_nonneg fun i hi =>
    pow_nonneg (h i ((mem_powersetCard.mp ht).1 hi)) _

private lemma elem_insert {s : Finset ℕ} {i : ℕ} (hi : i ∉ s)
    (k : ℕ) (x : ℕ → ℝ) :
    elem (insert i s) (k+1) x = elem s (k+1) x + (x i)^3 * elem s k x := by
  have hn : ∀ t ∈ s.powersetCard k, i ∉ t :=
    fun t ht hit => hi ((mem_powersetCard.mp ht).1 hit)
  have hd : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert i)) := by
    refine disjoint_left.mpr ?_
    intro t ht him
    obtain ⟨u, _, rfl⟩ := mem_image.mp him
    exact hi ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))
  have hinj : Set.InjOn (fun t : Finset ℕ => insert i t)
      (s.powersetCard k : Set (Finset ℕ)) := by
    intro a ha b hb hab
    exact (Finset.insert_right_inj (hn a ha) (hn b hb)).mp hab
  unfold elem
  rw [powersetCard_succ_insert hi, sum_union hd, sum_image hinj, mul_sum]
  refine congrArg (fun w : ℝ => (∑ t ∈ s.powersetCard (k+1), ∏ l ∈ t, (x l)^3) + w) ?_
  exact sum_congr rfl fun t ht => prod_insert (hn t ht)

private lemma pair_form (r : Finset ℕ) (i j : ℕ) (hi : i ∉ insert j r)
    (hj : j ∉ r) (k : ℕ) (y : ℕ → ℝ) (hy : ∀ l ∈ r, 0 ≤ y l) :
    ∃ A B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ z : ℕ → ℝ, (∀ l ∈ r, z l = y l) →
      elem (insert i (insert j r)) (k+1) z =
        A + B * (z i ^ 3 + z j ^ 3) + C * (z i * z j)^3 := by
  cases k with
  | zero =>
    refine ⟨elem r 1 y, 1, 0, zero_le_one, le_rfl, ?_⟩
    intro z hz
    rw [elem_insert hi, elem_insert hj, elem_congr hz]
    simp [elem, powersetCard_zero]
    ring
  | succ n =>
    refine ⟨elem r (n+1+1) y, elem r (n+1) y, elem r n y,
      elem_nonneg hy _, elem_nonneg hy _, ?_⟩
    intro z hz
    rw [elem_insert hi, elem_insert hj, elem_insert hj]
    simp only [elem_congr hz]
    ring

-- If concentrating the pair cannot help, equalizing it cannot hurt.
private lemma pair_bound {a b z d B C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz0 : 0 ≤ z) (hz : z^2 = a^2 + b^2) (hd0 : 0 ≤ d) (hd : 2*d^2 = a^2 + b^2)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : B*z^3 ≤ B*(a^3+b^3) + C*(a*b)^3) :
    B*(a^3+b^3) + C*(a*b)^3 ≤ B*(d^3+d^3) + C*(d*d)^3 := by
  have hw := add_pos ha hb
  have hp := mul_pos ha hb
  have h₁ : (a*b)^2 ≤ (a+b)*(z^3-(a^3+b^3)) := by
    have he :
        4*(a+b)*(z^3-(a^3+b^3)) - 4*(a*b)^2 =
          (a+b-z)^2 * ((a+b)^2 + 2*(a+b)*z - z^2) := by
      linear_combination (4*(a+b)^2 + z^2 + (a^2+b^2)) * hz
    have hn : 0 ≤ (a+b)^2 + 2*(a+b)*z - z^2 := by
      nlinarith only [hz, hp, mul_nonneg hw.le hz0]
    linarith only [he, mul_nonneg (sq_nonneg (a+b-z)) hn]
  have hBC : B ≤ C*(a*b)*(a+b) := by
    apply (mul_le_mul_iff_left₀ (pow_pos hp 2)).mp
    linarith only [mul_le_mul_of_nonneg_left h₁ hB, mul_le_mul_of_nonneg_left h hw.le]
  have h₂ : 2*(a+b)*(a^3+b^3-(d^3+d^3)) ≤ 3*(d^4-(a*b)^2) := by
    have he :
        12*(d^4-(a*b)^2) - 8*(a+b)*(a^3+b^3-(d^3+d^3)) =
          (2*d-(a+b))^2 * (a+b) * (4*d+(a+b)) := by
      linear_combination (3*(2*d^2+(a^2+b^2)) + 6*(a+b)^2) * hd
    have hn : 0 ≤ (2*d-(a+b))^2 * (a+b) * (4*d+(a+b)) := by positivity
    linarith only [he, hn]
  have hdp : a*b ≤ d^2 := by nlinarith [sq_nonneg (a-b)]
  have hdiff : 0 ≤ d^4-(a*b)^2 := by
    nlinarith only [pow_le_pow_left₀ hp.le hdp 2]
  have h₃ : 3*(a*b)*(d^4-(a*b)^2) ≤ 2*((d*d)^3-(a*b)^3) := by
    have hn : 0 ≤ (d^2-a*b)^2 * (2*d^2+a*b) := by positivity
    linarith only [hn]
  apply (mul_le_mul_iff_right₀ hw).mp
  linarith only [mul_le_mul_of_nonneg_left h₂ hB,
    mul_le_mul_of_nonneg_right hBC hdiff,
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hC hw.le)]

private def mass (s : Finset ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ s, (x i)^2

private lemma extremum (s : Finset ℕ) (k : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∃ y : ℕ → ℝ, (∀ i ∈ s, 0 ≤ y i) ∧ mass s y = mass s x ∧
      ∀ z : ℕ → ℝ, (∀ i ∈ s, 0 ≤ z i) → mass s z = mass s x →
        elem s k z ≤ elem s k y ∧
        (elem s k y ≤ elem s k z → ∑ i ∈ s, z i ≤ ∑ i ∈ s, y i) := by
  let K : Set (ℕ → ℝ) := Set.Icc 0 (fun _ => Real.sqrt (mass s x)) ∩
    {z | mass s z = mass s x}
  have hm : Continuous (mass s) := by unfold mass; fun_prop
  have hf : Continuous (elem s k) := by unfold elem; fun_prop
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_eq hm continuous_const)
  let cut (z : ℕ → ℝ) (i : ℕ) := if i ∈ s then z i else 0
  have hcut (z : ℕ → ℝ) (i : ℕ) (hi : i ∈ s) : cut z i = z i := by simp [cut, hi]
  have hmem (z : ℕ → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i) (he : mass s z = mass s x) :
      cut z ∈ K := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      change 0 ≤ cut z i
      by_cases hi : i ∈ s
      · rw [hcut z i hi]; exact hz i hi
      · simp [cut, hi]
    · intro i
      change cut z i ≤ Real.sqrt (mass s x)
      by_cases hi : i ∈ s
      · rw [hcut z i hi, ← he]
        exact Real.le_sqrt_of_sq_le (single_le_sum (f := fun l => (z l)^2)
          (fun l _ => sq_nonneg _) hi)
      · simp [cut, hi]
    · change mass s (cut z) = mass s x
      rw [← he]
      exact sum_congr rfl fun i hi => congrArg (fun v : ℝ => v^2) (hcut z i hi)
  obtain ⟨u, hu, hmax⟩ := hK.exists_isMaxOn ⟨cut x, hmem x hx rfl⟩ hf.continuousOn
  have hc : IsCompact (K ∩ {z | elem s k z = elem s k u}) :=
    hK.inter_right (isClosed_eq hf continuous_const)
  have hs : Continuous (fun z : ℕ → ℝ => ∑ i ∈ s, z i) := by fun_prop
  obtain ⟨y, hy, hsum⟩ := hc.exists_isMaxOn ⟨u, hu, rfl⟩ hs.continuousOn
  have hval : elem s k y = elem s k u := hy.2
  refine ⟨y, fun i _ => hy.1.1.1 i, hy.1.2, ?_⟩
  intro z hz he
  have hzK := hmem z hz he
  have hcz := elem_congr (hcut z) k
  have hle : elem s k z ≤ elem s k y := by
    rw [← hcz, hval]
    exact isMaxOn_iff.mp hmax _ hzK
  refine ⟨hle, fun hge => ?_⟩
  have heq : elem s k (cut z) = elem s k u := hcz.trans ((le_antisymm hle hge).trans hval)
  exact (sum_congr rfl (hcut z)).symm.le.trans (isMaxOn_iff.mp hsum _ ⟨hzK, heq⟩)

private lemma equal_pair (s : Finset ℕ) (k : ℕ) (y : ℕ → ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i)
    (hmax : ∀ z : ℕ → ℝ, (∀ i ∈ s, 0 ≤ z i) → mass s z = mass s y →
      elem s (k+1) z ≤ elem s (k+1) y ∧
      (elem s (k+1) y ≤ elem s (k+1) z → ∑ i ∈ s, z i ≤ ∑ i ∈ s, y i))
    (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (ha : 0 < y i) (hb : 0 < y j) :
    y i = y j := by
  by_cases hij : i = j
  · rw [hij]
  let r := (s.erase i).erase j
  have hjr : j ∉ r := notMem_erase _ _
  have hir : i ∉ insert j r := by simp [r, hij]
  have hji : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm hij, hj⟩
  have hsr : s = insert i (insert j r) := by
    unfold r
    rw [insert_erase hji, insert_erase hi]
  have hyr : ∀ l ∈ r, 0 ≤ y l :=
    fun l hl => hy l (mem_erase.mp (mem_erase.mp hl).2).2
  obtain ⟨A, B, C, hB, hC, hf⟩ := pair_form r i j hir hjr k y hyr
  have htest (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (he : u^2 + v^2 = (y i)^2 + (y j)^2) :
      B*(u^3+v^3) + C*(u*v)^3 ≤ B*((y i)^3+(y j)^3) + C*(y i*y j)^3 ∧
      (B*((y i)^3+(y j)^3) + C*(y i*y j)^3 ≤ B*(u^3+v^3) + C*(u*v)^3 →
        u+v ≤ y i+y j) := by
    let z : ℕ → ℝ := fun l => if l = i then u else if l = j then v else y l
    have zi : z i = u := by simp [z]
    have zj : z j = v := by simp [z, Ne.symm hij]
    have zr : ∀ l ∈ r, z l = y l := by
      intro l hl
      simp [z, (mem_erase.mp hl).1, (mem_erase.mp (mem_erase.mp hl).2).1]
    have hz : ∀ l ∈ s, 0 ≤ z l := by
      intro l hl
      unfold z
      split
      · exact hu
      · split
        · exact hv
        · exact hy l hl
    have hm : mass s z = mass s y := by
      have hr : mass r z = mass r y :=
        sum_congr rfl fun l hl => congrArg (fun w : ℝ => w^2) (zr l hl)
      unfold mass at hr ⊢
      rw [hsr, sum_insert hir, sum_insert hjr, sum_insert hir, sum_insert hjr, zi, zj, hr]
      linarith only [he]
    obtain ⟨h₁, h₂⟩ := hmax z hz hm
    have hr : ∑ l ∈ r, z l = ∑ l ∈ r, y l := sum_congr rfl zr
    rw [hsr, hf z zr, hf y (fun _ _ => rfl), zi, zj] at h₁ h₂
    refine ⟨by linarith only [h₁], fun h => ?_⟩
    have hsum := h₂ (by linarith only [h])
    rw [sum_insert hir, sum_insert hjr, sum_insert hir, sum_insert hjr, zi, zj, hr] at hsum
    linarith only [hsum]
  let z := Real.sqrt ((y i)^2 + (y j)^2)
  let d := Real.sqrt (((y i)^2 + (y j)^2) / 2)
  have hz : z^2 = (y i)^2 + (y j)^2 := Real.sq_sqrt (by positivity)
  have hd : 2*d^2 = (y i)^2 + (y j)^2 := by
    unfold d
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hcon := (htest z 0 (Real.sqrt_nonneg _) le_rfl (by linarith only [hz])).1
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero] at hcon
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have heq := (htest d d hd0 hd0
    (by linarith only [hd])).2 (pair_bound ha hb (Real.sqrt_nonneg _) hz hd0 hd hB hC hcon)
  have hsq := pow_le_pow_left₀ (add_nonneg hd0 hd0) heq 2
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith only [hsq, hd, sq_nonneg (y i - y j)]

end

end CubicPlateauProof

open CubicPlateauProof

theorem Conjectures.Goldbach.Cond2CubicPlateau : (∀ (s : Finset ℕ) (x : ℕ → ℝ) (k : ℕ), 1 ≤ k → k ≤ s.card →
  (∀ i ∈ s, 0 ≤ x i) →
  ∃ m : ℕ, k ≤ m ∧ m ≤ s.card ∧
    (∑ t ∈ s.powersetCard k, ∏ i ∈ t, (x i)^3) ^ 2 * (m : ℝ) ^ (3*k) ≤
      (m.choose k : ℝ) ^ 2 * (∑ i ∈ s, (x i)^2) ^ (3*k)) := by
  intro s x k hk hks hx
  obtain ⟨y, hy, hm, hmax⟩ := extremum s k x hx
  have hle := (hmax x hx rfl).1
  let p := s.filter fun i => 0 < y i
  have hps : p ⊆ s := filter_subset _ _
  have hzero (i : ℕ) (hi : i ∈ s) (hn : i ∉ p) : y i = 0 :=
    le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi, h⟩)) (hy i hi)
  have hsupp : elem p k y = elem s k y := by
    unfold elem
    refine sum_subset (powersetCard_mono hps) ?_
    intro t ht hn
    obtain ⟨hts, htk⟩ := mem_powersetCard.mp ht
    have hnp : ¬ t ⊆ p := fun h => hn (mem_powersetCard.mpr ⟨h, htk⟩)
    obtain ⟨i, hi, hip⟩ := Finset.not_subset.mp hnp
    exact prod_eq_zero hi (by simp [hzero i (hts hi) hip])
  rw [← hsupp] at hle
  have hx0 := elem_nonneg hx k
  by_cases hkp : k ≤ p.card
  · obtain ⟨j, hj⟩ := card_pos.mp (show 0 < p.card by omega)
    have hconst : ∀ i ∈ p, y i = y j := by
      intro i hi
      obtain ⟨his, hai⟩ := mem_filter.mp hi
      obtain ⟨hjs, haj⟩ := mem_filter.mp hj
      cases k with
      | zero => omega
      | succ n =>
        exact equal_pair s n y hy (fun z hz he => hmax z hz (he.trans hm))
          i j his hjs hai haj
    have hmass : mass s x = (p.card : ℝ) * (y j)^2 := by
      rw [← hm]
      unfold mass
      calc
        _ = ∑ i ∈ p, (y i)^2 := (sum_subset hps (fun i hi hn => by
          simp [hzero i hi hn])).symm
        _ = ∑ _i ∈ p, (y j)^2 := sum_congr rfl fun i hi => by rw [hconst i hi]
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have hval : elem p k y = (p.card.choose k : ℝ) * ((y j)^3)^k := by
      unfold elem
      calc
        _ = ∑ _t ∈ p.powersetCard k, ((y j)^3)^k := by
          refine sum_congr rfl fun t ht => ?_
          obtain ⟨htp, htk⟩ := mem_powersetCard.mp ht
          calc
            _ = ∏ _i ∈ t, (y j)^3 :=
              prod_congr rfl fun i hi => by rw [hconst i (htp hi)]
            _ = _ := by rw [prod_const, htk]
        _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]
    refine ⟨p.card, hkp, card_le_card hps, ?_⟩
    change (elem s k x)^2 * (p.card : ℝ)^(3*k) ≤
      (p.card.choose k : ℝ)^2 * (mass s x)^(3*k)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hle 2)
      (by positivity : 0 ≤ (p.card : ℝ)^(3*k))).trans ?_
    rw [hval, hmass, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    exact le_of_eq (by ring)
  · refine ⟨k, le_rfl, hks, ?_⟩
    have hp0 : elem p k y = 0 := by
      unfold elem
      rw [powersetCard_eq_empty.mpr (lt_of_not_ge hkp), sum_empty]
    have he : elem s k x = 0 := le_antisymm (hle.trans_eq hp0) hx0
    change (elem s k x)^2 * (k : ℝ)^(3*k) ≤
      (k.choose k : ℝ)^2 * (mass s x)^(3*k)
    rw [he, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (sum_nonneg fun i _ => sq_nonneg _) _)
