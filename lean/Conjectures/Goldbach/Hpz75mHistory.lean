import Mathlib

private def hpzMomentFlip {n : ℕ} (i : Fin n) (w : Fin n → Bool) : Fin n → Bool :=
  fun k => if k = i then !(w k) else w k

private theorem hpzMomentFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (hpzMomentFlip i) := by
  intro w
  funext k
  by_cases hk : k = i <;> simp [hpzMomentFlip, hk]

private def hpzMomentTerm {n : ℕ} (a : Fin n × Fin n → ℝ) (p : Fin n × Fin n)
    (w : Fin n → Bool) : ℝ :=
  if w p.1 = w p.2 then a p else -a p

private theorem hpzMomentTerm_flip {n : ℕ} (a : Fin n × Fin n → ℝ)
    (p : Fin n × Fin n) (hp : p.1 < p.2) (i : Fin n)
    (hi : i = p.1 ∨ i = p.2) (w : Fin n → Bool) :
    hpzMomentTerm a p (hpzMomentFlip i w) = -hpzMomentTerm a p w := by
  rcases hi with hi | hi
  · subst i
    simp only [hpzMomentTerm, hpzMomentFlip, ite_eq_right (ne_of_gt hp)]
    cases w p.1 <;> cases w p.2 <;> simp
  · subst i
    simp only [hpzMomentTerm, hpzMomentFlip, ite_eq_right (ne_of_lt hp)]
    cases w p.1 <;> cases w p.2 <;> simp

private theorem hpzMoment_distinguishingSite {n : ℕ}
    (p q : Fin n × Fin n) (hp : p.1 < p.2) (hq : q.1 < q.2) (hpq : p ≠ q) :
    ∃ i, (i = p.1 ∨ i = p.2) ∧ i ≠ q.1 ∧ i ≠ q.2 := by
  by_cases h₁ : p.1 = q.1 ∨ p.1 = q.2
  · by_cases h₂ : p.2 = q.1 ∨ p.2 = q.2
    · exfalso
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact (ne_of_lt hp) (h₁.trans h₂.symm)
      · exact hpq (Prod.ext h₁ h₂)
      · exact (lt_asymm hq) (by simpa only [h₁, h₂] using hp)
      · exact (ne_of_lt hp) (h₁.trans h₂.symm)
    · exact ⟨p.2, Or.inr rfl, fun h => h₂ (Or.inl h), fun h => h₂ (Or.inr h)⟩
  · exact ⟨p.1, Or.inl rfl, fun h => h₁ (Or.inl h), fun h => h₁ (Or.inr h)⟩

private theorem hpzMoment_offDiagonal {n : ℕ} (a : Fin n × Fin n → ℝ)
    (p q : Fin n × Fin n) (hp : p.1 < p.2) (hq : q.1 < q.2) (hpq : p ≠ q) :
    (∑ w : Fin n → Bool, hpzMomentTerm a p w * hpzMomentTerm a q w) = 0 := by
  obtain ⟨i, hi, hi₁, hi₂⟩ := hpzMoment_distinguishingSite p q hp hq hpq
  let e := Function.Involutive.toPerm (hpzMomentFlip i) (hpzMomentFlip_involutive i)
  let f := fun w => hpzMomentTerm a p w * hpzMomentTerm a q w
  change (∑ w : Fin n → Bool, f w) = 0
  have hneg (w : Fin n → Bool) : f (e w) = -f w := by
    change hpzMomentTerm a p (hpzMomentFlip i w) *
      hpzMomentTerm a q (hpzMomentFlip i w) = -f w
    have hfixed : hpzMomentTerm a q (hpzMomentFlip i w) = hpzMomentTerm a q w := by
      simp only [hpzMomentTerm, hpzMomentFlip, ite_eq_right hi₁.symm, ite_eq_right hi₂.symm]
    rw [hpzMomentTerm_flip a p hp i hi, hfixed, neg_mul]
  have hsum : (∑ w : Fin n → Bool, f w) = -(∑ w : Fin n → Bool, f w) := calc
    _ = ∑ w : Fin n → Bool, f (e w) := (Equiv.sum_comp e f).symm
    _ = ∑ w : Fin n → Bool, -f w := Finset.sum_congr rfl fun w _ => hneg w
    _ = _ := Finset.sum_neg_distrib f
  let total : ℝ := ∑ w : Fin n → Bool, f w
  change total = 0
  have htwo : (2 : ℝ) * total = 0 := calc
    _ = total + total := two_mul _
    _ = total + -total := congrArg (fun x => total + x) hsum
    _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

private theorem hpzMoment {n : ℕ} (s : Finset (Fin n × Fin n)) (a : Fin n × Fin n → ℝ)
    (ordered : ∀ p ∈ s, p.1 < p.2) :
    (∑ w : Fin n → Bool, (∑ p ∈ s, if w p.1 = w p.2 then a p else -a p)^2) =
      (2 : ℝ)^n * ∑ p ∈ s, (a p)^2 := by
  change (∑ w : Fin n → Bool, (∑ p ∈ s, hpzMomentTerm a p w)^2) = _
  calc
    _ = ∑ w : Fin n → Bool, ∑ p ∈ s, ∑ q ∈ s,
        hpzMomentTerm a p w * hpzMomentTerm a q w := by
      apply Finset.sum_congr rfl
      intro w _
      rw [pow_two, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum s _ _
    _ = ∑ p ∈ s, ∑ q ∈ s, ∑ w : Fin n → Bool,
        hpzMomentTerm a p w * hpzMomentTerm a q w := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = (2 : ℝ)^n * ∑ p ∈ s, (a p)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_eq_single p]
      · have h (w : Fin n → Bool) :
            hpzMomentTerm a p w * hpzMomentTerm a p w = (a p)^2 := by
          by_cases hw : w p.1 = w p.2 <;> simp [hpzMomentTerm, hw, pow_two]
        simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_pi, Finset.prod_const, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      · intro q hq hqp
        exact hpzMoment_offDiagonal a p q (ordered p hp) (ordered q hq) hqp.symm
      · intro h
        exact (h hp).elim

theorem Conjectures.Goldbach.Hpz75mHistory : (by
  classical
  exact
    ∀ (n h : ℕ) (b : ℕ → Fin n → ℕ) (a : Fin n × Fin n → ℝ),
      (∀ j < h, ∀ i k, b j i = b j k → b (j+1) i = b (j+1) k) →
      let E := fun j => (Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
        p.1 < p.2 ∧ b j p.1 = b j p.2
      let X := fun j (w : Fin n → Bool) => ∑ p ∈ E j, if w p.1 = w p.2 then a p else -a p
      (∀ j < h, ∀ v : ℕ → ℝ,
        (∑ w ∈ Finset.univ.filter (fun w => ∀ k ≤ j, X k w = v k), (X (j+1) w - X j w)) = 0) ∧
      (∑ w : Fin n → Bool, (X h w)^2) = (2:ℝ)^n * ∑ p ∈ E h, (a p)^2) := by
  classical
  intro n h b a hb E X
  constructor
  · intro j hj v
    let term (p : Fin n × Fin n) (w : Fin n → Bool) := if w p.1 = w p.2 then a p else -a p
    have hmem (k : ℕ) (p : Fin n × Fin n) : p ∈ E k ↔ p.1 < p.2 ∧ b k p.1 = b k p.2 := by
      simp [E]
    have hmerge {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ h) {i r : Fin n}
        (hir : b k i = b k r) : b l i = b l r := by
      induction l, hkl using Nat.le_induction with
      | base => exact hir
      | succ l hkl ih =>
        have hlh : l < h := lt_of_lt_of_le (Nat.lt_succ_self l) hl
        exact hb l hlh i r (ih (Nat.le_of_lt hlh))
    have hsubset : E j ⊆ E (j+1) := by
      intro p hp
      obtain ⟨hpord, hpblock⟩ := (hmem j p).mp hp
      exact (hmem (j+1) p).mpr ⟨hpord, hb j hj p.1 p.2 hpblock⟩
    let fiber := Finset.univ.filter (fun w => ∀ k ≤ j, X k w = v k)
    change (∑ w ∈ fiber, (X (j+1) w - X j w)) = 0
    have hincrement (w : Fin n → Bool) :
        X (j+1) w - X j w = ∑ p ∈ E (j+1) \ E j, term p w :=
      (eq_sub_of_add_eq (Finset.sum_sdiff (f := fun p => term p w) hsubset)).symm
    simp_rw [hincrement]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hpnew, hpold⟩ := Finset.mem_sdiff.mp hp
    have hseparate : b j p.1 ≠ b j p.2 := fun heq =>
      hpold ((hmem j p).mpr ⟨((hmem (j+1) p).mp hpnew).1, heq⟩)
    let flip (w : Fin n → Bool) (i : Fin n) := if b j i = b j p.1 then !w i else w i
    have hflip_first (w : Fin n → Bool) : flip w p.1 = !w p.1 := by
      simp [flip]
    have hflip_second (w : Fin n → Bool) : flip w p.2 = w p.2 := by
      simp [flip, Ne.symm hseparate]
    have hhistory (w : Fin n → Bool) (k : ℕ) (hk : k ≤ j) : X k (flip w) = X k w := by
      change (∑ q ∈ E k, term q (flip w)) = ∑ q ∈ E k, term q w
      apply Finset.sum_congr rfl
      intro q hq
      have hblock := hmerge hk (Nat.le_of_lt hj) ((hmem k q).mp hq).2
      by_cases hqflip : b j q.1 = b j p.1
      · have hqflip' : b j q.2 = b j p.1 := hblock.symm.trans hqflip
        simp [term, flip, hqflip, hqflip']
      · have hqflip' : b j q.2 ≠ b j p.1 := fun heq => hqflip (hblock.trans heq)
        simp [term, flip, hqflip, hqflip']
    refine Finset.sum_involution (fun w _ => flip w) ?_ ?_ ?_ ?_
    · intro w _
      have hsign : term p (flip w) = -term p w := by
        unfold term
        rw [hflip_first, hflip_second]
        cases w p.1 <;> cases w p.2 <;> simp
      rw [hsign, add_neg_cancel]
    · intro w _ _ hfix
      exact (Bool.not_eq_self _).mp ((hflip_first w).symm.trans (congrFun hfix p.1))
    · intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => (hhistory w k hk).trans (hw' k hk)⟩
    · intro w _
      funext i
      by_cases hi : b j i = b j p.1 <;> simp [flip, hi]
  · refine hpzMoment (E h) a ?_
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
