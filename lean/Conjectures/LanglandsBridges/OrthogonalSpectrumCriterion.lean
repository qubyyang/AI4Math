import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.OrthogonalSpectrumCriterion : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (b : K) (S : Multiset K),
      2 ≤ n → b ≠ 0 → 0 ∉ S → S.card = 2 * n →
      let partner : K → K := fun z => b ^ 2 / z
      let pairs : Multiset K → Multiset K := fun Z => Z + Z.map partner
      (S.map partner = S → (S.prod = b ^ (2 * n) ∨ S.prod = -(b ^ (2 * n)))) ∧
      ((S.map partner = S ∧ S.prod = b ^ (2 * n)) ↔
        (∃ Z : Multiset K, Z.card = n ∧ S = pairs Z)) ∧
      ((S.map partner = S ∧ S.prod = -(b ^ (2 * n))) ↔
        (∃ Z : Multiset K, Z.card = n - 1 ∧
          S = Multiset.cons b (Multiset.cons (-b) (pairs Z))))) := by
  classical
  intro K _ _ n b S hn hb hzero hcard
  let p : K → K := fun x => b ^ 2 / x
  let P : Multiset K → Multiset K := fun Z => Z + Z.map p
  let N : Multiset K → Multiset K := fun Z => Multiset.cons b (Multiset.cons (-b) (P Z))
  change (S.map p = S → S.prod = b ^ (2 * n) ∨ S.prod = -(b ^ (2 * n))) ∧
    ((S.map p = S ∧ S.prod = b ^ (2 * n)) ↔ ∃ Z, Z.card = n ∧ S = P Z) ∧
    ((S.map p = S ∧ S.prod = -(b ^ (2 * n))) ↔ ∃ Z, Z.card = n - 1 ∧ S = N Z)
  have pinvol (x : K) : p (p x) = x := div_div_cancel₀ (pow_ne_zero 2 hb)
  have ppos : p b = b := (div_eq_iff hb).2 (pow_two b)
  have pneg : p (-b) = -b := by
    apply (div_eq_iff (neg_ne_zero.mpr hb)).2
    ring
  have fixed (x : K) (hx : x ≠ 0) (h : p x = x) : x = b ∨ x = -b := by
    apply eq_or_eq_neg_of_sq_eq_sq x b
    exact (pow_two x).trans ((div_eq_iff hx).mp h).symm
  have pairCons (x : K) (Z : Multiset K) :
      P (Multiset.cons x Z) = Multiset.cons x (Multiset.cons (p x) (P Z)) := by
    simp only [P, Multiset.map_cons, Multiset.cons_add, Multiset.add_cons]
  have pairInv (Z : Multiset K) : (P Z).map p = P Z := by
    have hmap : (Z.map p).map p = Z := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr (g := id) rfl (fun x _ => pinvol x)).trans
        (Multiset.map_id Z)
    simpa only [P, Multiset.map_add, hmap] using (add_comm (Z.map p) Z)
  have negInv (Z : Multiset K) : (N Z).map p = N Z := by
    simp only [N, Multiset.map_cons, ppos, pneg, pairInv]
  have pairProd (Z : Multiset K) (hz : 0 ∉ Z) : (P Z).prod = b ^ (2 * Z.card) := by
    induction Z using Multiset.induction_on with
    | empty => simp [P]
    | cons x U ih =>
        have hx : x ≠ 0 := fun he => hz (he ▸ Multiset.mem_cons_self x U)
        have hu : 0 ∉ U := fun he => hz (Multiset.mem_cons_of_mem he)
        rw [pairCons, Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc,
          show x * p x = b ^ 2 from mul_div_cancel₀ _ hx, ih hu, Multiset.card_cons,
          show 2 * (U.card + 1) = 2 + 2 * U.card by omega, pow_add]
  have negProd (Z : Multiset K) (hz : 0 ∉ Z) :
      (N Z).prod = -(b ^ (2 * (Z.card + 1))) := by
    unfold N
    rw [Multiset.prod_cons, Multiset.prod_cons, pairProd Z hz,
      show 2 * (Z.card + 1) = 2 + 2 * Z.card by omega, pow_add]
    ring
  have decompose (m : ℕ) (T : Multiset K) (ht : T.card = 2 * m)
      (htz : 0 ∉ T) (hi : T.map p = T) :
      (∃ Z, Z.card = m ∧ T = P Z) ∨ (∃ Z, Z.card + 1 = m ∧ T = N Z) := by
    induction m generalizing T with
    | zero =>
        have hT : T = 0 := Multiset.card_eq_zero.mp (by omega)
        exact Or.inl ⟨0, Multiset.card_zero, by simpa [P] using hT⟩
    | succ m ih =>
        by_cases hpair : ∃ x U, T = Multiset.cons x (Multiset.cons (p x) U)
        · obtain ⟨x, U, hT⟩ := hpair
          have hUc : U.card = 2 * m := by
            rw [hT, Multiset.card_cons, Multiset.card_cons] at ht
            omega
          have hUz : 0 ∉ U := fun h => htz (hT.symm ▸
            Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))
          have hUi : U.map p = U := by
            rw [hT] at hi
            simp only [Multiset.map_cons, pinvol] at hi
            rw [Multiset.cons_swap (p x) x (U.map p)] at hi
            exact (Multiset.cons_inj_right (p x)).mp ((Multiset.cons_inj_right x).mp hi)
          rcases ih U hUc hUz hUi with ⟨Z, hZc, hZ⟩ | ⟨Z, hZc, hZ⟩
          · refine Or.inl ⟨Multiset.cons x Z, by rw [Multiset.card_cons, hZc], ?_⟩
            rw [hT, hZ, pairCons]
          · refine Or.inr ⟨Multiset.cons x Z, by rw [Multiset.card_cons]; omega, ?_⟩
            rw [hT, hZ]
            unfold N
            rw [pairCons x Z]
            simp only [← Multiset.singleton_add]
            ac_rfl
        · have allFixed (x : K) (hx : x ∈ T) : p x = x := by
            obtain ⟨U, hT⟩ := Multiset.exists_cons_of_mem hx
            have hp : p x ∈ T := hi ▸ Multiset.mem_map_of_mem (f := p) hx
            rw [hT, Multiset.mem_cons] at hp
            rcases hp with he | hp
            · exact he
            · obtain ⟨V, hV⟩ := Multiset.exists_cons_of_mem hp
              exact (hpair ⟨x, V, by rw [hT, hV]⟩).elim
          have root (x : K) (hx : x ∈ T) : x = b ∨ x = -b :=
            fixed x (fun he => htz (he ▸ hx)) (allFixed x hx)
          have noRepeat (x : K) (U : Multiset K) (hT : T = Multiset.cons x U) : x ∉ U := by
            intro hx
            have hxT : x ∈ T := hT.symm ▸ Multiset.mem_cons_self x U
            obtain ⟨V, hV⟩ := Multiset.exists_cons_of_mem hx
            apply hpair
            exact ⟨x, V, by rw [allFixed x hxT, hT, hV]⟩
          obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < T.card by omega)
          obtain ⟨U, hT⟩ := Multiset.exists_cons_of_mem hx
          have hUc : 0 < U.card := by
            rw [hT, Multiset.card_cons] at ht
            omega
          obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp hUc
          obtain ⟨V, hU⟩ := Multiset.exists_cons_of_mem hy
          have hTxy : T = Multiset.cons x (Multiset.cons y V) := by rw [hT, hU]
          have hTyx : T = Multiset.cons y (Multiset.cons x V) :=
            hTxy.trans (Multiset.cons_swap x y V)
          have hyT : y ∈ T := hT.symm ▸ Multiset.mem_cons_of_mem hy
          have hxy : x ≠ y := fun he => noRepeat x U hT (he.symm ▸ hy)
          have horder : (x = b ∧ y = -b) ∨ (x = -b ∧ y = b) := by
            rcases root x hx with hx' | hx' <;> rcases root y hyT with hy' | hy'
            · exact (hxy (hx'.trans hy'.symm)).elim
            · exact Or.inl ⟨hx', hy'⟩
            · exact Or.inr ⟨hx', hy'⟩
            · exact (hxy (hx'.trans hy'.symm)).elim
          have hV : V = 0 := by
            by_contra hv
            obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hv)
            have hzT : z ∈ T := hTxy.symm ▸
              Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz)
            have hzx : z ≠ x := fun he => noRepeat x _ hTxy
              (Multiset.mem_cons_of_mem (he ▸ hz))
            have hzy : z ≠ y := fun he => noRepeat y _ hTyx
              (Multiset.mem_cons_of_mem (he ▸ hz))
            rcases horder with ⟨hxb, hyb⟩ | ⟨hxb, hyb⟩ <;>
              rcases root z hzT with hzb | hzb
            · exact hzx (hzb.trans hxb.symm)
            · exact hzy (hzb.trans hyb.symm)
            · exact hzy (hzb.trans hyb.symm)
            · exact hzx (hzb.trans hxb.symm)
          have hm : m = 0 := by
            rw [hTxy, hV, Multiset.card_cons, Multiset.card_cons, Multiset.card_zero] at ht
            omega
          refine Or.inr ⟨0, by simp [hm], ?_⟩
          rcases horder with ⟨hxb, hyb⟩ | ⟨hxb, hyb⟩
          · simpa [hxb, hyb, hV, N, P] using hTxy
          · simpa [hxb, hyb, hV, N, P] using hTyx
  have posResult (Z : Multiset K) (hc : Z.card = n) (hs : S = P Z) :
      S.map p = S ∧ S.prod = b ^ (2 * n) := by
    have hz : 0 ∉ Z := fun h => hzero (hs.symm ▸ Multiset.mem_add.mpr (Or.inl h))
    rw [hs]
    exact ⟨pairInv Z, (pairProd Z hz).trans (congrArg (fun k : ℕ => b ^ (2 * k)) hc)⟩
  have negResult (Z : Multiset K) (hc : Z.card + 1 = n) (hs : S = N Z) :
      S.map p = S ∧ S.prod = -(b ^ (2 * n)) := by
    have hz : 0 ∉ Z := fun h => hzero (hs.symm ▸
      Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h))))
    rw [hs]
    exact ⟨negInv Z, (negProd Z hz).trans (congrArg (fun k : ℕ => -(b ^ (2 * k))) hc)⟩
  have hsign : b ^ (2 * n) ≠ -(b ^ (2 * n)) :=
    fun he => pow_ne_zero _ hb (CharZero.eq_neg_self_iff.mp he)
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hi
    rcases decompose n S hcard hzero hi with ⟨Z, hc, hs⟩ | ⟨Z, hc, hs⟩
    · exact Or.inl (posResult Z hc hs).2
    · exact Or.inr (negResult Z hc hs).2
  · rintro ⟨hi, hp⟩
    rcases decompose n S hcard hzero hi with h | ⟨Z, hc, hs⟩
    · exact h
    · exact (hsign (hp.symm.trans (negResult Z hc hs).2)).elim
  · rintro ⟨Z, hc, hs⟩
    exact posResult Z hc hs
  · rintro ⟨hi, hp⟩
    rcases decompose n S hcard hzero hi with ⟨Z, hc, hs⟩ | ⟨Z, hc, hs⟩
    · exact (hsign ((posResult Z hc hs).2.symm.trans hp)).elim
    · exact ⟨Z, by omega, hs⟩
  · rintro ⟨Z, hc, hs⟩
    exact negResult Z (by omega) hs
