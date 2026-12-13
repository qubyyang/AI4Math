import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Erdos.SidonExactExtensionStateForAFullWindow : (by
  classical
  exact
    let sid := fun S : Finset ℕ =>
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
        b - a = d - c → a = c ∧ b = d
    let D := fun S : Finset ℕ =>
      (S ×ˢ S).filter (fun p => p.1 < p.2) |>.image (fun p => p.2 - p.1)
    ∀ (U W : ℕ) (A B : Finset ℕ), sid A → sid B →
    A ⊆ Finset.Icc 1 U → B ⊆ Finset.Icc 1 U →
    let J := Finset.Ioc U (U + W)
    let risk := fun S : Finset ℕ => J.filter (fun y => ∃ a ∈ S, y - a ∈ D S)
    (D A ∩ Finset.Icc 1 W) = (D B ∩ Finset.Icc 1 W) →
    A.filter (fun a => U < a + W) = B.filter (fun a => U < a + W) →
    risk A = risk B →
    ∀ T : Finset ℕ, T ⊆ J → (sid (A ∪ T) ↔ sid (B ∪ T))) := by
  intro sid D U W A B hA hB hAU hBU J risk hDiff hSuffix hRisk T hTJ
  have memDiff (S : Finset ℕ) (n : ℕ) :
      n ∈ D S ↔ ∃ a ∈ S, ∃ b ∈ S, a < b ∧ b - a = n := by
    change n ∈ ((S ×ˢ S).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1) ↔ _
    constructor
    · intro hn
      obtain ⟨⟨a, b⟩, hab, hEq⟩ := Finset.mem_image.mp hn
      obtain ⟨habS, hlt⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp habS
      exact ⟨a, ha, b, hb, hlt, hEq⟩
    · rintro ⟨a, ha, b, hb, hlt, hEq⟩
      exact Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩, hEq⟩
  have newBounds {y : ℕ} (hy : y ∈ T) : U < y ∧ y ≤ U + W :=
    Finset.mem_Ioc.mp (hTJ hy)
  have newDiffBounds {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b) :
      b - a ∈ Finset.Icc 1 W := by
    obtain ⟨haU, _⟩ := newBounds ha
    obtain ⟨_, hbW⟩ := newBounds hb
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have characterize (S : Finset ℕ) (hS : sid S) (hSU : S ⊆ Finset.Icc 1 U) :
      sid (S ∪ T) ↔
        sid T ∧
        (∀ n ∈ D T, n ∉ D S ∩ Finset.Icc 1 W) ∧
        (∀ y ∈ T, y ∉ risk S) ∧
        (∀ a ∈ S.filter (fun a => U < a + W), ∀ y ∈ T, y - a ∉ D T) := by
    have oldBound {x : ℕ} (hx : x ∈ S) : x ≤ U :=
      (Finset.mem_Icc.mp (hSU hx)).2
    have oldNew {x y : ℕ} (hx : x ∈ S) (hy : y ∈ T) : x < y :=
      lt_of_le_of_lt (oldBound hx) (newBounds hy).1
    have oldMem {x : ℕ} (hx : x ∈ S) : x ∈ S ∪ T :=
      Finset.mem_union.mpr (Or.inl hx)
    have newMem {x : ℕ} (hx : x ∈ T) : x ∈ S ∪ T :=
      Finset.mem_union.mpr (Or.inr hx)
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a ha b hb c hc d hd hab hcd heq
        exact h a (newMem ha) b (newMem hb) c (newMem hc) d (newMem hd) hab hcd heq
      · intro n hnT hnShort
        obtain ⟨a, ha, b, hb, hab, hOld⟩ := (memDiff S n).mp (Finset.mem_inter.mp hnShort).1
        obtain ⟨c, hc, d, hd, hcd, hNew⟩ := (memDiff T n).mp hnT
        have heq := (h a (oldMem ha) b (oldMem hb) c (newMem hc) d (newMem hd)
          hab hcd (hOld.trans hNew.symm)).1
        exact (ne_of_lt (oldNew ha hc)) heq
      · intro y hy hyRisk
        obtain ⟨_, a, ha, hya⟩ := Finset.mem_filter.mp hyRisk
        obtain ⟨c, hc, d, hd, hcd, hOld⟩ := (memDiff S (y - a)).mp hya
        have heq := (h c (oldMem hc) d (oldMem hd) a (oldMem ha) y (newMem hy)
          hcd (oldNew ha hy) hOld).2
        exact (ne_of_lt (oldNew hd hy)) heq
      · intro a ha y hy hya
        have haS := (Finset.mem_filter.mp ha).1
        obtain ⟨c, hc, d, hd, hcd, hNew⟩ := (memDiff T (y - a)).mp hya
        have heq := (h a (oldMem haS) y (newMem hy) c (newMem hc) d (newMem hd)
          (oldNew haS hy) hcd hNew.symm).1
        exact (ne_of_lt (oldNew haS hc)) heq
    · rintro ⟨hT, hShort, hSafe, hTail⟩
      have noOldNew {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S)
          (hc : c ∈ T) (hd : d ∈ T) (hab : a < b) (hcd : c < d)
          (heq : b - a = d - c) : False :=
        hShort (d - c) ((memDiff T _).mpr ⟨c, hc, d, hd, hcd, rfl⟩)
          (Finset.mem_inter.mpr
            ⟨(memDiff S _).mpr ⟨a, ha, b, hb, hab, heq⟩, newDiffBounds hc hd hcd⟩)
      have noOldMixed {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S)
          (hc : c ∈ S) (hd : d ∈ T) (hab : a < b) (heq : b - a = d - c) : False :=
        hSafe d hd (Finset.mem_filter.mpr
          ⟨hTJ hd, c, hc, (memDiff S _).mpr ⟨a, ha, b, hb, hab, heq⟩⟩)
      have noMixedNew {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ T)
          (hc : c ∈ T) (hd : d ∈ T) (hcd : c < d) (heq : b - a = d - c) : False := by
        have hbU := (newBounds hb).1
        have hab := oldNew ha hb
        have hle := (Finset.mem_Icc.mp (newDiffBounds hc hd hcd)).2
        exact hTail a (Finset.mem_filter.mpr ⟨ha, by omega⟩) b hb
          ((memDiff T _).mpr ⟨c, hc, d, hd, hcd, heq.symm⟩)
      have mixedEq {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ T)
          (hc : c ∈ S) (hd : d ∈ T) (heq : b - a = d - c) : a = c ∧ b = d := by
        have hab := oldNew ha hb
        have hcd := oldNew hc hd
        rcases lt_trichotomy a c with hac | hac | hca
        · exact (noOldNew ha hc hb hd hac (by omega) (by omega)).elim
        · exact ⟨hac, by omega⟩
        · exact (noOldNew hc ha hd hb hca (by omega) (by omega)).elim
      have classify {a b : ℕ} (ha : a ∈ S ∪ T) (hb : b ∈ S ∪ T) (hab : a < b) :
          (a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ b ∈ T) ∨ (a ∈ T ∧ b ∈ T) := by
        rcases Finset.mem_union.mp ha with ha | ha <;>
          rcases Finset.mem_union.mp hb with hb | hb
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr (Or.inl ⟨ha, hb⟩)
        · exact (not_lt_of_ge (oldNew hb ha).le hab).elim
        · exact Or.inr (Or.inr ⟨ha, hb⟩)
      intro a ha b hb c hc d hd hab hcd heq
      rcases classify ha hb hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rcases classify hc hd hcd with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact hS a ha b hb c hc d hd hab hcd heq
      · exact (noOldMixed ha hb hc hd hab heq).elim
      · exact (noOldNew ha hb hc hd hab hcd heq).elim
      · exact (noOldMixed hc hd ha hb hcd heq.symm).elim
      · exact mixedEq ha hb hc hd heq
      · exact (noMixedNew ha hb hc hd hcd heq).elim
      · exact (noOldNew hc hd ha hb hcd hab heq.symm).elim
      · exact (noMixedNew hc hd ha hb hab heq.symm).elim
      · exact hT a ha b hb c hc d hd hab hcd heq
  rw [characterize A hA hAU, characterize B hB hBU, hDiff, hSuffix, hRisk]
