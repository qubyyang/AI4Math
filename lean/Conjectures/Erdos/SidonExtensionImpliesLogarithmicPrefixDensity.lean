import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace SidonPrefixAux

def Sid (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
    b - a = d - c → a = c ∧ b = d

def diffs (S : Finset ℕ) : Finset ℕ :=
  (S ×ˢ S).filter (fun p => p.1 < p.2) |>.image (fun p => p.2 - p.1)

theorem diff_mem {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a < b) : b - a ∈ diffs S :=
  Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩, hab⟩, rfl⟩

theorem join {A B : Finset ℕ} {L : ℕ} (hA : A ⊆ Finset.Icc 1 L)
    (hB : B ⊆ Finset.Ioc (3 * L) (4 * L)) (sA : Sid A) (sB : Sid B)
    (avoid : ∀ a ∈ B, ∀ b ∈ B, a < b → b - a ∉ diffs A) : Sid (A ∪ B) := by
  have cls (a b : ℕ) (ha : a ∈ A ∪ B) (hb : b ∈ A ∪ B) (hab : a < b) :
      (a ∈ A ∧ b ∈ A ∧ b-a ≤ L) ∨
      (a ∈ A ∧ b ∈ B ∧ L < b-a) ∨ (a ∈ B ∧ b ∈ B ∧ b-a ≤ L) := by
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact .inl ⟨ha, hb, by have := (Finset.mem_Icc.mp (hA hb)).2; omega⟩
    · exact .inr (.inl ⟨ha, hb, by
        have := (Finset.mem_Icc.mp (hA ha)).2
        have := (Finset.mem_Ioc.mp (hB hb)).1
        omega⟩)
    · have := (Finset.mem_Icc.mp (hA hb)).2
      have := (Finset.mem_Ioc.mp (hB ha)).1
      omega
    · exact .inr (.inr ⟨ha, hb, by
        have := (Finset.mem_Ioc.mp (hB ha)).1
        have := (Finset.mem_Ioc.mp (hB hb)).2
        omega⟩)
  intro a ha b hb c hc d hd hab hcd eq
  rcases cls a b ha hb hab with ⟨u,v,_⟩ | ⟨u,v,_⟩ | ⟨u,v,_⟩ <;>
    rcases cls c d hc hd hcd with ⟨s,t,_⟩ | ⟨s,t,_⟩ | ⟨s,t,_⟩
  · exact sA _ u _ v _ s _ t hab hcd eq
  · omega
  · exact (avoid _ s _ t hcd (by rw [← eq]; exact diff_mem u v hab)).elim
  · omega
  · rcases lt_trichotomy a c with h | h | h
    · exact (avoid _ v _ t (by omega) (by rw [show d - b = c - a by omega]; exact diff_mem u s h)).elim
    · omega
    · exact (avoid _ t _ v (by omega) (by rw [show b - d = a - c by omega]; exact diff_mem s u h)).elim
  · omega
  · exact (avoid _ u _ v hab (by rw [eq]; exact diff_mem s t hcd)).elim
  · omega
  · exact sB _ u _ v _ s _ t hab hcd eq

theorem greedy (R : ℕ → ℕ → Prop) [DecidableRel R] (r : ℕ) (S : Finset ℕ) :
    ∃ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, a < b → ¬ R a b) ∧
      r * S.card ≤ r * (r+1) * T.card +
        ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ R p.1 p.2)).card := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hs : S.Nonempty
  swap
  · have h : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst S
    exact ⟨∅, by simp, by simp⟩
  let a := S.min' hs
  have ha : a ∈ S := Finset.min'_mem _ _
  let N := (S.erase a).filter (R a)
  let E := fun U : Finset ℕ => (U ×ˢ U).filter (fun p => p.1 < p.2 ∧ R p.1 p.2)
  let F := N.image (fun b => (a,b))
  have memN {b : ℕ} (hb : b ∈ N) : b ∈ S.erase a ∧ R a b := Finset.mem_filter.mp hb
  have a_lt {b : ℕ} (hb : b ∈ S.erase a) : a < b :=
    lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase hb))
      (Ne.symm (Finset.ne_of_mem_erase hb))
  have countF : F.card = N.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have count {U : Finset ℕ} (hu : U ⊆ S.erase a) : (E U).card + N.card ≤ (E S).card := by
    rw [← countF, ← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨hp, hR⟩ := Finset.mem_filter.mp hp
        obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_of_mem_erase (hu h₁), Finset.mem_of_mem_erase (hu h₂)⟩, hR⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨ha, Finset.mem_of_mem_erase (memN hb).1⟩, a_lt (memN hb).1, (memN hb).2⟩
    · refine Finset.disjoint_left.mpr ?_
      intro p hp hf
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.notMem_erase a S (hu (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
  have strict {U : Finset ℕ} (hu : U ⊆ S.erase a) : U ⊂ S :=
    lt_of_le_of_lt hu (Finset.erase_ssubset ha)
  by_cases hn : N.card ≤ r
  · let U := (S.erase a).filter (fun b => ¬ R a b)
    have hu : U ⊆ S.erase a := Finset.filter_subset _ _
    obtain ⟨T, ht, hi, hcount⟩ := ih U (strict hu)
    have hta : a ∉ T := fun h => Finset.notMem_erase a S (hu (ht h))
    have hparts : S.card = U.card + N.card + 1 := by
      have h := Finset.card_filter_add_card_filter_not (s := S.erase a) (R a)
      have he := Finset.card_erase_of_mem ha
      change N.card + U.card = _ at h
      have hpos := Finset.card_pos.mpr hs
      omega
    have hsize : r * S.card ≤ r * U.card + r * (r+1) := by
      rw [hparts, show U.card + N.card + 1 = U.card + (N.card + 1) by omega, mul_add]
      gcongr
    have hcount' : r * U.card ≤ r * (r+1) * T.card + (E U).card := hcount
    have he := count hu
    refine ⟨insert a T, Finset.insert_subset_iff.mpr ⟨ha, fun _ hb => Finset.mem_of_mem_erase (hu (ht hb))⟩,
      ?_, ?_⟩
    · intro b hb c hc hbc
      rcases Finset.mem_insert.mp hb with rfl | hb <;> rcases Finset.mem_insert.mp hc with rfl | hc
      · omega
      · exact (Finset.mem_filter.mp (ht hc)).2
      · have := a_lt (hu (ht hb))
        omega
      · exact hi _ hb _ hc hbc
    · change r * S.card ≤ r * (r+1) * (insert a T).card + (E S).card
      rw [Finset.card_insert_of_notMem hta, mul_add, mul_one]
      omega
  · obtain ⟨T, ht, hi, hcount⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
    have he := count (U := S.erase a) (fun _ h => h)
    have hcount' : r * (S.erase a).card ≤ r * (r+1) * T.card + (E (S.erase a)).card := hcount
    have hs' : S.card = (S.erase a).card + 1 := by
      have := Finset.card_erase_of_mem ha
      have := Finset.card_pos.mpr hs
      omega
    refine ⟨T, ht.trans (Finset.erase_subset _ _), hi, ?_⟩
    change r * S.card ≤ r * (r+1) * T.card + (E S).card
    calc
      r * S.card = r * (S.erase a).card + r := by rw [hs', mul_add, mul_one]
      _ ≤ r * (r+1) * T.card + (E S).card := by omega

theorem thin {A B : Finset ℕ} {C k : ℕ} (sB : Sid B) (hB : B.card = k)
    (overlap : (diffs A ∩ diffs B).card ≤ C * k) (hC : 0 < C) :
    ∃ T ⊆ B, k ≤ 2 * (2 * C + 1) * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, a < b → b - a ∉ diffs A := by
  classical
  let E := (B ×ˢ B).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ∈ diffs A)
  have he : E.card ≤ C*k := by
    apply le_trans _ overlap
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1)
    · intro p hp
      obtain ⟨hm, hlt, hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hm
      exact Finset.mem_inter.mpr ⟨hd, diff_mem h₁ h₂ hlt⟩
    · intro p hp q hq eq
      obtain ⟨hm, hlt, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hn, hqt, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hm
      obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp hn
      exact Prod.ext (sB _ h₁ _ h₂ _ h₃ _ h₄ hlt hqt eq).1
        (sB _ h₁ _ h₂ _ h₃ _ h₄ hlt hqt eq).2
  obtain ⟨T, ht, hi, hcount⟩ := greedy (fun a b => b - a ∈ diffs A) (2*C) B
  change (2*C) * B.card ≤ (2*C) * (2*C+1) * T.card + E.card at hcount
  rw [hB] at hcount
  have bound : C * k ≤ C * (2 * (2 * C + 1) * T.card) := by
    calc
      C * k ≤ (2*C) * (2*C+1) * T.card := by
        rw [mul_assoc, two_mul] at hcount
        omega
      _ = _ := by ring
  exact ⟨T, ht, le_of_mul_le_mul_left bound hC, hi⟩

def quota (j : ℕ) : ℕ := 2 ^ j / (j+1)

theorem le_quota {j : ℕ} (hj : 5 ≤ j) : j ≤ quota j := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    have h : (n+1)*(n+2) ≤ (n*(n+1))*2 := by
      have h' : n+2 ≤ n*2 := by omega
      calc
        (n+1)*(n+2) ≤ (n+1)*(n*2) := Nat.mul_le_mul_left _ h'
        _ = _ := by ring
    exact h.trans (Nat.mul_le_mul_right 2 ih)

theorem quota_step {j : ℕ} (hj : 5 ≤ j) :
    quota j + quota j / 4 ≤ quota (j+1) := by
  have hq : quota j * (j+1) ≤ 2^j := Nat.div_mul_le_self _ _
  have hd := Nat.div_mul_le_self (quota j) 4
  have h₁ : 4 * (quota j + quota j / 4) ≤ 5 * quota j := by omega
  have h₂ : 5*(j+2) ≤ 8*(j+1) := by omega
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (4 : ℕ))
  calc
    4 * ((quota j + quota j / 4) * (j+1+1)) ≤ (5 * quota j) * (j+2) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ h₁
    _ = quota j * (5 * (j+2)) := by ring
    _ ≤ quota j * (8 * (j+1)) := Nat.mul_le_mul_left _ h₂
    _ = 8 * (quota j * (j+1)) := by ring
    _ ≤ 8 * 2^j := Nat.mul_le_mul_left _ hq
    _ = 4 * 2^(j+1) := by rw [pow_succ]; ring

theorem allowance (A : Finset ℕ) {k : ℕ} (hA : 8*A.card ≤ k) :
    8 * (∑ t ∈ diffs A, (k^2/4 - t)) ≤ (k^2/4)^2 := by
  let H := k^2/4
  have hd : (diffs A).card ≤ A.card^2 := by
    unfold diffs
    calc
      _ ≤ ((A ×ˢ A).filter (fun p => p.1 < p.2)).card := Finset.card_image_le
      _ ≤ (A ×ˢ A).card := Finset.card_filter_le _ _
      _ = _ := by simp [pow_two]
  have hs : 8 * A.card^2 ≤ H := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have h := Nat.mul_le_mul hA hA
    nlinarith
  have hsum : (∑ t ∈ diffs A, (H-t)) ≤ (diffs A).card * H := by
    calc
      _ ≤ ∑ _t ∈ diffs A, H := Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
      _ = _ := by simp
  calc
    _ ≤ 8 * ((diffs A).card * H) := Nat.mul_le_mul_left _ hsum
    _ ≤ 8 * (A.card^2 * H) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
    _ = (8 * A.card^2) * H := by ring
    _ ≤ H^2 := by simpa [pow_two] using Nat.mul_le_mul_right H hs

theorem div_bound {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    n ≤ 2 * (d * (n / d)) := by
  have hp : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have h := Nat.lt_mul_div_succ n hd
  have hm : d ≤ d * (n / d) := by simpa using Nat.mul_le_mul_left d hp
  rw [mul_add, mul_one] at h
  omega

end SidonPrefixAux

theorem Conjectures.Erdos.SidonExtensionImpliesLogarithmicPrefixDensity : (by
  classical
  exact
    let sid := fun S : Finset ℕ =>
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → c < d →
        b - a = d - c → a = c ∧ b = d
    let D := fun S : Finset ℕ =>
      (S ×ˢ S).filter (fun p => p.1 < p.2) |>.image (fun p => p.2 - p.1)
    (∃ C j₀ : ℕ, 0 < C ∧ ∀ j : ℕ, j₀ ≤ j →
      let L := 4 ^ j
      let k := 2 ^ j / (j + 1)
      let H := k ^ 2 / 4
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 L → sid A → A.card ≤ k →
      8 * (∑ t ∈ D A, (H - t)) ≤ H ^ 2 →
      ∃ B : Finset ℕ, B ⊆ Finset.Ioc (3 * L) (4 * L) ∧ sid B ∧
        B.card = k ∧ (D A ∩ D B).card ≤ C * k) →
    ∃ A : Set ℕ, A.Infinite ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a < b → c < d →
        b - a = d - c → a = c ∧ b = d) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
        c * Real.sqrt x ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) * Real.log x) := by
  classical
  intro sid D extension
  change (∃ C j₀ : ℕ, 0 < C ∧ ∀ j : ℕ, j₀ ≤ j →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (4^j) → SidonPrefixAux.Sid A →
        A.card ≤ SidonPrefixAux.quota j →
        8 * (∑ t ∈ SidonPrefixAux.diffs A, (SidonPrefixAux.quota j ^ 2 / 4 - t))
          ≤ (SidonPrefixAux.quota j ^ 2 / 4)^2 →
        ∃ B : Finset ℕ, B ⊆ Finset.Ioc (3 * 4^j) (4 * 4^j) ∧ SidonPrefixAux.Sid B ∧
          B.card = SidonPrefixAux.quota j ∧
          (SidonPrefixAux.diffs A ∩ SidonPrefixAux.diffs B).card ≤ C * SidonPrefixAux.quota j)
    at extension
  obtain ⟨C, j₀, hC, extension⟩ := extension
  let Q := 32 * (2 * C + 1)
  let J := max j₀ (2 * Q)
  have hQ : 32 ≤ Q := by dsimp [Q]; omega
  have enough {j : ℕ} (hj : J ≤ j) : 5 ≤ j ∧ 8 ≤ SidonPrefixAux.quota j ∧
      2*Q ≤ SidonPrefixAux.quota j := by
    have hJ : 2*Q ≤ J := le_max_right _ _
    have hlarge : 5 ≤ j := by omega
    have h := SidonPrefixAux.le_quota hlarge
    omega
  let Inv := fun j (A : Finset ℕ) =>
    A ⊆ Finset.Icc 1 (4^j) ∧ SidonPrefixAux.Sid A ∧ 8*A.card ≤ SidonPrefixAux.quota j
  have step (j : ℕ) (hj : J ≤ j) (A : Finset ℕ) (hA : Inv j A) :
      ∃ U : Finset ℕ, Inv (j+1) U ∧ A ⊆ U ∧ SidonPrefixAux.quota j / Q ≤ U.card := by
    obtain ⟨hi, hs, hc⟩ := hA
    obtain ⟨hj5, _, _⟩ := enough hj
    have hj₀ : j₀ ≤ j := (le_max_left _ _).trans hj
    obtain ⟨B, hb, sb, cb, ov⟩ := extension j hj₀ A hi hs (by omega)
      (SidonPrefixAux.allowance A hc)
    obtain ⟨T, ht, ct, avoid⟩ := SidonPrefixAux.thin sb cb ov hC
    have hchoose : SidonPrefixAux.quota j / Q ≤ T.card := by
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      have hm : 2 * (2*C+1) * T.card ≤ Q * T.card := by
        apply Nat.mul_le_mul_right
        dsimp [Q]
        omega
      rw [Nat.succ_mul, mul_comm T.card Q]
      omega
    obtain ⟨V, hv, cv⟩ := Finset.exists_subset_card_eq hchoose
    have hvb := hv.trans ht
    have boundV : ∀ v ∈ V, v ∈ Finset.Ioc (3 * 4^j) (4 * 4^j) := fun _ h => hb (hvb h)
    have sV : SidonPrefixAux.Sid V := fun a ha b hb' c hc' d hd =>
      sb a (hvb ha) b (hvb hb') c (hvb hc') d (hvb hd)
    have sU := SidonPrefixAux.join hi boundV hs sV (fun a ha b hb' => avoid a (hv ha) b (hv hb'))
    refine ⟨A ∪ V, ⟨?_, sU, ?_⟩, Finset.subset_union_left, ?_⟩
    · intro a ha
      rw [Finset.mem_Icc, pow_succ, mul_comm _ 4]
      rcases Finset.mem_union.mp ha with ha | ha
      · have := Finset.mem_Icc.mp (hi ha)
        omega
      · have := Finset.mem_Ioc.mp (boundV a ha)
        omega
    · have hcard := Finset.card_union_le (s := A) (t := V)
      have hnext := SidonPrefixAux.quota_step hj5
      have hsmall : 8 * V.card ≤ SidonPrefixAux.quota j / 4 := by
        apply (Nat.le_div_iff_mul_le (by decide)).mpr
        have h := Nat.div_mul_le_self (SidonPrefixAux.quota j) Q
        rw [← cv] at h
        have hm := Nat.mul_le_mul_left V.card hQ
        nlinarith
      omega
    · rw [← cv]
      exact Finset.card_le_card Finset.subset_union_right
  have init : Inv J ∅ := ⟨Finset.empty_subset _, by simp [SidonPrefixAux.Sid], by simp⟩
  let next (n : ℕ) (A : {A : Finset ℕ // Inv (J+n) A}) :=
    step (J+n) (by omega) A.1 A.2
  let stage : (n : ℕ) → {A : Finset ℕ // Inv (J+n) A} :=
    Nat.rec ⟨∅, init⟩ (fun n A => ⟨(next n A).choose, (next n A).choose_spec.1⟩)
  let F : ℕ → Finset ℕ := fun n => (stage n).1
  have hF (n : ℕ) : Inv (J+n) (F n) := (stage n).2
  have mono : Monotone F := monotone_nat_of_le_succ fun n =>
    (next n (stage n)).choose_spec.2.1
  have full (n : ℕ) : SidonPrefixAux.quota (J+n) / Q ≤ (F (n+1)).card :=
    (next n (stage n)).choose_spec.2.2
  let S : Set ℕ := ⋃ n, (F n : Set ℕ)
  have incl (n : ℕ) : (F n : Set ℕ) ⊆ S := Set.subset_iUnion (fun i => (F i : Set ℕ)) n
  have large (n : ℕ) : J+n ≤ SidonPrefixAux.quota (J+n) :=
    SidonPrefixAux.le_quota (enough (j := J+n) (by omega)).1
  have infinite : S.Infinite := by
    intro finite
    let n := Q * (S.ncard + 1)
    have hm : S.ncard + 1 ≤ SidonPrefixAux.quota (J+n) / Q := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      refine le_trans ?_ (large n)
      dsimp [n]
      rw [mul_comm (S.ncard + 1) Q]
      omega
    have card := Set.ncard_le_ncard (incl (n+1)) finite
    rw [Set.ncard_coe_finset] at card
    have := full n
    omega
  refine ⟨S, infinite, ?_, ?_⟩
  · intro a ha b hb c hc d hd hab hcd eq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hc
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hd
    let n := max (max i j) (max k l)
    apply (hF n).2.1 a (mono (by dsimp [n]; omega) hi)
      b (mono (by dsimp [n]; omega) hj) c (mono (by dsimp [n]; omega) hk)
      d (mono (by dsimp [n]; omega) hl) hab hcd eq
  · have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hQr : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
    refine ⟨Real.log 4 / (16 * Q), div_pos hlog (by positivity), 4^(J+1), ?_⟩
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx
    let j := Nat.log 4 x - 1
    have hlogJ := Nat.le_log_of_pow_le (by decide : 1 < (4 : ℕ)) hx
    have hj : J ≤ j := by dsimp [j]; omega
    have hindex : j+1 = Nat.log 4 x := by dsimp [j]; omega
    have hlow : 4^(j+1) ≤ x := by rw [hindex]; exact Nat.pow_log_le_self _ (by omega)
    have hupp : x < 4^(j+2) := by
      rw [show j+2 = (Nat.log 4 x).succ by omega]
      exact Nat.lt_pow_succ_log_self (by decide) _
    let n := j-J
    have hn : J+n = j := by dsimp [n]; omega
    have hprefix : (F (n+1) : Set ℕ) ⊆ S ∩ Set.Icc 1 x := by
      intro a ha
      have hh := Finset.mem_Icc.mp ((hF (n+1)).1 ha)
      have hj' : J+(n+1) = j+1 := by omega
      rw [hj'] at hh
      exact ⟨incl (n+1) ha, hh.1, hh.2.trans hlow⟩
    have hcard := Set.ncard_le_ncard hprefix ((Set.finite_Icc 1 x).subset Set.inter_subset_right)
    rw [Set.ncard_coe_finset] at hcard
    have hfull := full n
    rw [hn] at hfull
    let m := SidonPrefixAux.quota j / Q
    have hmr : (m : ℝ) ≤ ((S ∩ Set.Icc 1 x).ncard : ℝ) := by
      exact_mod_cast hfull.trans hcard
    have hq := (enough hj).2.2
    have hf₁ : 2^j ≤ 2*((j+1)*SidonPrefixAux.quota j) := by
      apply SidonPrefixAux.div_bound (by omega)
      have h := (Nat.le_div_iff_mul_le (show 0 < j+1 by omega)).mp
        (show 1 ≤ SidonPrefixAux.quota j by omega)
      simpa using h
    have hf₂ : SidonPrefixAux.quota j ≤ 2*(Q*m) :=
      SidonPrefixAux.div_bound (by omega) (by omega)
    have hpow : (2 : ℝ)^j ≤ 4 * (Q : ℝ) * m * ((j : ℝ)+1) := by
      have hh := Nat.mul_le_mul_left (j+1) hf₂
      have hh' := Nat.mul_le_mul_left 2 hh
      have hh'' := hf₁.trans hh'
      have hr : (2 : ℝ)^j ≤ 2 * (((j : ℝ)+1) * (2 * ((Q : ℝ)*m))) := by
        exact_mod_cast hh''
      convert hr using 1
      ring
    have hsqrt : Real.sqrt x ≤ 4 * (2 : ℝ)^j := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have hu : (x : ℝ) ≤ (4 : ℝ)^(j+2) := by exact_mod_cast hupp.le
      convert hu using 1
      rw [pow_add, show (4 : ℝ)^j = ((2 : ℝ)^j)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring
    have hlogx : ((j : ℝ)+1) * Real.log 4 ≤ Real.log x := by
      have hh : (4 : ℝ)^(j+1) ≤ (x : ℝ) := by exact_mod_cast hlow
      have hu := Real.log_le_log (by positivity) hh
      simpa [Real.log_pow, Nat.cast_add] using hu
    have hlognn : 0 ≤ Real.log x := le_trans (by positivity) hlogx
    calc
      _ ≤ (Real.log 4 / (16 * Q)) * (4 * (2 : ℝ)^j) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ ≤ (Real.log 4 / (16 * Q)) * (4 * (4 * Q * m * ((j : ℝ)+1))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
      _ = (m : ℝ) * (((j : ℝ)+1) * Real.log 4) := by
        field_simp
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlogx (by positivity)).trans
        (mul_le_mul_of_nonneg_right hmr hlognn)
