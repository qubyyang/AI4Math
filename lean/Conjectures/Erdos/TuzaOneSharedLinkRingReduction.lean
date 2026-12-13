import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Abel

private lemma exists_rep_subset {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty α]
    (A : Finset α) (f : α → β) :
    ∃ R ⊆ A, R.card = (A.image f).card ∧ Set.InjOn f (R : Set α) := by
  classical
  let g : β → α := fun b =>
    if h : ∃ a ∈ A, f a = b then Classical.choose h else Classical.arbitrary α
  have hg_mem : ∀ b ∈ A.image f, g b ∈ A ∧ f (g b) = b := by
    intro b hb
    have hex : ∃ a ∈ A, f a = b := Finset.mem_image.mp hb
    dsimp only [g]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  refine ⟨(A.image f).image g, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    exact (hg_mem b hb).1
  · refine Finset.card_image_of_injOn ?_
    intro b₁ hb₁ b₂ hb₂ heq
    rw [← (hg_mem b₁ hb₁).2, ← (hg_mem b₂ hb₂).2, heq]
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases Finset.mem_image.mp hx₁ with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨b₂, hb₂, rfl⟩
    rw [(hg_mem b₁ hb₁).2, (hg_mem b₂ hb₂).2] at heq
    rw [heq]

private lemma fin_sub_add_one_val {n : ℕ} {v₀ x : Fin (n + 3)}
    (_hx : x ≠ v₀) (hx1 : x + 1 ≠ v₀) :
    ((x + 1) - v₀).val = (x - v₀).val + 1 := by
  have h1 : (x + 1) - v₀ = (x - v₀) + 1 := by abel
  rw [h1]
  have hne : (x - v₀).val ≠ n + 2 := by
    intro heq
    apply hx1
    have hsum : (x - v₀) + 1 = 0 := by
      ext
      rw [Fin.val_add, Fin.val_one, Fin.val_zero, heq]
      exact Nat.mod_self (n + 3)
    calc x + 1 = ((x - v₀) + 1) + v₀ := by abel
      _ = v₀ := by rw [hsum, zero_add]
  have hlt : (x - v₀).val < n + 3 := (x - v₀).isLt
  rw [Fin.val_add, Fin.val_one]
  exact Nat.mod_eq_of_lt (by omega)

private lemma bipartite_indep_on_path {n : ℕ} (v₀ : Fin (n + 3)) (R : Finset (Fin (n + 3)))
    (hv₀ : v₀ ∉ R) :
    ∃ I ⊆ R, R.card ≤ 2 * I.card ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → j ≠ i + 1 ∧ i ≠ j + 1 := by
  set R₀ := R.filter (fun x => (x - v₀).val % 2 = 0)
  set R₁ := R.filter (fun x => (x - v₀).val % 2 = 1)
  have hpart : R₀.card + R₁.card = R.card := by
    have hdisj : Disjoint R₀ R₁ := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      rw [Finset.mem_filter] at hx0 hx1
      omega
    have hunion : R₀ ∪ R₁ = R := by
      ext x
      simp only [R₀, R₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hm : (x - v₀).val % 2 = 0
        · exact Or.inl ⟨h, hm⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hstep : ∀ (r : ℕ), ∀ i ∈ R.filter (fun x => (x - v₀).val % 2 = r),
      ∀ j ∈ R.filter (fun x => (x - v₀).val % 2 = r), i ≠ j → j ≠ i + 1 ∧ i ≠ j + 1 := by
    intro r i hi j hj _
    rw [Finset.mem_filter] at hi hj
    constructor
    · rintro rfl
      have hval := fin_sub_add_one_val (v₀ := v₀) (x := i)
        (fun h => hv₀ (by rw [← h]; exact hi.1))
        (fun h => hv₀ (by rw [← h]; exact hj.1))
      omega
    · rintro rfl
      have hval := fin_sub_add_one_val (v₀ := v₀) (x := j)
        (fun h => hv₀ (by rw [← h]; exact hj.1))
        (fun h => hv₀ (by rw [← h]; exact hi.1))
      omega
  by_cases hcmp : R₁.card ≤ R₀.card
  · exact ⟨R₀, Finset.filter_subset _ R, by omega, hstep 0⟩
  · exact ⟨R₁, Finset.filter_subset _ R, by omega, hstep 1⟩

theorem Conjectures.Erdos.TuzaOneSharedLinkRingReduction : (by
  classical
  exact ∀ (m n : ℕ) (H : Finset (Finset (Fin m)))
    (link label : Fin (n + 3) → Fin m),
    let T := fun i : Fin (n + 3) => ({link i, link (i + 1), label i} : Finset (Fin m))
    Function.Injective link →
    (∀ i j, label i ≠ link j) →
    (∀ i, T i ∈ H) →
    (∀ i S, i + 1 ≠ 0 → S ∈ H → link (i + 1) ∈ S → S = T i ∨ S = T (i + 1)) →
    ∃ (P : Finset (Finset (Fin m))) (F : Finset (Fin m)),
      P.Nonempty ∧ F.Nonempty ∧
      P ⊆ Finset.univ.image T ∧ F ⊆ Finset.univ.biUnion T ∧
      F.card ≤ 2 * P.card ∧
      (∀ S ∈ P, ∀ U ∈ P, S ≠ U → Disjoint S U) ∧
      (∀ i, (T i ∩ F).Nonempty) ∧
      (∀ S ∈ H, (∃ U ∈ P, (S ∩ U).Nonempty) → (S ∩ F).Nonempty)) := by
  classical
  intro m n H link label T hlink hdisj hTH hpriv
  have hT_inj : Function.Injective T := by
    intro i j hij
    have hi1 : link i ∈ T j := by rw [← hij]; simp [T]
    have hi2 : link (i + 1) ∈ T j := by rw [← hij]; simp [T]
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi1 hi2
    rcases hi1 with h1 | h1 | h1
    · exact hlink h1
    · rcases hi2 with h2 | h2 | h2
      · have heq1 : i = j + 1 := hlink h1
        have heq2 : i + 1 = j := hlink h2
        have h2zero : (2 : Fin (n + 3)) = 0 := by
          have : i + 2 = i := by
            calc i + 2 = (i + 1) + 1 := by abel
              _ = j + 1 := by rw [heq2]
              _ = i := heq1.symm
          calc (2 : Fin (n + 3)) = (i + 2) - i := by abel
            _ = i - i := by rw [this]
            _ = 0 := sub_self i
        have hval := congrArg Fin.val h2zero
        simp only [Fin.val_zero] at hval
        have h2val : (2 : Fin (n + 3)).val = 2 := by
          change 2 % (n + 3) = 2
          exact Nat.mod_eq_of_lt (by omega)
        omega
      · have : i + 1 = j + 1 := hlink h2
        exact add_right_cancel this
      · exact absurd h2.symm (hdisj j (i + 1))
    · exact absurd h1.symm (hdisj j i)
  have hpack : ∀ (I : Finset (Fin (n + 3))) (F : Finset (Fin m)),
      I.Nonempty →
      F ⊆ Finset.univ.biUnion T →
      F.card ≤ 2 * I.card →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → j ≠ i + 1 ∧ i ≠ j + 1 ∧ label i ≠ label j) →
      (∀ k : Fin (n + 3), (T k ∩ F).Nonempty) →
      (∀ i ∈ I, label i ∈ F) →
      ((0 ∈ I ∨ (-1 : Fin (n + 3)) ∈ I) → link 0 ∈ F) →
      ∃ (P : Finset (Finset (Fin m))) (F' : Finset (Fin m)),
        P.Nonempty ∧ F'.Nonempty ∧
        P ⊆ Finset.univ.image T ∧ F' ⊆ Finset.univ.biUnion T ∧
        F'.card ≤ 2 * P.card ∧
        (∀ S ∈ P, ∀ U ∈ P, S ≠ U → Disjoint S U) ∧
        (∀ i, (T i ∩ F').Nonempty) ∧
        (∀ S ∈ H, (∃ U ∈ P, (S ∩ U).Nonempty) → (S ∩ F').Nonempty) := by
    intro I F hIne hFsub hFcard hindep hhit hlabF h0F
    refine ⟨I.image T, F, hIne.image T, ?_, Finset.image_subset_image (Finset.subset_univ I),
      hFsub, ?_, ?_, hhit, ?_⟩
    · obtain ⟨x, hx⟩ := hhit 0
      exact ⟨x, (Finset.mem_inter.mp hx).2⟩
    · rw [Finset.card_image_of_injective I hT_inj]
      exact hFcard
    · intro S hS U hU hSU
      rcases Finset.mem_image.mp hS with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hU with ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun h => hSU (h ▸ rfl)
      obtain ⟨h1, h2, h3⟩ := hindep i hi j hj hij
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
      · exact hij (hlink h)
      · exact h2 (hlink h)
      · exact hdisj j i h.symm
      · exact h1 (hlink h.symm)
      · exact hij (add_right_cancel (hlink h))
      · exact hdisj j (i + 1) h.symm
      · exact hdisj i j h
      · exact hdisj i (j + 1) h
      · exact h3 h
    · intro S hSH ⟨U, hUP, ⟨x, hx⟩⟩
      rcases Finset.mem_image.mp hUP with ⟨i, hi, rfl⟩
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxT⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with rfl | rfl | rfl
      · by_cases hi0 : i = 0
        · subst hi0
          exact ⟨link 0, Finset.mem_inter.mpr ⟨hxS, h0F (Or.inl hi)⟩⟩
        · have hi_eq : (i - 1) + 1 = i := sub_add_cancel i 1
          have hpriv' := hpriv (i - 1) S (by rw [hi_eq]; exact hi0) hSH (by rw [hi_eq]; exact hxS)
          rcases hpriv' with rfl | rfl
          · exact hhit (i - 1)
          · exact hhit ((i - 1) + 1)
      · by_cases hi1 : i + 1 = 0
        · have him1 : i = -1 := by
            calc i = (i + 1) - 1 := by abel
              _ = -1 := by rw [hi1, zero_sub]
          rw [hi1] at hxS
          exact ⟨link 0, Finset.mem_inter.mpr ⟨hxS, h0F (Or.inr (him1 ▸ hi))⟩⟩
        · rcases hpriv i S hi1 hSH hxS with rfl | rfl
          · exact hhit i
          · exact hhit (i + 1)
      · exact ⟨label i, Finset.mem_inter.mpr ⟨hxS, hlabF i hi⟩⟩
  have hlink_mem_biUnion : ∀ k : Fin (n + 3), link k ∈ Finset.univ.biUnion T := fun k =>
    Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp [T]⟩
  have hlabel_mem_biUnion : ∀ k : Fin (n + 3), label k ∈ Finset.univ.biUnion T := fun k =>
    Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp [T]⟩
  set L : Finset (Fin m) := Finset.univ.image label
  have hL_sub : L ⊆ Finset.univ.biUnion T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact hlabel_mem_biUnion k
  have hL_le : L.card ≤ n + 3 := by
    calc L.card ≤ (Finset.univ : Finset (Fin (n + 3))).card := Finset.card_image_le
      _ = n + 3 := Fintype.card_fin (n + 3)
  by_cases hfull : L.card = n + 3
  · have hlab_inj : Function.Injective label := by
      have hcard_eq : (Finset.univ.image label).card = (Finset.univ : Finset (Fin (n + 3))).card := by
        rw [Finset.card_univ, Fintype.card_fin]; exact hfull
      exact fun i j hij => Finset.injOn_of_card_image_eq hcard_eq (Finset.mem_univ i) (Finset.mem_univ j) hij
    by_cases hodd : (n + 3) % 2 = 1
    · set I := (Finset.univ : Finset (Fin (n + 3))).filter (fun i => i.val % 2 = 1)
      set F := I.image label ∪ ((Finset.univ : Finset (Fin (n + 3))).filter (fun i => i.val % 2 = 0 ∧ i.val < n + 2)).image link
      have hI_card : I.card = (n + 2) / 2 := by
        have hbij : I.card = ((Finset.range (n + 3)).filter (fun k => k % 2 = 1)).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi ⊢
            exact ⟨Finset.mem_range.mpr i.isLt, hi.2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro k hk
            rw [Finset.mem_filter, Finset.mem_range] at hk
            exact ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, rfl⟩
        rw [hbij]
        have hcnt : ∀ t : ℕ, ((Finset.range (2 * t + 1)).filter (fun k => k % 2 = 1)).card = t := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega,
              Finset.range_add_one, Finset.filter_insert, Finset.range_add_one, Finset.filter_insert]
            have h1 : (2 * t + 1) % 2 = 1 := by omega
            have h2 : ¬ ((2 * t + 1 + 1) % 2 = 1) := by omega
            simp only [h1, h2, ↓reduceIte]
            rw [Finset.card_insert_of_notMem (by simp)]
            omega
        have := hcnt ((n + 2) / 2)
        have heq : 2 * ((n + 2) / 2) + 1 = n + 3 := by omega
        rw [heq] at this
        exact this
      have hE_card : ((Finset.univ : Finset (Fin (n + 3))).filter (fun i => i.val % 2 = 0 ∧ i.val < n + 2)).card = (n + 2) / 2 := by
        have hbij : ((Finset.univ : Finset (Fin (n + 3))).filter (fun i => i.val % 2 = 0 ∧ i.val < n + 2)).card =
            ((Finset.range (n + 2)).filter (fun k => k % 2 = 0)).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi ⊢
            exact ⟨Finset.mem_range.mpr hi.2.2, hi.2.1⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro k hk
            rw [Finset.mem_filter, Finset.mem_range] at hk
            exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2, hk.1⟩, rfl⟩
        rw [hbij]
        have hcnt : ∀ t : ℕ, ((Finset.range (2 * t)).filter (fun k => k % 2 = 0)).card = t := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega,
              Finset.range_add_one, Finset.filter_insert, Finset.range_add_one, Finset.filter_insert]
            have h1 : (2 * t) % 2 = 0 := by omega
            have h2 : ¬ ((2 * t + 1) % 2 = 0) := by omega
            simp only [h1, h2, ↓reduceIte]
            rw [Finset.card_insert_of_notMem (by simp)]
            omega
        have := hcnt ((n + 2) / 2)
        have heq : 2 * ((n + 2) / 2) = n + 2 := by omega
        rw [heq] at this
        exact this
      apply hpack I F
      · exact Finset.card_pos.mp (by rw [hI_card]; omega)
      · refine Finset.union_subset ?_ ?_
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hlabel_mem_biUnion k
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hlink_mem_biUnion k
      · calc F.card ≤ (I.image label).card +
            (((Finset.univ : Finset (Fin (n + 3))).filter (fun i => i.val % 2 = 0 ∧ i.val < n + 2)).image link).card :=
              Finset.card_union_le _ _
          _ ≤ I.card + ((Finset.univ : Finset (Fin (n + 3))).filter (fun i => i.val % 2 = 0 ∧ i.val < n + 2)).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * I.card := by rw [hI_card, hE_card]; omega
      · intro i hi j hj hij
        rw [Finset.mem_filter] at hi hj
        refine ⟨?_, ?_, fun h => hij (hlab_inj h)⟩
        · rintro rfl
          have hlt : i.val < n + 2 := by omega
          have hval : (i + 1).val = i.val + 1 := by
            rw [Fin.val_add, Fin.val_one]; exact Nat.mod_eq_of_lt (by omega)
          omega
        · rintro rfl
          have hlt : j.val < n + 2 := by omega
          have hval : (j + 1).val = j.val + 1 := by
            rw [Fin.val_add, Fin.val_one]; exact Nat.mod_eq_of_lt (by omega)
          omega
      · intro k
        by_cases hk : k.val % 2 = 1
        · exact ⟨label k, Finset.mem_inter.mpr ⟨by simp [T],
            Finset.mem_union_left _ (Finset.mem_image_of_mem label (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))⟩⟩
        · by_cases hkmax : k.val = n + 2
          · have hk1 : k + 1 = 0 := by
              ext; rw [Fin.val_add, Fin.val_one, Fin.val_zero, hkmax]; exact Nat.mod_self (n + 3)
            refine ⟨link 0, Finset.mem_inter.mpr ⟨by rw [← hk1]; simp [T],
              Finset.mem_union_right _ (Finset.mem_image_of_mem link ?_)⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp, by rw [Fin.val_zero]; omega⟩
          · refine ⟨link k, Finset.mem_inter.mpr ⟨by simp [T],
              Finset.mem_union_right _ (Finset.mem_image_of_mem link ?_)⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega, by have := k.isLt; omega⟩
      · intro i hi
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem label hi)
      · intro h0or
        rcases h0or with h0 | hm1
        · rw [Finset.mem_filter] at h0; simp at h0
        · rw [Finset.mem_filter] at hm1
          have hm1_val : (-1 : Fin (n + 3)).val = n + 2 := by
            have h1 : (-1 : Fin (n + 3)) + 1 = 0 := neg_add_cancel 1
            have hval := congrArg Fin.val h1
            rw [Fin.val_add, Fin.val_one, Fin.val_zero] at hval
            have hlt := (-1 : Fin (n + 3)).isLt
            by_contra hne
            have hmod : ((-1 : Fin (n + 3)).val + 1) % (n + 3) = (-1 : Fin (n + 3)).val + 1 :=
              Nat.mod_eq_of_lt (by omega)
            omega
          rw [hm1_val] at hm1
          omega
    · -- N even
      set I := (Finset.univ : Finset (Fin (n + 3))).filter (fun i => i.val % 2 = 0)
      set F := I.image label ∪ I.image link
      have hI_ne : I.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩⟩
      apply hpack I F hI_ne
      · refine Finset.union_subset ?_ ?_
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hlabel_mem_biUnion k
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hlink_mem_biUnion k
      · calc F.card ≤ (I.image label).card + (I.image link).card := Finset.card_union_le _ _
          _ ≤ I.card + I.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * I.card := by omega
      · intro i hi j hj hij
        rw [Finset.mem_filter] at hi hj
        refine ⟨?_, ?_, fun h => hij (hlab_inj h)⟩
        · rintro rfl
          have hlt : i.val < n + 2 := by omega
          have hval : (i + 1).val = i.val + 1 := by
            rw [Fin.val_add, Fin.val_one]; exact Nat.mod_eq_of_lt (by omega)
          omega
        · rintro rfl
          have hlt : j.val < n + 2 := by omega
          have hval : (j + 1).val = j.val + 1 := by
            rw [Fin.val_add, Fin.val_one]; exact Nat.mod_eq_of_lt (by omega)
          omega
      · intro k
        by_cases hk : k.val % 2 = 0
        · exact ⟨label k, Finset.mem_inter.mpr ⟨by simp [T],
            Finset.mem_union_left _ (Finset.mem_image_of_mem label (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))⟩⟩
        · refine ⟨link (k + 1), Finset.mem_inter.mpr ⟨by simp [T],
            Finset.mem_union_right _ (Finset.mem_image_of_mem link ?_)⟩⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_cases hkmax : k.val = n + 2
          · have h1 : k + 1 = 0 := by
              ext; rw [Fin.val_add, Fin.val_one, Fin.val_zero, hkmax]; exact Nat.mod_self (n + 3)
            rw [h1]; simp
          · have h1 : (k + 1).val = k.val + 1 := by
              rw [Fin.val_add, Fin.val_one]; exact Nat.mod_eq_of_lt (by omega)
            omega
      · intro i hi
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem label hi)
      · intro _
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem link
          (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩))
  · -- r < n + 3
    have hL_lt : L.card < n + 3 := lt_of_le_of_ne hL_le hfull
    have hL_pos : 0 < L.card := Finset.card_pos.mpr ⟨label 0, Finset.mem_image_of_mem label (Finset.mem_univ 0)⟩
    by_cases hrodd : L.card % 2 = 1
    · obtain ⟨R, _, hRcard, hRinj⟩ := exists_rep_subset (Finset.univ : Finset (Fin (n + 3))) label
      change R.card = L.card at hRcard
      have hv₀_ex : ∃ v₀ : Fin (n + 3), v₀ ∉ R := by
        by_contra hall
        push Not at hall
        have hReq : R = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [hReq, Finset.card_univ, Fintype.card_fin] at hRcard
        omega
      obtain ⟨v₀, hv₀⟩ := hv₀_ex
      obtain ⟨I, hIR, hIcard, hIindep⟩ := bipartite_indep_on_path v₀ R hv₀
      set F := insert (link 0) L
      apply hpack I F
      · exact Finset.card_pos.mp (by omega)
      · exact Finset.insert_subset (hlink_mem_biUnion 0) hL_sub
      · calc F.card ≤ L.card + 1 := Finset.card_insert_le (link 0) L
          _ ≤ 2 * I.card := by omega
      · intro i hi j hj hij
        obtain ⟨h1, h2⟩ := hIindep i hi j hj hij
        exact ⟨h1, h2, fun h => hij (hRinj (hIR hi) (hIR hj) h)⟩
      · intro k
        exact ⟨label k, Finset.mem_inter.mpr ⟨by simp [T],
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem label (Finset.mem_univ k))⟩⟩
      · intro i _
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem label (Finset.mem_univ i))
      · intro _
        exact Finset.mem_insert_self (link 0) L
    · -- L.card even, L.card < n + 3
      set mid : Finset (Fin (n + 3)) := (Finset.univ.erase (0 : Fin (n + 3))).erase (-1 : Fin (n + 3))
      set Lmid : Finset (Fin m) := mid.image label
      by_cases hmid : L.card - 1 ≤ Lmid.card
      · obtain ⟨R, hRmid, hRcard, hRinj⟩ := exists_rep_subset mid label
        change R.card = Lmid.card at hRcard
        have h0notR : (0 : Fin (n + 3)) ∉ R := fun h => by
          have := hRmid h
          simp [mid] at this
        have hm1notR : (-1 : Fin (n + 3)) ∉ R := fun h => by
          have := hRmid h
          simp [mid] at this
        obtain ⟨I, hIR, hIcard, hIindep⟩ := bipartite_indep_on_path (0 : Fin (n + 3)) R h0notR
        apply hpack I L
        · exact Finset.card_pos.mp (by omega)
        · exact hL_sub
        · omega
        · intro i hi j hj hij
          obtain ⟨h1, h2⟩ := hIindep i hi j hj hij
          exact ⟨h1, h2, fun h => hij (hRinj (hIR hi) (hIR hj) h)⟩
        · intro k
          exact ⟨label k, Finset.mem_inter.mpr ⟨by simp [T], Finset.mem_image_of_mem label (Finset.mem_univ k)⟩⟩
        · intro i _
          exact Finset.mem_image_of_mem label (Finset.mem_univ i)
        · intro h0or
          rcases h0or with h0 | hm1
          · exact absurd (hIR h0) h0notR
          · exact absurd (hIR hm1) hm1notR
      · -- Lmid.card ≤ L.card - 2, so both label 0 and label (-1) are unique
        have huniq_m1 : ∀ k : Fin (n + 3), k ≠ -1 → label k ≠ label (-1) := by
          have hsub : L ⊆ insert (label 0) (insert (label (-1)) Lmid) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
            by_cases hk0 : k = 0
            · subst hk0; exact Finset.mem_insert_self _ _
            · by_cases hkm1 : k = -1
              · subst hkm1; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem label (Finset.mem_erase.mpr ⟨hkm1, Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩⟩)))
          have hnot_m1_mid : label (-1) ∉ Lmid := by
            intro hmem
            have hsub' : L ⊆ insert (label 0) Lmid := by
              intro x hx
              rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
              · exact Finset.mem_insert_self _ _
              · rcases Finset.mem_insert.mp hx' with rfl | hx''
                · exact Finset.mem_insert_of_mem hmem
                · exact Finset.mem_insert_of_mem hx''
            have := le_trans (Finset.card_le_card hsub') (Finset.card_insert_le _ _)
            omega
          have hne_0_m1 : label 0 ≠ label (-1) := by
            intro heq
            have hsub' : L ⊆ insert (label (-1)) Lmid := by
              intro x hx
              rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
              · rw [heq]; exact Finset.mem_insert_self _ _
              · exact hx'
            have := le_trans (Finset.card_le_card hsub') (Finset.card_insert_le _ _)
            omega
          intro k hk hlab
          by_cases hk0 : k = 0
          · subst hk0; exact hne_0_m1 hlab
          · apply hnot_m1_mid
            rw [← hlab]
            exact Finset.mem_image_of_mem label
              (Finset.mem_erase.mpr ⟨hk, Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩⟩)
        set A := Finset.univ.erase (-1 : Fin (n + 3))
        have hAimg : A.image label = L.erase (label (-1)) := by
          ext x
          simp only [A, L, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          constructor
          · rintro ⟨k, hk, rfl⟩
            exact ⟨huniq_m1 k hk, k, rfl⟩
          · rintro ⟨hne, k, rfl⟩
            refine ⟨k, fun h => hne (h ▸ rfl), rfl⟩
        obtain ⟨R, hRA, hRcard, hRinj⟩ := exists_rep_subset A label
        have hm1notR : (-1 : Fin (n + 3)) ∉ R := fun h => by
          have := hRA h
          simp [A] at this
        have hRcard_eq : R.card = L.card - 1 := by
          rw [hRcard, hAimg, Finset.card_erase_of_mem (Finset.mem_image_of_mem label (Finset.mem_univ (-1)))]
        obtain ⟨I, hIR, hIcard, hIindep⟩ := bipartite_indep_on_path (-1 : Fin (n + 3)) R hm1notR
        set F := insert (link 0) (L.erase (label (-1)))
        apply hpack I F
        · exact Finset.card_pos.mp (by omega)
        · exact Finset.insert_subset (hlink_mem_biUnion 0) (Finset.Subset.trans (Finset.erase_subset _ L) hL_sub)
        · have hFle : F.card ≤ (L.erase (label (-1))).card + 1 := Finset.card_insert_le _ _
          have herase : (L.erase (label (-1))).card = L.card - 1 :=
            Finset.card_erase_of_mem (Finset.mem_image_of_mem label (Finset.mem_univ (-1)))
          omega
        · intro i hi j hj hij
          obtain ⟨h1, h2⟩ := hIindep i hi j hj hij
          exact ⟨h1, h2, fun h => hij (hRinj (hIR hi) (hIR hj) h)⟩
        · intro k
          by_cases hk : k = -1
          · subst hk
            refine ⟨link 0, Finset.mem_inter.mpr ⟨?_, Finset.mem_insert_self _ _⟩⟩
            have h0 : (-1 : Fin (n + 3)) + 1 = 0 := neg_add_cancel 1
            rw [← h0]; simp [T]
          · exact ⟨label k, Finset.mem_inter.mpr ⟨by simp [T],
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huniq_m1 k hk, Finset.mem_image_of_mem label (Finset.mem_univ k)⟩)⟩⟩
        · intro i hi
          have him1 : i ≠ -1 := fun h => hm1notR (h ▸ hIR hi)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huniq_m1 i him1, Finset.mem_image_of_mem label (Finset.mem_univ i)⟩)
        · intro _
          exact Finset.mem_insert_self (link 0) _
