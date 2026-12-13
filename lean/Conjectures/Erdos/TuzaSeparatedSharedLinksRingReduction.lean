import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

private theorem ringIndices (n : ℕ) (shared : Finset (Fin (n + 3)))
    (hs : shared.Nonempty) (hsep : ∀ i ∈ shared, i + 1 ∉ shared) :
    ∃ pick pay : Fin ((n + 3) / 2) → Fin (n + 3),
      Function.Injective pick ∧
      (∀ a b, pick a + 1 ≠ pick b) ∧
      (∀ i, (∃ a, pick a = i) ∨ (∃ a, pay a = i ∨ pay a = i + 1)) ∧
      (∀ i ∈ shared, ∃ a, pay a = i) := by
  classical
  obtain ⟨s, hs⟩ := hs
  let c (j : ℕ) : Fin (n + 3) := s + Fin.ofNat (n + 3) j
  have cz : c 0 = s := by simp [c]
  have cn : c (n + 3) = c 0 := by
    apply congrArg (s + ·)
    apply Fin.ext
    simp
  have cnext (j : ℕ) : c j + 1 = c (j + 1) := by
    rw [show c j + 1 = (s + Fin.ofNat (n + 3) j) + 1 from rfl, add_assoc]
    apply congrArg (s + ·)
    calc
      Fin.ofNat (n + 3) j + 1 = Fin.ofNat (n + 3) (j + (1 : Fin (n + 3)).val) :=
        Fin.ofNat_add j 1
      _ = Fin.ofNat (n + 3) (j + 1) := by rw [Fin.val_one]
  have cinj {i j : ℕ} (hi : i < n + 3) (hj : j < n + 3) (h : c i = c j) :
      i = j := by
    have e := congrArg Fin.val (add_left_cancel h :
      Fin.ofNat (n + 3) i = Fin.ofNat (n + 3) j)
    simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using e
  have csurj (i : Fin (n + 3)) : ∃ j < n + 3, c j = i := by
    let x := i - s
    refine ⟨x.val, x.isLt, ?_⟩
    have e : Fin.ofNat (n + 3) x.val = x :=
      Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt x.isLt])
    calc
      c x.val = s + Fin.ofNat (n + 3) x.val := rfl
      _ = s + x := congrArg (s + ·) e
      _ = i := (add_comm s x).trans (sub_add_cancel i s)
  have pairBound (a : Fin ((n + 3) / 2)) : 2 * a.val + 1 < n + 3 := by
    have := a.isLt
    omega
  let pick (a : Fin ((n + 3) / 2)) := c (2 * a.val + 1)
  let pay (a : Fin ((n + 3) / 2)) :=
    if c (2 * a.val) ∈ shared then c (2 * a.val) else pick a
  refine ⟨pick, pay, ?_, ?_, ?_, ?_⟩
  · intro a b h
    have e := cinj (pairBound a) (pairBound b) h
    exact Fin.ext (by omega)
  · intro a b h
    change c (2 * a.val + 1) + 1 = c (2 * b.val + 1) at h
    rw [cnext] at h
    have ha := pairBound a
    have hb := pairBound b
    by_cases ht : 2 * a.val + 1 + 1 < n + 3
    · have := cinj ht hb h
      omega
    · have e : 2 * a.val + 1 + 1 = n + 3 := by omega
      rw [e, cn] at h
      have := cinj (by omega) hb h
      omega
  · intro i
    obtain ⟨j, hj, rfl⟩ := csurj i
    by_cases hp : j / 2 < (n + 3) / 2
    · let a : Fin ((n + 3) / 2) := ⟨j / 2, hp⟩
      by_cases he : j = 2 * a.val
      · right
        refine ⟨a, ?_⟩
        rw [he, cnext]
        unfold pay pick
        split
        · exact Or.inl rfl
        · exact Or.inr rfl
      · left
        refine ⟨a, congrArg c ?_⟩
        dsimp [a] at he ⊢
        omega
    · have hend : j + 1 = n + 3 := by omega
      let a : Fin ((n + 3) / 2) := ⟨0, by omega⟩
      right
      refine ⟨a, Or.inr ?_⟩
      rw [cnext, hend, cn]
      have ha : c (2 * a.val) = c 0 := rfl
      have hzero : c 0 ∈ shared := cz ▸ hs
      simp [pay, ha, hzero]
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := csurj i
    by_cases hp : j / 2 < (n + 3) / 2
    · let a : Fin ((n + 3) / 2) := ⟨j / 2, hp⟩
      refine ⟨a, ?_⟩
      by_cases he : j = 2 * a.val
      · rw [he] at hi ⊢
        simp [pay, hi]
      · have ho : j = 2 * a.val + 1 := by
          dsimp [a] at he ⊢
          omega
        have hprev : c (2 * a.val) ∉ shared := by
          intro hm
          apply hsep _ hm
          rwa [cnext, ← ho]
        rw [ho]
        simp [pay, pick, hprev]
    · have hend : j + 1 = n + 3 := by omega
      have h := hsep _ hi
      rw [cnext, hend, cn, cz] at h
      exact (h hs).elim

theorem Conjectures.Erdos.TuzaSeparatedSharedLinksRingReduction : (by
  classical
  exact ∀ (m n : ℕ) (H : Finset (Finset (Fin m)))
    (link label : Fin (n + 3) → Fin m) (shared : Finset (Fin (n + 3))),
    let T := fun i : Fin (n + 3) => ({link i, link (i + 1), label i} : Finset (Fin m))
    Function.Injective link → Function.Injective label →
    (∀ i j, label i ≠ link j) →
    (∀ i, T i ∈ H) →
    2 ≤ shared.card →
    (∀ i ∈ shared, i + 1 ∉ shared) →
    (∀ i S, i + 1 ∉ shared → S ∈ H → link (i + 1) ∈ S → S = T i ∨ S = T (i + 1)) →
    ∃ (P : Finset (Finset (Fin m))) (F : Finset (Fin m)),
      P.Nonempty ∧ F.Nonempty ∧
      P ⊆ Finset.univ.image T ∧ F ⊆ Finset.univ.biUnion T ∧
      F.card ≤ 2 * P.card ∧
      (∀ S ∈ P, ∀ U ∈ P, S ≠ U → Disjoint S U) ∧
      (∀ i, (T i ∩ F).Nonempty) ∧
      (∀ S ∈ H, (∃ U ∈ P, (S ∩ U).Nonempty) → (S ∩ F).Nonempty)) := by
  classical
  intro m n H link label shared T hlink hlabel hdistinct _ hcard hsep hprivate
  obtain ⟨pick, pay, hpick, hnext, hcover, hshared⟩ :=
    ringIndices n shared (Finset.card_pos.mp (by omega)) hsep
  let J : Finset (Fin ((n + 3) / 2)) := Finset.univ
  let P := J.image (fun a => T (pick a))
  let F := J.image (fun a => label (pick a)) ∪ J.image (fun a => link (pay a))
  have memT (i : Fin (n + 3)) (x : Fin m) :
      x ∈ T i ↔ x = link i ∨ x = link (i + 1) ∨ x = label i := by
    change x ∈ ({link i, link (i + 1), label i} : Finset (Fin m)) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hT : Function.Injective T := by
    intro i j hij
    have hx : label i ∈ T i := (memT _ _).mpr (Or.inr (Or.inr rfl))
    rw [hij] at hx
    rcases (memT _ _).mp hx with e | e | e
    · exact (hdistinct _ _ e).elim
    · exact (hdistinct _ _ e).elim
    · exact hlabel e
  have labelF (a : Fin ((n + 3) / 2)) : label (pick a) ∈ F :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  have linkF (a : Fin ((n + 3) / 2)) : link (pay a) ∈ F :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  have hhit (i : Fin (n + 3)) : (T i ∩ F).Nonempty := by
    rcases hcover i with ⟨a, rfl⟩ | ⟨a, e | e⟩
    · exact ⟨_, Finset.mem_inter.mpr ⟨(memT _ _).mpr (Or.inr (Or.inr rfl)), labelF a⟩⟩
    · exact ⟨_, Finset.mem_inter.mpr ⟨(memT _ _).mpr (Or.inl (congrArg link e)), linkF a⟩⟩
    · exact ⟨_, Finset.mem_inter.mpr
        ⟨(memT _ _).mpr (Or.inr (Or.inl (congrArg link e))), linkF a⟩⟩
  have hlinkHit (i : Fin (n + 3)) (S : Finset (Fin m)) (hS : S ∈ H)
      (hx : link (i + 1) ∈ S) : (S ∩ F).Nonempty := by
    by_cases hm : i + 1 ∈ shared
    · obtain ⟨a, e⟩ := hshared _ hm
      exact ⟨_, Finset.mem_inter.mpr ⟨hx, e ▸ linkF a⟩⟩
    · rcases hprivate i S hm hS hx with rfl | rfl
      · exact hhit i
      · exact hhit (i + 1)
  let a₀ : Fin ((n + 3) / 2) := ⟨0, by omega⟩
  refine ⟨P, F, ⟨_, Finset.mem_image.mpr ⟨a₀, Finset.mem_univ _, rfl⟩⟩,
    ⟨_, labelF a₀⟩, ?_, ?_, ?_, ?_, hhit, ?_⟩
  · intro S hS
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_image.mpr ⟨pick a, Finset.mem_univ _, rfl⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hlabelx | hlinkx
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hlabelx
      exact Finset.mem_biUnion.mpr ⟨pick a, Finset.mem_univ _,
        (memT _ _).mpr (Or.inr (Or.inr rfl))⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hlinkx
      exact Finset.mem_biUnion.mpr ⟨pay a, Finset.mem_univ _, (memT _ _).mpr (Or.inl rfl)⟩
  · have hP : P.card = J.card := Finset.card_image_of_injective J (hT.comp hpick)
    calc
      F.card ≤ (J.image (fun a => label (pick a))).card +
          (J.image (fun a => link (pay a))).card := Finset.card_union_le _ _
      _ ≤ J.card + J.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * P.card := by omega
  · intro S hS U hU hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hU
    have hab : a ≠ b := fun e => hne (congrArg (fun q => T (pick q)) e)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases (memT _ _).mp hx with rfl | rfl | rfl <;>
      rcases (memT _ _).mp hy with e | e | e
    · exact hab (hpick (hlink e))
    · exact hnext b a (hlink e).symm
    · exact hdistinct _ _ e.symm
    · exact hnext a b (hlink e)
    · exact hab (hpick (add_right_cancel (hlink e)))
    · exact hdistinct _ _ e.symm
    · exact hdistinct _ _ e
    · exact hdistinct _ _ e
    · exact hab (hpick (hlabel e))
  · intro S hS hmeets
    obtain ⟨U, hU, x, hx⟩ := hmeets
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨hxS, hxT⟩ := Finset.mem_inter.mp hx
    rcases (memT _ _).mp hxT with rfl | rfl | rfl
    · have e : pick a - 1 + 1 = pick a := sub_add_cancel _ _
      exact hlinkHit (pick a - 1) S hS (e.symm ▸ hxS)
    · exact hlinkHit (pick a) S hS hxS
    · exact ⟨_, Finset.mem_inter.mpr ⟨hxS, labelF a⟩⟩
