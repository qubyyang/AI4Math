import Mathlib

theorem Conjectures.Erdos.Hgt2ParallelLabels : (∀ (E I V : Type) [DecidableEq E] [DecidableEq I] [DecidableEq V],
  ∀ (S : Finset E) (f : E → I) (B : I → Finset V) (z : E → ℂ),
  (∀ e ∈ S, (B (f e)).Nonempty) →
  (∑ X ∈ S.powerset, if (∀ e ∈ X, ∀ g ∈ X, e ≠ g →
      Disjoint (B (f e)) (B (f g))) then ∏ e ∈ X, z e else 0) =
  ∑ Y ∈ (S.image f).powerset, if (∀ i ∈ Y, ∀ j ∈ Y, i ≠ j →
      Disjoint (B i) (B j)) then ∏ i ∈ Y, (∑ e ∈ S with f e = i, z e) else 0) := by
  intro E I V _ _ _ S f B z hne
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  let A := S.powerset.filter fun X =>
    ∀ e ∈ X, ∀ g ∈ X, e ≠ g → Disjoint (B (f e)) (B (f g))
  let C := (S.image f).powerset.filter fun Y =>
    ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → Disjoint (B i) (B j)
  let T : I → Finset E := fun i => S.filter fun e => f e = i
  change (∑ X ∈ A, ∏ e ∈ X, z e) = ∑ Y ∈ C, ∏ i ∈ Y, ∑ e ∈ T i, z e
  have hmap : ∀ X ∈ A, X.image f ∈ C := by
    intro X hX
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hX
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.image_mono f (Finset.mem_powerset.mp hs)), ?_⟩
    intro i hi j hj hij
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hj
    exact hd e he g hg (fun h => hij (congrArg f h))
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun X : Finset E => X.image f) hmap]
  refine Finset.sum_congr rfl ?_
  intro Y hY
  have hdY := (Finset.mem_filter.mp hY).2
  rw [Finset.prod_sum (κ := fun _ : I => E) Y T (fun _ e => z e)]
  let pick := fun (p : ∀ i ∈ Y, E) (i : ↥Y) => p i.val i.property
  have spec : ∀ p ∈ Finset.pi (β := fun _ : I => E) Y T,
      ∀ i : ↥Y, pick p i ∈ S ∧ f (pick p i) = i.val := by
    intro p hp i
    exact Finset.mem_filter.mp (Finset.mem_pi.mp hp i.val i.property)
  symm
  refine Finset.sum_bij (fun p _ => Y.attach.image (pick p)) ?_ ?_ ?_ ?_
  · intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact (spec p hp i).1
    · intro e he g hg heg
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
      rw [(spec p hp i).2, (spec p hp j).2]
      exact hdY i.val i.property j.val j.property
        (fun h => heg (congrArg (pick p) (Subtype.ext h)))
    · ext i
      constructor
      · intro hi
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
        rw [(spec p hp j).2]
        exact j.property
      · intro hi
        let j : ↥Y := ⟨i, hi⟩
        exact Finset.mem_image.mpr ⟨pick p j,
          Finset.mem_image_of_mem (pick p) (Finset.mem_attach Y j), (spec p hp j).2⟩
  · intro p hp q hq heq
    funext i hi
    let a : ↥Y := ⟨i, hi⟩
    have hm : pick p a ∈ Y.attach.image (pick q) := by
      rw [← heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_attach Y a)
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hm
    have hba : b = a := Subtype.ext ((spec q hq b).2.symm.trans
      ((congrArg f hb).trans (spec p hp a).2))
    exact hb.symm.trans (congrArg (pick q) hba)
  · intro X hX
    obtain ⟨hA, him⟩ := Finset.mem_filter.mp hX
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hA
    have sub := Finset.mem_powerset.mp hs
    have hex : ∀ i ∈ Y, ∃ e ∈ X, f e = i := by
      intro i hi
      rw [← him] at hi
      exact Finset.mem_image.mp hi
    choose p hp hfp using hex
    refine ⟨p, Finset.mem_pi.mpr (fun i hi =>
      Finset.mem_filter.mpr ⟨sub (hp i hi), hfp i hi⟩), ?_⟩
    ext e
    constructor
    · intro he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact hp i.val i.property
    · intro he
      have hi : f e ∈ Y := by
        rw [← him]
        exact Finset.mem_image_of_mem f he
      refine Finset.mem_image.mpr ⟨⟨f e, hi⟩, Finset.mem_attach Y _, ?_⟩
      change p (f e) hi = e
      by_contra h
      have hd' := hd _ (hp (f e) hi) e he h
      rw [hfp (f e) hi] at hd'
      obtain ⟨v, hv⟩ := hne e (sub he)
      exact Finset.disjoint_left.mp hd' hv hv
  · intro p hp
    symm
    apply Finset.prod_image
    intro i _ j _ hij
    exact Subtype.ext ((spec p hp i).2.symm.trans
      ((congrArg f hij).trans (spec p hp j).2))
