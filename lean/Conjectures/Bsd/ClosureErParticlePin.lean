import Conjectures.Bsd.ClosureExportErZeromacro

open Conjectures.Bsd.ErZeroMacro.Particle

theorem Conjectures.Bsd.ClosureErParticlePin : (∀ {X : Type} (D : Conjectures.Bsd.ErZeroMacro.Particle.Desk X) (L : Conjectures.Bsd.ErZeroMacro.Particle.Ledger X) (s : Finset X) (n : ℕ), D.Viable L ((s.card + 1) * n) → ∃ M : Conjectures.Bsd.ErZeroMacro.Particle.Ledger X, L ⊆ M ∧ D.Viable M n ∧ ∃ v : Conjectures.Bsd.ErZeroMacro.Particle.Point X, D.Pins M s v) := by
  classical
  intro X D L s n hL
  let p : Point X →ₗ[ℝ] (↥s → ℝ) :=
    { toFun := fun x i => x i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hp : Continuous p := by
    change Continuous (fun x : Point X => fun i : ↥s => x i.val)
    exact continuous_pi fun i => continuous_apply i.val
  have locus_eq (t : Finset (Cell X)) :
      D.locus t = D.domain ∩ ⋂ c ∈ t, c.zone := by
    ext x
    simp [Desk.locus]
  let T := {t : Finset (Cell X) // (t : Set (Cell X)) ⊆ L ∧ t.card ≤ n}
  let F : T → Set (↥s → ℝ) := fun t => p '' D.locus t.val
  have hconv (t : T) : Convex ℝ (F t) := by
    apply Convex.linear_image _ p
    rw [locus_eq]
    exact D.convex.inter (convex_iInter₂ fun c _ => c.convex)
  have hcomp (t : T) : IsCompact (F t) := by
    apply IsCompact.image _ hp
    rw [locus_eq]
    exact D.compact.inter_right (isClosed_iInter fun c => isClosed_iInter fun _ => c.closed)
  have hall : (⋂ t, F t).Nonempty := by
    apply Convex.helly_theorem_compact' hconv hcomp
    intro I hI
    have hcard : I.card ≤ s.card + 1 := by
      simpa [Module.finrank_pi] using hI
    let u : Finset (Cell X) := I.biUnion fun t => t.val
    have hu : (u : Set (Cell X)) ⊆ L := by
      intro c hc
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp (show c ∈ u from hc)
      exact t.property.1 ht
    have hsize : u.card ≤ (s.card + 1) * n :=
      (Finset.card_biUnion_le_card_mul I (fun t => t.val) n
        (fun t _ => t.property.2)).trans (Nat.mul_le_mul_right n hcard)
    have hex : (D.locus u).Nonempty := by
      by_contra hn
      exact hL ⟨u, hu, hsize, fun x hx => hn ⟨x, hx⟩⟩
    obtain ⟨x, hx⟩ := hex
    refine ⟨p x, Set.mem_iInter.mpr fun t => Set.mem_iInter.mpr fun ht => ?_⟩
    exact ⟨x, ⟨hx.1, fun c hc => hx.2 c (Finset.mem_biUnion.mpr ⟨t, ht, hc⟩)⟩, rfl⟩
  obtain ⟨w, hw⟩ := hall
  have hw' : ∀ t : T, w ∈ p '' D.locus t.val := Set.mem_iInter.mp hw
  let c : Cell X :=
    ⟨p ⁻¹' {w}, isClosed_singleton.preimage hp, (convex_singleton w).linear_preimage p⟩
  refine ⟨insert c L, Set.subset_insert c L, ?_, ?_⟩
  · rintro ⟨t, ht, hsize, hfalse⟩
    have hsub : (↑(t.erase c) : Set (Cell X)) ⊆ L := by
      intro d hd
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (show d ∈ t.erase c from hd)
      exact (Set.mem_insert_iff.mp (ht hmem)).resolve_left hne
    let i : T := ⟨t.erase c, hsub, (Finset.card_le_card (Finset.erase_subset c t)).trans hsize⟩
    obtain ⟨x, hx, hpx⟩ := hw' i
    refine hfalse x ⟨hx.1, ?_⟩
    intro d hd
    by_cases he : d = c
    · subst d
      exact hpx
    · exact hx.2 d (Finset.mem_erase.mpr ⟨he, hd⟩)
  · let i : T := ⟨∅, by simp, by simp⟩
    obtain ⟨v, _, hv⟩ := hw' i
    refine ⟨v, {c}, by simp, by simp, ?_⟩
    intro x hx f hf
    have hpx : p x = w := hx.2 c (Finset.mem_singleton_self c)
    exact congrFun (hpx.trans hv.symm) ⟨f, hf⟩
