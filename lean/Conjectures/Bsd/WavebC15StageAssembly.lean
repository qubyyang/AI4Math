import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd.MegaC14C15

theorem Conjectures.Bsd.WavebC15StageAssembly : (Conjectures.Bsd.LowerWaveBV1.GlueC15Stage) := by
  intro restoration returns propagation comparison support independence
  constructor
  intro T laws levels bridge W coords complete scaled Ps regular a gs hd bm M core energy transfer translates cfg
  apply Mix.Independence.independent gs hd bm M cfg.pos
  intro R₀
  letI : Mix.Laws M := Mix.Core.toLaws (M := M) (gs := gs) (hd := hd) (bm := bm)
  letI : Mix.Action M gs := Mix.Core.toAction (M := M) (gs := gs) (hd := hd) (bm := bm)
  letI : Mix.Restores M := Mix.RestorationThm.restores gs M cfg.scalars
  obtain ⟨R₁, spread⟩ := Mix.PropagationThm.propagates gs M
  obtain ⟨R₂, comparePosts⟩ := Mix.ComparisonThm.comparison Ps gs hd bm M cfg
  obtain ⟨p, hp⟩ := Ps.exists_mem
  let C : ℝ := max (max R₀ (200 * (a : ℝ))) (max R₁ R₂)
  let post (n : ℕ) (i : Fin a) : Mix.Post a := ⟨i.val + a * (n * 2), (i, n * 2)⟩
  obtain ⟨R, hR, c, hc⟩ :=
    Mix.ReturnsThm.simultaneous gs hd bm M cfg hp C (post 1) (fun _ => rfl)
  have hbase : max R₀ (200 * (a : ℝ)) ≤ C := le_max_left _ _
  have hcut : max R₁ R₂ ≤ R := (le_max_right _ _).trans hR.le
  have haC : 200 * (a : ℝ) ≤ C := (le_max_right _ _).trans hbase
  have hpos : 0 < R := lt_of_le_of_lt (le_trans (by positivity) haC) hR
  refine ⟨R, (le_max_left _ _).trans (hbase.trans hR.le), ?_⟩
  intro i
  refine ⟨(c i : ℚ), ?_, ?_⟩
  · rw [Rat.cast_intCast]
    exact (mul_le_mul_of_nonneg_right haC hpos.le).trans (hc i).1.le
  -- Spacing the lanes by two keeps even the last auxiliary axis clear.
  have bounds (n x : ℕ) (hx : x ∈ (post n i).fr.axes) :
      16 * (a * n) + 8 * i.val ≤ x ∧ x ≤ 16 * (a * n) + 8 * i.val + 8 := by
    simp only [post, Mix.Post.fr, Mix.Frame.axes, Mix.Frame.unary, Mix.Frame.aux,
      Mix.muSupp, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_image, Mix.xi] at hx
    rcases hx with hx | ⟨l, hl, j, _, hj⟩
    · rw [← Nat.mul_assoc a n 2] at hx
      omega
    · subst l
      simp only [Mix.mu, ← Nat.mul_assoc a n 2] at hj
      omega
  have twin (m n : ℕ) (hne : m ≠ n) : (post m i).Twin (post n i) := by
    refine ⟨⟨Finset.disjoint_left.mpr ?_⟩, rfl⟩
    intro x hm hn
    have hm' := bounds m x hm
    have hn' := bounds n x hn
    have hdiff : a * m ≠ a * n := fun h => hne (Nat.mul_left_cancel cfg.pos h)
    omega
  have pairs : List.Pairwise Mix.Post.Twin
      [post 1 i, post 0 i, post 2 i, post 3 i, post 4 i] := by
    change List.Pairwise Mix.Post.Twin ([1, 0, 2, 3, 4].map (fun n => post n i))
    rw [List.pairwise_map]
    have distinct : List.Pairwise (fun m n : ℕ => m ≠ n) [1, 0, 2, 3, 4] := by decide
    exact distinct.imp (fun {m n} h => twin m n h)
  have hs := spread R ((le_max_left _ _).trans hcut) (W.place_weight (some p))
    (W.extended (some p)) pairs (hc i).2
  have ht := twin 3 4 (by decide)
  have hcmp := comparePosts R ((le_max_right _ _).trans hcut) p hp (c i) ht
  exact Mix.SupportThm.support Ps gs hd bm M cfg hpos ht.apart hcmp hs
