import Mathlib
import Conjectures.Bsd.ClosureUpperPorEchoV1

open Filter Conjectures.Bsd.UpperPorEchoV1.Echo

theorem Conjectures.Bsd.UpperEchoLaxOrder : (Conjectures.Bsd.UpperPorEchoV1.Echo.PeEchoLaxOrder) := by
  intro α l e f x y z u v
  have ofLe {a b : α → ℝ} (h : ∀ᶠ n in l, a n ≤ b n) : LaxSeq l e a b := by
    intro ε hε
    filter_upwards [h] with n hn
    exact hn.trans (le_add_of_nonneg_right (mul_nonneg hε.le (abs_nonneg _)))
  have addLax {a b c d : α → ℝ} (hab : LaxSeq l e a b) (hcd : LaxSeq l e c d) :
      LaxSeq l e (fun n => a n + c n) (fun n => b n + d n) := by
    intro ε hε
    filter_upwards [hab (ε / 2) (half_pos hε), hcd (ε / 2) (half_pos hε)] with n h₁ h₂
    linarith only [h₁, h₂]
  have scale {g w : α → ℝ} (h : LaxSeq l e x y) (hw : ∀ᶠ n in l, 0 ≤ w n)
      (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, w n * |e n| ≤ C * |g n|) :
      LaxSeq l g (fun n => w n * x n) (fun n => w n * y n) := by
    obtain ⟨C, hC, hbound⟩ := hb
    intro ε hε
    have hδ := div_pos hε hC
    filter_upwards [h (ε / C) hδ, hw, hbound] with n hn hwn hbn
    calc
      w n * x n ≤ w n * (y n + ε / C * |e n|) := mul_le_mul_of_nonneg_left hn hwn
      _ = w n * y n + ε / C * (w n * |e n|) := by ring
      _ ≤ w n * y n + ε / C * (C * |g n|) := by
        linarith only [mul_le_mul_of_nonneg_left hbn hδ.le]
      _ = w n * y n + ε * |g n| := by rw [← mul_assoc, div_mul_cancel₀ ε hC.ne']
  refine ⟨ofLe (a := x) (b := y), ?_, ?_, addLax (a := x) (b := y) (c := u) (d := v),
    scale (g := f) (w := z), ?_, ?_⟩
  · intro hxy hyz ε hε
    filter_upwards [hxy (ε / 2) (half_pos hε), hyz (ε / 2) (half_pos hε)] with n h₁ h₂
    linarith only [h₁, h₂]
  · intro h hb
    have h' := scale (g := f) (w := fun _ => 1) h
      (Eventually.of_forall fun _ => zero_le_one) (by simpa only [one_mul] using hb)
    simpa only [one_mul] using h'
  · intro h hz
    apply scale (w := z) (g := e) h (hz.mono fun _ hn => hn.1)
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hz] with n hn
    rw [one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hn.2
  · intro I s p q
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro _
      apply ofLe
      exact Eventually.of_forall fun n => by simp
    | @insert i s hi ih =>
      intro h
      have hhead := h i (Finset.mem_insert_self i s)
      have htail := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hi] using addLax hhead htail
