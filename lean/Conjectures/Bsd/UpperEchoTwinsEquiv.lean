import Conjectures.Bsd.ClosureUpperPorEchoV1

theorem Conjectures.Bsd.UpperEchoTwinsEquiv : (Conjectures.Bsd.UpperPorEchoV1.Echo.PeEchoTwinsEquiv) := by
  unfold Conjectures.Bsd.UpperPorEchoV1.Echo.PeEchoTwinsEquiv
  refine ⟨?_, ?_, ?_⟩
  · intro α V inst l Fits g X Y Z
    refine ⟨?_, ?_, ?_⟩
    · intro hX
      refine ⟨hX, hX, ?_⟩
      intro ε hε
      apply Filter.Eventually.of_forall
      intro n
      rw [dist_self]
      exact mul_nonneg hε.le (abs_nonneg _)
    · intro hXY
      refine ⟨hXY.right, hXY.left, ?_⟩
      intro ε hε
      refine (hXY.tiny ε hε).mono fun n hn => ?_
      rw [dist_comm]
      exact hn
    · intro hXY hYZ
      refine ⟨hXY.left, hYZ.right, ?_⟩
      intro ε hε
      have hhalf := half_pos hε
      filter_upwards [hXY.tiny (ε / 2) hhalf, hYZ.tiny (ε / 2) hhalf] with n h₁ h₂
      calc
        dist (X n) (Z n) ≤ dist (X n) (Y n) + dist (Y n) (Z n) :=
          dist_triangle _ _ _
        _ ≤ ε / 2 * |g n| + ε / 2 * |g n| := add_le_add h₁ h₂
        _ = ε * |g n| := by rw [← add_mul, add_halves]
  · intro x y M hx hy hxM hyM
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx hy), two_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add hxM hyM) (abs_nonneg _)
  · intro α V inst l Fits g X Y d C hC hd hXY ε hε
    filter_upwards [hXY.tiny (ε / C) (div_pos hε hC)] with n hn
    calc
      |d (X n) - d (Y n)| ≤ C * dist (X n) (Y n) := hd _ _
      _ ≤ C * (ε / C * |g n|) := mul_le_mul_of_nonneg_left hn hC.le
      _ = ε * |g n| := by rw [← mul_assoc, mul_div_cancel₀ ε hC.ne']
