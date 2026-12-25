import Mathlib
import Conjectures.Bsd.ClosureUpperSweetSpotV1

theorem Conjectures.Bsd.UpperSsPasBoardPackV2 : (Conjectures.Bsd.UpperSweetSpotV1.SweetPasBoardPackV2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L E K
    have cancel (x y z : E.EndT) (h : E.add x y = E.add x z) : y = z := by
      have hc := congrArg (E.add (E.neg x)) h
      simpa only [← E.sum_assoc, E.neg_sum, E.zero_sum] using hc
    have hz : K.spin L.zero = E.zero := by
      apply cancel (K.spin L.zero)
      rw [← K.spin_add L.ok_zero L.ok_zero, L.zero_sum, E.sum_zero]
    have hn {A : L.Mat} (ha : L.Ok A) : K.spin (L.neg A) = E.neg (K.spin A) := by
      apply cancel (K.spin A)
      rw [← K.spin_add ha (L.ok_neg ha), L.sum_neg, hz, E.sum_neg]
    refine ⟨hz, @hn, ?_, ?_, ?_⟩
    · intro A B ha hb
      rw [K.spin_add ha (L.ok_neg hb), hn hb]
    · intro A B ha hb
      refine ⟨K.spin_mul ha hb, ?_, ?_⟩
      · intro hab u v huv
        have h := congrArg (fun x => E.mul x (K.spin B)) huv
        simpa only [E.mul_assoc, hab, E.mul_one] using h
      · intro hba u v huv
        have h := congrArg (E.mul (K.spin B)) huv
        simpa only [← E.mul_assoc, hba, E.one_mul] using h
    · intro A hu
      obtain ⟨ha, B, hb, hab, hba⟩ := hu
      refine ⟨B, hb, ?_, ?_⟩
      · rw [← K.spin_mul ha hb, hab, K.spin_one]
      · rw [← K.spin_mul hb ha, hba, K.spin_one]
  · intro E B f g p q hp hfg
    obtain ⟨_, symmD, transD, mulL, mulR, _, _⟩ := B.dust_law
    have undo (x : E.EndT) : B.Dust (E.mul (E.mul x p) q) x := by
      rw [E.mul_assoc]
      simpa only [E.mul_one] using mulL x hp
    exact transD (symmD (undo f)) (transD (mulR q hfg) (undo g))
  · intro α β P
    have hl : Function.LeftInverse P.decode P.encode := P.left_inv
    have hr : Function.LeftInverse P.encode P.decode := P.right_inv
    exact ⟨⟨hl.injective, fun y => ⟨P.decode y, hr y⟩⟩,
      ⟨hr.injective, fun x => ⟨P.encode x, hl x⟩⟩⟩
