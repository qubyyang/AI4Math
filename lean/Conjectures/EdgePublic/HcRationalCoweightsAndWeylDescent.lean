import Mathlib

open Filter Topology

theorem Conjectures.EdgePublic.HcRationalCoweightsAndWeylDescent : (by
  classical
  exact ((∀ (r : ℕ) (L : ℝ) (l : Fin r → ℝ)
      (σ : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)),
      let E := fun i : Fin r => fun j : Fin r => if i=j then (1:ℤ) else 0
      let J := fun a : Fin r → ℤ => ∀ i, L < l i → a i = 0
      let pos := fun a : Fin r → ℤ => ∀ i, 0 ≤ a i
      let wt := fun a : Fin r → ℤ => ∑ i, (a i:ℝ)*l i
      let e := fun a : Fin r → ℤ => ∑ i, if L < l i then a i else 0
      0 ≤ L → (∀ i, 0 ≤ l i) → (∀ a, wt (σ a) = wt a) →
      (∀ i, pos (σ (E i)) ∨ pos (-σ (E i))) →
      (∀ i, pos (σ.symm (E i)) ∨ pos (-σ.symm (E i))) →
      (∀ a, pos a → (e a:ℝ)*L ≤ wt a) ∧
      (∀ a, (J (σ a) ↔ J a)) ∧
      (∀ a, pos a → ¬ J a → (pos (σ a) ∨ pos (-σ a)) → pos (σ a) ∧ ¬ J (σ a)) ∧
      ∀ (w : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) (p : Equiv.Perm (Fin r)),
        (∀ a, e (w a) = e a) → (∀ a, (J (w a) ↔ J a)) →
        (∀ i, w (σ (E i)) = E (p i)) → ∀ a, e (σ a)=e a) ∧
    (∀ (Γ A B : Type) [Group Γ] [Fintype Γ] [AddCommGroup A] [AddCommGroup B]
      [DistribMulAction Γ A] [DistribMulAction Γ B] (π : A →+ B) (e : B),
      (∀ g : Γ, ∀ x, π (g • x) = g • π x) → (∀ g : Γ, g • e = e) →
      (∃ n : ℕ, 0 < n ∧ ∃ x, π x = n • e) →
      ∃ n : ℕ, 0 < n ∧ ∃ x, π x = n • e ∧ ∀ g : Γ, g • x=x) ∧
    (∀ (r m : ℕ) (W : Type) [Group W] [Fintype W]
      (u : W →* Module.End ℝ (Fin r → ℝ))
      (β : Fin m → (Fin r → ℝ) →ₗ[ℝ] ℝ)
      (s : Fin r → W) (cor : Fin r → Fin r → ℝ),
      let ip := fun x y => ∑ j, β j x * β j y
      let dom := fun x : Fin r → ℝ => ∀ i, 0 ≤ x i
      (∀ x, (∀ j, β j x = 0) → x = 0) →
      (∀ g, ∃ p : Equiv.Perm (Fin m), ∀ x j, β j (u g x) = β (p j) x) →
      (∀ x, (∀ g, u g x = x) → x = 0) →
      (∀ i x, u (s i) x = x - x i • cor i) →
      (∀ g, ∃ n : ℕ, ∃ w : ℕ → W, ∃ a : ℕ → Fin r, w 0 = 1 ∧ w n = g ∧
        ∀ k < n, w (k+1) = w k*s (a k) ∧
          ∃ c : Fin r → ℝ, dom c ∧ u (w k) (cor (a k)) = ∑ i, c i • cor i) →
      (∀ x, x ≠ 0 → 0 < ip x x) ∧ (∀ g x y, ip (u g x) (u g y) = ip x y) ∧
      (∀ x y, dom x → dom y → (∀ g, ip x (u g y) ≤ ip x y) ∧ 0 ≤ ip x y) ∧
      ∀ (l e : Fin r → ℝ) (L : ℝ), dom e → dom (l-L • e) → L*ip e e ≤ ip l e) ∧
    (∀ (m D : ℕ) (I : Type) [Fintype I]
      (y e : I → Fin m → ℝ),
      let ip := fun x z : Fin m → ℝ => ∑ j, x j*z j
      let phi := fun t : ℝ =>
        let k : ℤ := ⌊(D:ℝ)*t⌋
        ((k:ℝ)^2+(2*(k:ℝ)+1)*((D:ℝ)*t-k))/(D:ℝ)^2
      let h := fun x : Fin m → ℝ => ∑ j, phi (x j)
      0 < D → (∀ i, e i ≠ 0) →
      ∃ C : ℝ, ∀ i, ∀ L ≥ C, ∀ l, L*ip (e i) (e i) ≤ ip l (e i) →
        let b := 2*ip (y i) (e i)-2*L*ip (e i) (e i)+(∑ j, |e i j|)/D
        b < 0 ∧ ∃ s : ℝ, s ≤ b ∧ ∃ δ : ℝ, 0 < δ ∧
          ∀ t : ℝ, 0 < t → t < δ →
            h (y i-l+t • e i) = h (y i-l)+s*t ∧ h (y i-l+t • e i) < h (y i-l)) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (U : Subgroup G) (a : G ≃ₜ G) (K : Set G),
      (∀ g h, a (g*h)=a g*a h) → IsCompact K → IsOpen (U:Set G) →
      IsCompact (U:Set G) → (∀ g ∈ U, a g ∈ U) →
      (∀ g ∈ K, Filter.Tendsto (fun n => a^[n] g) Filter.atTop (nhds 1)) →
      ∃ N : Subgroup G, IsOpen (N:Set G) ∧ IsCompact (N:Set G) ∧ K ⊆ N) ∧
    ∀ (A : Type) [Semiring A] (n : ℕ) (w z : Fin n → ℝ) (h : ℝ)
      (p q e : A) (r : Fin n → A),
      (∀ i, 0 ≤ w i) → (∑ i, w i)=1 → (∑ i, w i*z i)<h →
      q*p=q → (∀ i, z i < h → q*r i=0 ∧ p*r i*e=p*e) →
      (∃ i, z i<h) ∧ q*e=0)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r L l σ E J pos wt e hL hl hw hs ht
    have expand (a : Fin r → ℤ) : a = ∑ i, a i • E i := by
      ext j
      simp [Finset.sum_apply, E]
    have small (a) (ha : pos a) (h : wt a ≤ L) : J a := by
      intro j hj
      by_contra hn
      have hj' : (1:ℝ) ≤ a j := by exact_mod_cast (show 1 ≤ a j by have := ha j; omega)
      have bound : (a j:ℝ)*l j ≤ wt a :=
        Finset.single_le_sum (f := fun i => (a i:ℝ)*l i)
          (fun i _ => mul_nonneg (by exact_mod_cast ha i) (hl i)) (Finset.mem_univ j)
      nlinarith [hl j]
    have preserve (f : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))
        (hf : ∀ a, wt (f a) = wt a) (sign : ∀ i, pos (f (E i)) ∨ pos (-f (E i)))
        (a) (ha : J a) : J (f a) := by
      intro j hj
      rw [expand a, map_sum, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul, Pi.smul_apply]
      by_cases hi : L < l i
      · simp [ha i hi]
      have hv : wt (f (E i)) = l i := by rw [hf]; simp [wt, E]
      suffices f (E i) j = 0 by simp [this]
      rcases sign i with hp | hp
      · exact small _ hp (hv.le.trans (le_of_not_gt hi)) j hj
      have neg : wt (-f (E i)) = -wt (f (E i)) := by simp [wt, Finset.sum_neg_distrib]
      simpa using small _ hp (by rw [neg, hv]; linarith [hl i]) j hj
    have hj (a) : J (σ a) ↔ J a := by
      refine ⟨fun h => ?_, preserve σ hw hs a⟩
      simpa using preserve σ.symm (fun x => by simpa using (hw (σ.symm x)).symm) ht _ h
    refine ⟨?_, hj, ?_, ?_⟩
    · intro a ha
      unfold e wt
      rw [Int.cast_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have hi : (0:ℝ) ≤ a i := by exact_mod_cast ha i
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left h.le hi
      · simpa using mul_nonneg hi (hl i)
    · intro a ha hn h
      refine ⟨h.resolve_right (fun hp => hn (small a ha ?_)), mt (hj a).mp hn⟩
      rw [← hw]
      apply le_trans _ hL
      apply Finset.sum_nonpos
      intro i _
      apply mul_nonpos_of_nonpos_of_nonneg _ (hl i)
      exact_mod_cast (show σ a i ≤ 0 by simpa using hp i)
    · intro w p he hJ hp a
      have cut (i) : J (E i) ↔ ¬ L < l i := by
        constructor
        · intro h hi
          simpa [E] using h i hi
        · intro h j hj
          exact if_neg (by rintro rfl; contradiction)
      have same (i) : L < l (p i) ↔ L < l i := by
        apply not_iff_not.mp
        rw [← cut, ← cut, ← hp, hJ, hj]
      have coord (i) : w (σ a) (p i) = a i := by
        conv_lhs => rw [expand a, map_sum, map_sum, Finset.sum_apply]
        simp only [map_smul, hp, Pi.smul_apply]
        simp [E, p.injective.eq_iff]
      rw [← he]
      unfold e
      rw [← Equiv.sum_comp p]
      simp only [same, coord]
  · intro Γ A B _ _ _ _ _ _ π e hp he hx
    obtain ⟨n, hn, x, hx⟩ := hx
    refine ⟨Fintype.card Γ * n, Nat.mul_pos Fintype.card_pos hn, ∑ g : Γ, g • x, ?_, ?_⟩
    · rw [map_sum, mul_smul]
      have aux (g : Γ) : π (g • x) = n • e := by rw [hp, hx, smul_comm, he]
      simp [aux]
    · intro g
      rw [Finset.smul_sum]
      simp only [smul_smul]
      exact Equiv.sum_comp (Equiv.mulLeft g) (fun i => i • x)
  · intro r m W _ _ u β s cor ip dom sep perm fixed refln path
    have inv (g) (x y) : ip (u g x) (u g y) = ip x y := by
      obtain ⟨p, hp⟩ := perm g
      simp only [ip, hp]
      exact Equiv.sum_comp p (fun j => β j x * β j y)
    have sub (x y z : Fin r → ℝ) (t : ℝ) :
        ip x (y - t • z) = ip x y - t * ip x z := by
      simp only [ip, map_sub, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have sym (x y) : ip x y = ip y x := by simp [ip, mul_comm]
    have sums {α : Type} [Fintype α] (x) (f : α → Fin r → ℝ) :
        ip x (∑ i, f i) = ∑ i, ip x (f i) := by
      simp only [ip, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
    have chamber (x y) (hx : dom x) (hy : dom y) :
        (∀ g, ip x (u g y) ≤ ip x y) ∧ 0 ≤ ip x y := by
      have hc (i) : 0 ≤ ip x (cor i) := by
        have eq := inv (s i) x x
        rw [refln, sub, sym _ x, sub, sym (x - x i • cor i) (cor i), sub, sym (cor i) x] at eq
        have nn : 0 ≤ ip (cor i) (cor i) :=
          Finset.sum_nonneg fun j _ => mul_self_nonneg _
        rcases (hx i).eq_or_lt with h | h
        · let z : Fin r → ℝ := fun _ => 1
          have hz := inv (s i) x z
          rw [refln, ← h, zero_smul, sub_zero, refln, sub] at hz
          change ip x z - 1 * ip x (cor i) = ip x z at hz
          linarith
        · by_contra! hn
          nlinarith [mul_neg_of_pos_of_neg h hn, mul_nonneg (sq_nonneg (x i)) nn]
      have bound (g) : ip x (u g y) ≤ ip x y := by
        obtain ⟨n,w,a,h0,hn,step⟩ := path g
        have aux (k : ℕ) (hk : k ≤ n) : ip x (u (w k) y) ≤ ip x y := by
          induction k with
          | zero => simp [h0]
          | succ k ih =>
            obtain ⟨hw,c,hc',he⟩ := step k hk
            rw [hw, map_mul, Module.End.mul_apply, refln, map_sub, map_smul, he, sub, sums]
            apply le_trans (sub_le_self _ (mul_nonneg (hy _) _)) (ih (by omega))
            apply Finset.sum_nonneg
            intro i _
            have eq : ip x (c i • cor i) = c i * ip x (cor i) := by
              simp only [ip, map_smul, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [eq]
            exact mul_nonneg (hc' i) (hc i)
        rw [← hn]
        exact aux n le_rfl
      refine ⟨bound, ?_⟩
      have zero := fixed (∑ g, u g y) (by
        intro g
        rw [map_sum]
        simpa only [Equiv.coe_mulLeft, map_mul, Module.End.mul_apply] using
          Equiv.sum_comp (Equiv.mulLeft g) (fun i => u i y))
      have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => bound g)
      rw [← sums, zero] at h
      have hh : 0 ≤ (Fintype.card W : ℝ) * ip x y := by simpa [ip] using h
      exact nonneg_of_mul_nonneg_right hh (by positivity)
    refine ⟨?_, inv, chamber, ?_⟩
    · intro x hx
      obtain ⟨j,hj⟩ := not_forall.mp (mt (sep x) hx)
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
        ⟨j, Finset.mem_univ _, mul_self_pos.mpr hj⟩
    · intro l e L he hd
      have h := (chamber e _ he hd).2
      rwa [sub, sym e l, sub_nonneg] at h
  · intro m D I _ y e ip phi h hD he
    have hd : (0:ℝ) < D := by exact_mod_cast hD
    have scalar (x v : ℝ) : ∃ s : ℝ, s ≤ 2*x*v + |v|/D ∧
        ∀ᶠ t in 𝓝[>] (0:ℝ), phi (x+t*v) = phi x + s*t := by
      let k := ⌊(D:ℝ)*x⌋
      have lo : (k:ℝ) ≤ D*x := Int.floor_le _
      have hi : (D:ℝ)*x < k+1 := Int.lt_floor_add_one _
      have cont : Continuous (fun t : ℝ => (D:ℝ)*(x+t*v)) := by fun_prop
      have near (a b : ℝ) (ha : a < D*x) (hb : (D:ℝ)*x < b) :
          ∀ᶠ t in 𝓝[>] (0:ℝ), a < (D:ℝ)*(x+t*v) ∧ (D:ℝ)*(x+t*v) < b :=
        (cont.continuousWithinAt : ContinuousWithinAt (fun t : ℝ => (D:ℝ)*(x+t*v)) (Set.Ioi 0) 0).eventually
          (Ioo_mem_nhds (by simpa using ha) (by simpa using hb))
      by_cases bad : (D:ℝ)*x = k ∧ v < 0
      · obtain ⟨hk,hv⟩ := bad
        refine ⟨(2*(k:ℝ)-1)*v/D, ?_, ?_⟩
        · rw [abs_of_neg hv]
          field_simp
          nlinarith [congrArg (fun z : ℝ => z * v) hk]
        filter_upwards [near (k-1) (k+1) (by linarith) hi, self_mem_nhdsWithin] with t ht ht'
        change 0 < t at ht'
        have hf : ⌊(D:ℝ)*(x+t*v)⌋ = k-1 := by
          apply Int.floor_eq_iff.mpr
          push_cast
          constructor
          · exact ht.1.le
          · nlinarith [mul_neg_of_pos_of_neg hd (mul_neg_of_pos_of_neg ht' hv)]
        unfold phi
        dsimp only
        rw [hf]
        change _ = ((k:ℝ)^2+(2*(k:ℝ)+1)*((D:ℝ)*x-k))/(D:ℝ)^2 + _
        push_cast
        field_simp
        linear_combination -2 * hk
      refine ⟨(2*(k:ℝ)+1)*v/D, ?_, ?_⟩
      · rcases le_total 0 v with hv | hv
        · rw [abs_of_nonneg hv]
          field_simp
          nlinarith [mul_le_mul_of_nonneg_right lo hv]
        · rw [abs_of_nonpos hv]
          field_simp
          nlinarith [mul_le_mul_of_nonpos_right hi.le hv]
      have low : ∀ᶠ t in 𝓝[>] (0:ℝ), (k:ℝ) ≤ D*(x+t*v) := by
        rcases lo.eq_or_lt with eq | lt
        · have hv : 0 ≤ v := le_of_not_gt fun h => bad ⟨eq.symm,h⟩
          filter_upwards [self_mem_nhdsWithin] with t ht
          change 0 < t at ht
          exact lo.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg ht.le hv)) hd.le)
        · filter_upwards [near k (k+1) lt hi] with t ht using ht.1.le
      filter_upwards [near (k-1) (k+1) (by linarith) hi, low] with t ht ht'
      have hf : ⌊(D:ℝ)*(x+t*v)⌋ = k := Int.floor_eq_iff.mpr ⟨ht', ht.2⟩
      unfold phi
      dsimp only
      rw [hf]
      change _ = ((k:ℝ)^2+(2*(k:ℝ)+1)*((D:ℝ)*x-k))/(D:ℝ)^2 + _
      field_simp
      ring
    have large (i : I) : ∀ᶠ L : ℝ in atTop,
        2*ip (y i) (e i)-2*L*ip (e i) (e i)+(∑ j, |e i j|)/D < 0 := by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp (he i)
      change e i j ≠ 0 at hj
      have hp : 0 < ip (e i) (e i) := Finset.sum_pos' (fun k _ => mul_self_nonneg _)
        ⟨j, Finset.mem_univ _, mul_self_pos.mpr hj⟩
      filter_upwards [eventually_gt_atTop ((2*ip (y i) (e i)+(∑ j, |e i j|)/D) /
        (2*ip (e i) (e i)))] with L hL
      linarith [(div_lt_iff₀ (by positivity : 0 < 2*ip (e i) (e i))).mp hL]
    obtain ⟨C,hC⟩ := eventually_atTop.1 (eventually_all.mpr large)
    refine ⟨C, ?_⟩
    intro i L hL l hl b
    have hb : b < 0 := hC L hL i
    choose s hs ht using fun j => scalar (y i j-l j) (e i j)
    have bound : ∑ j, s j ≤ b := by
      apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs j))
      have calcSum : (∑ j, (2*(y i j-l j)*e i j + |e i j|/D)) =
          2*ip (y i) (e i) - 2*ip l (e i) + (∑ j, |e i j|)/D := by
        unfold ip
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [calcSum]
      unfold b
      linarith
    refine ⟨hb, ∑ j, s j, bound, ?_⟩
    obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_all.mpr ht)
    refine ⟨δ,hδ,?_⟩
    intro t ht0 htδ
    have eq : h (y i-l+t • e i) = h (y i-l)+(∑ j, s j)*t := by
      unfold h
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hsub (show t ∈ Set.Ioo 0 δ from ⟨ht0,htδ⟩) j
    exact ⟨eq, eq.trans_lt (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (bound.trans_lt hb) ht0))⟩
  · intro G _ _ _ U a K hm hk ho hc hu ht
    let V := fun n : ℕ => a^[n] ⁻¹' (U : Set G)
    have mono : Monotone V := monotone_nat_of_le_succ fun n x hx => by
      change a^[n+1] x ∈ U
      rw [Function.iterate_succ_apply']
      exact hu _ hx
    obtain ⟨n,hn⟩ := hk.elim_directed_cover V
      (fun i => ho.preimage (a.continuous.iterate i))
      (fun x hx => by
        obtain ⟨i,hi⟩ := ((ht x hx).eventually (ho.mem_nhds U.one_mem)).exists
        exact Set.mem_iUnion.mpr ⟨i,hi⟩) mono.directed_le
    have mul (k : ℕ) (x y : G) : a^[k] (x*y) = a^[k] x * a^[k] y := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply', ih, hm]
    let g : G →* G := MonoidHom.mk' (a^[n]) (mul n)
    have compact (k : ℕ) : IsCompact (a^[k] ⁻¹' (U : Set G)) := by
      induction k with
      | zero => exact hc
      | succ k ih =>
        rw [Function.iterate_succ, Set.preimage_comp]
        simpa only [Homeomorph.image_symm] using ih.image a.symm.continuous
    exact ⟨U.comap g, ho.preimage (a.continuous.iterate n), compact n, hn⟩
  · intro A _ n w z h p q e r hw hs hz hp hr
    have ex : ∃ i, z i < h := by
      by_contra! hn
      have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        mul_le_mul_of_nonneg_left (hn i) (hw i))
      rw [← Finset.sum_mul, hs, one_mul] at hle
      exact hz.not_ge hle
    obtain ⟨i,hi⟩ := ex
    obtain ⟨hq,he⟩ := hr i hi
    refine ⟨⟨i,hi⟩, ?_⟩
    have eq := congrArg (fun x => q*x) he
    simpa only [← mul_assoc, hp, hq, zero_mul] using eq.symm
