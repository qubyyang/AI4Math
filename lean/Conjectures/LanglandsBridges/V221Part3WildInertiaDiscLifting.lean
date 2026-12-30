import Mathlib

open Polynomial

private theorem wildPeriod {p s d : ℕ} (hp : p.Prime) {k : Type} [Field k] [CharP k p]
    {α β : k} (hb : β ≠ 0) (hβ : β^(p^s) = β) (ha : α^(p^s) = α+β)
    (hd : α^((p^s)^d) = α) : p ∣ d := by
  letI : Fact p.Prime := ⟨hp⟩
  let F := iterateFrobenius k p s
  have fa : F α = α + β := ha
  have fb : F β = β := hβ
  have step (n : ℕ) : α^((p^s)^n) = α + (n : k)*β := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, ih]
      change F (α + (n : k)*β) = _
      rw [map_add, map_mul, map_natCast, fa, fb, Nat.cast_succ]
      ring
  rw [step] at hd
  exact (CharP.cast_eq_zero_iff k p d).mp
    ((mul_eq_zero.mp (add_eq_left.mp hd)).resolve_right hb)

open Submodule Ideal in
private theorem discComplete {B : Type} [CommRing B] (π : B)
    (sep : ∀ x : B, (∀ n : ℕ, π^n ∣ x) → x = 0)
    (lim : ∀ c : ℕ → B, ∃ x, ∀ n : ℕ, π^n ∣ x-∑ m ∈ Finset.range n, π^m*c m) :
    IsAdicComplete (Ideal.span {π}) B := by
  rw [isAdicComplete_iff, isHausdorff_iff, isPrecomplete_iff]
  simp only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, sub_zero]
  refine ⟨sep, ?_⟩
  intro f hf
  have diff (n : ℕ) : π^n ∣ f (n+1) - f n := by
    simpa using dvd_neg.mpr (hf (Nat.le_succ n))
  choose c hc using diff
  obtain ⟨x,hx⟩ := lim c
  refine ⟨f 0 + x, fun n => ?_⟩
  have hs : ∑ m ∈ Finset.range n, π^m*c m = f n - f 0 := by
    simp_rw [← hc]
    exact Finset.sum_range_sub f n
  specialize hx n
  rw [hs] at hx
  rw [show f n - (f 0 + x) = -(x - (f n - f 0)) by ring]
  exact dvd_neg.mpr hx

private theorem discDivision {B L : Type} [CommRing B] [IsDomain B] [Field L]
    (π : B) (red : B →+* L) (hr : ∀ x, red x = 0 ↔ π ∣ x)
    [IsAdicComplete (Ideal.span {π}) B]
    (u : Polynomial B) (hm : u.Monic) (hu : u.map red = X^u.natDegree)
    (g : PowerSeries B) :
    ∃! c : Fin u.natDegree → B, u.eval₂ PowerSeries.C PowerSeries.X ∣
      g - ∑ m, PowerSeries.C (c m) * PowerSeries.X^m.val := by
  classical
  let I : Ideal B := Ideal.span {π}
  have hn : (1 : B) ∉ I := by
    rw [show I = Ideal.span {π} from rfl, Ideal.mem_span_singleton, ← hr, map_one]
    exact one_ne_zero
  have hd : u.IsDistinguishedAt I := by
    refine ⟨⟨?_⟩, hm⟩
    intro n h
    rw [show I = Ideal.span {π} from rfl, Ideal.mem_span_singleton, ← hr,
      ← coeff_map, hu, coeff_X_pow, if_neg h.ne]
  have he : u.natDegree = ((u : PowerSeries B).map (Ideal.Quotient.mk I)).order.toNat := by
    simpa using congrArg ENat.toNat (hd.coe_natDegree_eq_order_map u 1
      (by simpa using hn) (by simp))
  let H := hd.isWeierstrassDivisorAt'
  have div := H.isWeierstrassDivisionAt_div_mod g
  let n := u.natDegree
  let ps := fun c : Fin n → B => PowerSeries.mk fun i => if h : i < n then c ⟨i,h⟩ else 0
  let remd := fun c => PowerSeries.trunc n (ps c)
  have rep (c : Fin n → B) : (remd c : PowerSeries B) =
      ∑ m : Fin n, PowerSeries.C (c m) * PowerSeries.X^m.val := by
    unfold remd
    rw [← Polynomial.eval₂_C_X_eq_coe, PowerSeries.eval₂_trunc_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range]
    simp [ps]
  have co (c : Fin n → B) (m : Fin n) : (remd c).coeff m.val = c m := by
    simp [remd, PowerSeries.coeff_trunc, ps]
  let c : Fin n → B := fun i => (H.mod g).coeff i.val
  have eqr : remd c = H.mod g := by
    ext i
    by_cases hi : i < n
    · exact co c ⟨i,hi⟩
    · have hdeg := div.degree_lt
      rw [← he] at hdeg
      have hz : (H.mod g).coeff i = 0 :=
        coeff_eq_zero_of_degree_lt (hdeg.trans_le (WithBot.coe_le_coe.mpr (le_of_not_gt hi)))
      simp [remd, PowerSeries.coeff_trunc, hi, hz]
  rw [Polynomial.eval₂_C_X_eq_coe]
  refine ⟨c, ⟨H.div g, ?_⟩, ?_⟩
  · rw [← rep c, eqr, sub_eq_iff_eq_add]
    exact div.eq_mul_add
  · intro c' hc'
    rw [← rep c'] at hc'
    obtain ⟨q,hq⟩ := hc'
    have eq := (H.eq_of_mul_add_eq_mul_add
      (show (remd c').degree < _ from (PowerSeries.degree_trunc_lt (ps c') n).trans_eq
        (congrArg (fun m : ℕ => (m : WithBot ℕ)) he))
      div.degree_lt ((sub_eq_iff_eq_add.mp hq).symm.trans div.eq_mul_add)).2
    funext m
    exact (co c' m).symm.trans (congrArg (fun r : Polynomial B => r.coeff m.val) eq)

private theorem ramChain {I : Type} (B : I → Type) [∀ i, CommRing (B i)] (π : ∀ i, B i)
    (i j : I) :
    let step := fun i j =>
      ∃ b : B i →+* B j, Function.Injective b ∧ π j ∣ b (π i) ∧
        (∀ x, ∃ y, π j ∣ x-b y) ∧
        ∃ (n : ℕ) (w : Fin n → B j), ∀ x : B j,
          ∃ a : Fin n → B i, x = ∑ m, b (a m) * w m
    Relation.ReflTransGen step i j → step i j := by
  classical
  intro step hist
  induction hist with
  | refl =>
    refine ⟨RingHom.id _, Function.injective_id, dvd_refl _, fun x => ⟨x, by simp⟩,
      1, fun _ => 1, fun x => ⟨fun _ => x, by simp⟩⟩
  | @tail j k _ hjk ih =>
    obtain ⟨b,bi,bp,br,n,w,bw⟩ := ih
    obtain ⟨c,ci,cp,cr,m,z,cz⟩ := hjk
    refine ⟨c.comp b, ci.comp bi, cp.trans (map_dvd c bp), ?_, ?_⟩
    · intro x
      obtain ⟨y,hy⟩ := cr x
      obtain ⟨u,hu⟩ := br y
      refine ⟨u, ?_⟩
      have hv := cp.trans (map_dvd c hu)
      rw [map_sub] at hv
      change π k ∣ x - c (b u)
      rw [show x - c (b u) = (x - c y) + (c y - c (b u)) by ring]
      exact dvd_add hy hv
    · let E := Fintype.equivFin (Fin m × Fin n)
      refine ⟨Fintype.card (Fin m × Fin n), fun r => c (w (E.symm r).2) * z (E.symm r).1, ?_⟩
      intro x
      obtain ⟨y,hy⟩ := cz x
      choose a ha using fun r => bw (y r)
      refine ⟨fun r => a (E.symm r).1 (E.symm r).2, ?_⟩
      rw [← Equiv.sum_comp E, Fintype.sum_prod_type, hy]
      simp only [Equiv.symm_apply_apply, RingHom.comp_apply, ha, map_sum, map_mul,
        Finset.sum_mul, mul_assoc]

private theorem wildCorrect {Q : Type} [Group Q] (A N M : Subgroup Q)
    (hn : N.Normal) (hm : M.Normal)
    (comm : ∀ x ∈ A, ∀ y ∈ N, x*y*x⁻¹*y⁻¹ ∈ M)
    (u v w t a b c : Q) (hu : u*t⁻¹ ∈ A) (hb : b ∈ N)
    (he : a*t*b*t⁻¹*(u*v*w⁻¹)*c⁻¹ ∈ M) :
    a*u*(b*v)*(c*w)⁻¹ ∈ M := by
  have hc := comm _ hu _ (hn.conj_mem _ hb t)
  have hx := M.mul_mem (hm.conj_mem _ hc a) he
  rw [show a*u*(b*v)*(c*w)⁻¹ =
    a * ((u*t⁻¹)*(t*b*t⁻¹)*(u*t⁻¹)⁻¹*(t*b*t⁻¹)⁻¹) * a⁻¹ *
      (a*t*b*t⁻¹*(u*v*w⁻¹)*c⁻¹) by group]
  exact hx

private theorem wildLayer {q u w b r : ℚ} (hq : 1 < q) (hb : b = q*w)
    (hr : r ≤ b) (hu : u ≠ w) (he : min (q*u) (u+(q-1)*w) = r) :
    r ≠ b ∧ r / q = u := by
  have h : u < w := by
    rcases hu.lt_or_gt with h|h
    · exact h
    · have : b < min (q*u) (u+(q-1)*w) := by
        apply lt_min
        · rw [hb]
          exact mul_lt_mul_of_pos_left h (by linarith)
        · linarith
      exact False.elim ((not_lt_of_ge hr) (this.trans_eq he))
  rw [min_eq_left (by nlinarith [mul_pos (sub_pos.mpr hq) (sub_pos.mpr h)] :
    q*u ≤ u+(q-1)*w)] at he
  have qpos : 0 < q := by linarith
  rw [← he, hb]
  exact ⟨(mul_lt_mul_of_pos_left h qpos).ne, mul_div_cancel_left₀ _ qpos.ne'⟩

private theorem killWild (p : ℕ) (k : Type) [Field k] [CharP k p]
    (I S : Type) [Preorder I] (hp : p.Prime) :
        ∀ (X J : I → S → Type) [∀ i v, Zero (X i v)]
          (res : ∀ i v, X i v → J i v → ZMod p × ZMod p)
          (ord : ∀ i v, J i v → ℚ)
          (tr : ∀ i j : I, i ≤ j → ∀ v, X i v → X j v),
          let ok := fun i v x => ∀ y, (res i v x y).2 = 0 ∧
            (ord i v y = 0 → (res i v x y).1 = 0)
          let supp := fun i v x => {y | res i v x y ≠ 0}
          let bad := fun i v x => ord i v '' supp i v x
          (∀ i v x, (supp i v x).Finite ∧
            (x = 0 ↔ bad i v x = ∅) ∧
            (ok i v x → ∀ y ∈ supp i v x, 0 < ord i v y)) →
          (∀ i v x, tr i i le_rfl v x = x) →
          (∀ i j m : I, ∀ (a : i ≤ j) (b : j ≤ m) v x,
            tr j m b v (tr i j a v x) = tr i m (le_trans a b) v x) →
          (∀ i v (Y : Set (J i v)), Y.Finite → ∃ j, ∃ e : i ≤ j,
            ∀ x, supp i v x ⊆ Y → ok j v (tr i j e v x)) →
          (∀ i v (Y : Set (J i v)) (b : ℚ), Y.Finite → 0 < b →
            ∃ j, ∃ e : i ≤ j, ∃ (s : ℕ) (w : ℚ) (f : J j v → J i v),
              0 < s ∧ b = (p:ℚ)^s*w ∧ Function.Surjective f ∧
              (∀ x, ok i v x → ok j v (tr i j e v x)) ∧
              ∀ y, ∃ d a : ℕ, 0 < d ∧ 0 < a ∧
                (∀ x, ok i v x → res j v (tr i j e v x) y =
                  (a*d) • res i v x (f y)) ∧
                (f y ∈ Y → 0 < ord i v (f y) →
                  let q := (p:ℚ)^s
                  let u := ord j v y
                  let l := min (q*u) (u+(q-1)*w)
                  l ≤ ord i v (f y) ∧ (u ≠ w → l = ord i v (f y)) ∧
                  (u = w → ∃ α β : k, β ≠ 0 ∧ β^(p^s) = β ∧
                    α^(p^s) = α+β ∧ α^((p^s)^d) = α))) →
          ∀ i v x, ∃ j, ∃ e : i ≤ j, tr i j e v x = 0 := by
  classical
  intro X J zX res ord tr ok supp bad hs tid tc clearInertia raiseLayer
  have descend (n : ℕ) : ∀ i v x, ok i v x → (bad i v x).ncard ≤ n →
      ∃ j, ∃ e : i ≤ j, tr i j e v x = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i v x hx hn
      by_cases hz : x = 0
      · exact ⟨i, le_rfl, (tid i v x).trans hz⟩
      obtain ⟨fin,empty,pos⟩ := hs i v x
      have finiteBad : (bad i v x).Finite := fin.image (ord i v)
      have ne := Set.nonempty_iff_ne_empty.mpr (mt empty.mpr hz)
      obtain ⟨b,hbf,hmax⟩ := finiteBad.toFinset.exists_max_image id
        (by obtain ⟨r,hr⟩ := ne; exact ⟨r,finiteBad.mem_toFinset.mpr hr⟩)
      have hb : b ∈ bad i v x := finiteBad.mem_toFinset.mp hbf
      have bp : 0 < b := by
        obtain ⟨y,hy,rfl⟩ := hb
        exact pos hx y hy
      obtain ⟨j,e,s,w,f,hs',hw,_,pres,localData⟩ := raiseLayer i v _ b fin bp
      let T := bad i v x \ {b}
      have subT : T ⊆ bad i v x := fun _ h => h.1
      have ft : T.Finite := finiteBad.subset subT
      have lt : T.ncard < (bad i v x).ncard :=
        Set.ncard_lt_ncard ⟨subT, fun sub => (sub hb).2 rfl⟩ finiteBad
      let q := (p : ℚ)^s
      have hq : 1 < q := one_lt_pow₀ (by exact_mod_cast hp.one_lt : (1 : ℚ) < p) hs'.ne'
      have sub : bad j v (tr i j e v x) ⊆ (fun r => r / q) '' T := by
        rintro _ ⟨y,hy,rfl⟩
        change res j v (tr i j e v x) y ≠ 0 at hy
        obtain ⟨d,a,_,_,val,layer⟩ := localData y
        rw [val x hx] at hy
        have mem : f y ∈ supp i v x := by
          change res i v x (f y) ≠ 0
          intro zero
          exact hy (by rw [zero, smul_zero])
        obtain ⟨_,eq,crit⟩ := layer mem (pos hx _ mem)
        have nw : ord j v y ≠ w := by
          intro he
          obtain ⟨α,β,hβ,hfix,hadd,hend⟩ := crit he
          have hd := wildPeriod (s := s) (d := d) hp hβ hfix hadd hend
          have cast : ((a*d : ℕ) : ZMod p) = 0 :=
            (CharP.cast_eq_zero_iff (ZMod p) p _).mpr (dvd_mul_of_dvd_right hd a)
          apply hy
          have zero (z : ZMod p) : (a*d) • z = 0 := by
            rw [nsmul_eq_mul, cast, zero_mul]
          exact Prod.ext (zero (res i v x (f y)).1) (zero (res i v x (f y)).2)
        have old : ord i v (f y) ∈ bad i v x := ⟨_,mem,rfl⟩
        have h := wildLayer hq hw (show ord i v (f y) ≤ b from
          hmax _ (finiteBad.mem_toFinset.mpr old)) nw (eq nw)
        exact ⟨ord i v (f y),⟨old,h.1⟩,h.2⟩
      have smaller : (bad j v (tr i j e v x)).ncard ≤ T.ncard :=
        (Set.ncard_le_ncard sub (ft.image (fun r => r / q))).trans (Set.ncard_image_le ft)
      obtain ⟨m,u,hm⟩ := ih T.ncard (lt.trans_le hn) j v _ (pres x hx) smaller
      exact ⟨m,e.trans u,(tc i j m e u v x).symm.trans hm⟩
  intro i v x
  obtain ⟨j,e,hj⟩ := clearInertia i v _ (hs i v x).1
  obtain ⟨m,u,hm⟩ := descend _ j v _ (hj x (Set.Subset.refl _)) le_rfl
  exact ⟨m,e.trans u,(tc i j m e u v x).symm.trans hm⟩

private theorem wildDisc {B G H Q : Type} [CommRing B] [IsDomain B]
    [Group G] [Group H] [Group Q] [TopologicalSpace G] [TopologicalSpace Q]
    (π₀ : B) (a : H →* G) (σ : H →* Q) (t : G → Q) (P : Subgroup Q)
    (f : G →* Q) (cf : Continuous f) (sf : Function.Surjective f)
    (fa : f.comp a = σ) (ft : ∀ x, f x * (t x)⁻¹ ∈ P) :
            ∀ (K L : Type) [Field K] [Field L]
              (k₀ : B →+* K) (red : B →+* L),
              let A := Polynomial B
              let good := fun u : A => u.Monic ∧
                u.map red = Polynomial.X ^ u.natDegree ∧
                ∀ x : K, (u.eval₂ k₀ x = 0 → (Polynomial.derivative u).eval₂ k₀ x ≠ 0)
              let disc := fun u : A => good u ∧ Polynomial.X ∣ u
              ∀ (D : A → Type) [∀ u, Group (D u)]
                [∀ u, TopologicalSpace (D u)] [∀ u, T2Space (D u)]
                (π : ∀ u, G →* D u)
                (Y C : Type) [Group Y] [Group C] (q : Q →* Y)
                (r : ∀ u, D u →* C) (w : C →* Y)
                (J : Type) (b : J → A) (U : J → Subgroup (G))
                (V : Subgroup (H)),
                V ≤ (σ).ker →
                CompactSpace (G) → T2Space (Q) →
                P ≤ q.ker →
                (∀ u, disc u → Function.Surjective (π u) ∧ Continuous (π u) ∧
                  (∀ x, q (t x) = w (r u (π u x))) ∧
                  ∀ N : Subgroup (G), N.Normal → V.map (a) ≤ N → IsClosed (N : Set (G)) →
                    (∀ y, ¬(b y ∣ u) → U y ≤ N) → (π u).ker ≤ N) →
                (∀ y, good (b y) ∧ (P = ⊥ → U y ≤ f.ker) ∧ (b y).eval₂ k₀ 0 ≠ 0) →
                (∀ y z, y ≠ z → ∀ x, (b y).eval₂ k₀ x = 0 →
                  (b z).eval₂ k₀ x ≠ 0) →
                {y | ¬ (U y ≤ f.ker)}.Finite →
                ∃ h : A, disc h ∧ (P = ⊥ → h = Polynomial.X) ∧
                  (∀ u : A, disc u → h ∣ u →
                    ∃ ψ : D u →* Q, Continuous ψ ∧ Function.Surjective ψ ∧
                      ψ.comp (π u) = f ∧
                      ψ.comp ((π u).comp (a)) = σ ∧
                      q.comp ψ = w.comp (r u)) ∧
                  ((∀ x : B, red x = 0 ↔ π₀ ∣ x) →
                    (∀ x : B, (∀ n : ℕ, π₀^n ∣ x) → x = 0) →
                    (∀ c : ℕ → B, ∃ x, ∀ n : ℕ,
                      π₀^n ∣ x-(∑ m ∈ Finset.range n, π₀^m*c m)) →
                    ∀ u : A, disc u → h ∣ u →
                      let z := (PowerSeries.X : PowerSeries B)
                      ∀ g : PowerSeries B, ∃! c : Fin u.natDegree → B,
                        u.eval₂ PowerSeries.C z ∣
                          g-∑ m, PowerSeries.C (c m) * z^m.val) := by
  classical
  intro K L _ _ k₀ red A good disc D _ _ _ π Y C _ _ q r w J b U V hV compact haus hP
    proj hb sep fin
  have build (s : Finset J) : ∃ h : A, disc h ∧ (s = ∅ → h = X) ∧
      (∀ y ∈ s, b y ∣ h) ∧
      ∀ y ∉ s, ∀ x, (b y).eval₂ k₀ x = 0 → h.eval₂ k₀ x ≠ 0 := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨X, ⟨⟨monic_X, by simp, by simp⟩, dvd_refl _⟩, fun _ => rfl,
        by simp, ?_⟩
      intro y _ x hx
      rw [eval₂_X]
      rintro rfl
      exact (hb y).2.2 hx
    | @insert y s hy ih =>
      obtain ⟨h,⟨⟨hm,hr,hs⟩,hd⟩,_,div,avoid⟩ := ih
      obtain ⟨bm,br,bs⟩ := (hb y).1
      refine ⟨b y * h, ⟨⟨bm.mul hm, ?_, ?_⟩, dvd_mul_of_dvd_right hd _⟩,
        by simp, ?_, ?_⟩
      · rw [Polynomial.map_mul, br, hr, bm.natDegree_mul hm, pow_add]
      · intro x hx
        rw [eval₂_mul] at hx
        rw [derivative_mul, eval₂_add, eval₂_mul, eval₂_mul]
        rcases mul_eq_zero.mp hx with h1|h2
        · rw [h1, zero_mul, add_zero]
          exact mul_ne_zero (bs x h1) (avoid y hy x h1)
        · rw [h2, mul_zero, zero_add]
          exact mul_ne_zero (fun h1 => avoid y hy x h1 h2) (hs x h2)
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact dvd_mul_right _ _
        · exact dvd_mul_of_dvd_right (div z hz) _
      · intro z hz x hx
        rw [eval₂_mul]
        exact mul_ne_zero (sep z y (fun e => hz (Finset.mem_insert.mpr (.inl e))) x hx)
          (avoid z (fun hzs => hz (Finset.mem_insert_of_mem hzs)) x hx)
  obtain ⟨h,hd,h0,div,_⟩ := build fin.toFinset
  refine ⟨h,hd,?_,?_,?_⟩
  · intro hp
    apply h0
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact (fin.mem_toFinset.mp hy) ((hb y).2.1 hp)
  · intro u hu hdu
    obtain ⟨sur,cont,compat,ker⟩ := proj u hu
    have incl : (π u).ker ≤ f.ker := by
      apply ker f.ker (by infer_instance)
      · rintro _ ⟨x,hx,rfl⟩
        change f.comp a x = 1
        rw [fa]
        exact hV hx
      · exact (isClosed_singleton (x := (1 : Q))).preimage cf
      · intro y hy
        by_contra bad
        exact hy ((div y (fin.mem_toFinset.mpr bad)).trans hdu)
    let ψ : D u →* Q := (π u).liftOfRightInverse (Function.surjInv sur)
      (Function.rightInverse_surjInv sur) ⟨f,incl⟩
    have eq : ψ.comp (π u) = f :=
      (π u).liftOfRightInverse_comp _ (Function.rightInverse_surjInv sur) ⟨f,incl⟩
    have ev (x : G) : ψ (π u x) = f x := DFunLike.congr_fun eq x
    refine ⟨ψ, ?_, ?_, eq, ?_, ?_⟩
    · apply (cont.isClosedMap.isQuotientMap cont sur).continuous_iff.mpr
      change Continuous (ψ.comp (π u))
      rwa [eq]
    · intro y
      obtain ⟨x,rfl⟩ := sf y
      exact ⟨_,ev x⟩
    · change (ψ.comp (π u)).comp a = σ
      rwa [eq]
    · ext y
      obtain ⟨x,rfl⟩ := sur y
      change q (ψ (π u x)) = w (r u (π u x))
      rw [ev, ← compat]
      have hx := MonoidHom.mem_ker.mp (hP (ft x))
      rw [map_mul, map_inv, mul_inv_eq_one] at hx
      exact hx
  · intro hr sepB lim u hu _ z g
    letI := discComplete π₀ sepB lim
    exact discDivision π₀ red hr u hu.1.1 hu.1.2.1 g

theorem Conjectures.LanglandsBridges.V221Part3WildInertiaDiscLifting : (by
  classical
  exact
    ∀ (p : ℕ) (k : Type) [Field k] [CharP k p]
      (I S : Type) [Preorder I] [Fintype S]
      (Base : I → Type) [∀ i, CommRing (Base i)] (ϖ : ∀ i, Base i)
      (R : I → S → Type) [∀ i v, CommRing (R i v)] [∀ i v, IsDomain (R i v)]
      (inc : ∀ i v, Base i →+* R i v)
      (Q : S → Type) [∀ v, Group (Q v)] [∀ v, TopologicalSpace (Q v)]
      [∀ v, IsTopologicalGroup (Q v)]
      (G H : I → S → Type) [∀ i v, Group (G i v)] [∀ i v, Group (H i v)]
      [∀ i v, TopologicalSpace (G i v)]
      (a : ∀ i v, H i v →* G i v) (σ : ∀ i v, H i v →* Q v)
      (g : ∀ i j : I, i ≤ j → ∀ v, G j v →* G i v)
      (h : ∀ i j : I, i ≤ j → ∀ v, H j v →* H i v)
      (P : ∀ v, ℕ → Subgroup (Q v)) (d l : S → ℕ)
      (t : ∀ i v, G i v → Q v),
      let ram := fun i j =>
        ∃ b : Base i →+* Base j, Function.Injective b ∧ ϖ j ∣ b (ϖ i) ∧
          (∀ x, ∃ y, ϖ j ∣ x-b y) ∧
          ∃ (n : ℕ) (w : Fin n → Base j), ∀ x : Base j,
            ∃ a : Fin n → Base i, x = ∑ m, b (a m) * w m
      let rel := fun i v n (u : G i v → Q v) =>
        Continuous u ∧ (∀ x, u x * (t i v x)⁻¹ ∈ P v 0) ∧
        (∀ x y, u x * u y * (u (x*y))⁻¹ ∈ P v n) ∧
        (∀ b, σ i v b * (u (a i v b))⁻¹ ∈ P v n)
      let W := fun i v => (G i v → G i v → Q v) × (H i v → Q v)
      let err := fun i v (u : G i v → Q v) =>
        ((fun x y => u x*u y*(u (x*y))⁻¹),fun b => σ i v b*(u (a i v b))⁻¹)
      let pull := fun i j e v (z : W i v) =>
        ((fun x y => z.1 (g i j e v x) (g i j e v y)),z.2 ∘ h i j e v)
      ∀ (F : ∀ i v, ℕ → ℕ → Set (W i v)),
        p.Prime →
        (∀ i j, i ≤ j → Relation.ReflTransGen ram i j) →
        (∀ i v, Function.Surjective (σ i v) ∧ rel i v 0 (t i v)) →
        (∀ v, P v (d v) = ⊥ ∧ ∀ n, (P v n).Normal ∧
          P v (n+1) ≤ P v n ∧
          ∀ x ∈ P v 0, ∀ y ∈ P v n, x*y*x⁻¹*y⁻¹ ∈ P v (n+1)) →
        (∀ i j e v, Continuous (g i j e v) ∧
          (a i v).comp (h i j e v) = (g i j e v).comp (a j v) ∧
          (σ i v).comp (h i j e v) = σ j v ∧
          ∀ x, t i v (g i j e v x) * (t j v x)⁻¹ ∈ P v 0) →
        (∀ i v (x : G i v), g i i le_rfl v x = x) →
        (∀ i v (x : H i v), h i i le_rfl v x = x) →
        (∀ i j r : I, ∀ (e : i ≤ j) (u : j ≤ r) v z,
          pull j r u v (pull i j e v z) = pull i r (le_trans e u) v z) →
        (∀ i v n f, rel i v n f → err i v f ∈ F i v n (l v)) →
        (∀ i v n, F i v n 0 =
          {z | ∃ c : G i v → Q v, Continuous c ∧ (∀ x, c x ∈ P v n) ∧
            (∀ x y, c x*t i v x*c y*(t i v x)⁻¹*z.1 x y*(c (x*y))⁻¹ ∈ P v (n+1)) ∧
            (∀ b, z.2 b * (c (a i v b))⁻¹ ∈ P v (n+1))}) →
        ∀ (X J : I → S → Type) [∀ i v, Zero (X i v)]
          (res : ∀ i v, X i v → J i v → ZMod p × ZMod p)
          (ord : ∀ i v, J i v → ℚ)
          (tr : ∀ i j : I, i ≤ j → ∀ v, X i v → X j v),
          let ok := fun i v x => ∀ y, (res i v x y).2 = 0 ∧
            (ord i v y = 0 → (res i v x y).1 = 0)
          let supp := fun i v x => {y | res i v x y ≠ 0}
          let bad := fun i v x => ord i v '' supp i v x
          (∀ i v x, (supp i v x).Finite ∧
            (x = 0 ↔ bad i v x = ∅) ∧
            (ok i v x → ∀ y ∈ supp i v x, 0 < ord i v y)) →
          (∀ i v x, tr i i le_rfl v x = x) →
          (∀ i j m : I, ∀ (a : i ≤ j) (b : j ≤ m) v x,
            tr j m b v (tr i j a v x) = tr i m (le_trans a b) v x) →
          (∀ i v n r z, z ∈ F i v n (r+1) →
            ∃ x, ∀ j e, tr i j e v x = 0 → pull i j e v z ∈ F j v n r) →
          (∀ i v (Y : Set (J i v)), Y.Finite → ∃ j, ∃ e : i ≤ j,
            ∀ x, supp i v x ⊆ Y → ok j v (tr i j e v x)) →
          (∀ i v (Y : Set (J i v)) (b : ℚ), Y.Finite → 0 < b →
            ∃ j, ∃ e : i ≤ j, ∃ (s : ℕ) (w : ℚ) (f : J j v → J i v),
              0 < s ∧ b = (p:ℚ)^s*w ∧ Function.Surjective f ∧
              (∀ x, ok i v x → ok j v (tr i j e v x)) ∧
              ∀ y, ∃ d a : ℕ, 0 < d ∧ 0 < a ∧
                (∀ x, ok i v x → res j v (tr i j e v x) y =
                  (a*d) • res i v x (f y)) ∧
                (f y ∈ Y → 0 < ord i v (f y) →
                  let q := (p:ℚ)^s
                  let u := ord j v y
                  let l := min (q*u) (u+(q-1)*w)
                  l ≤ ord i v (f y) ∧ (u ≠ w → l = ord i v (f y)) ∧
                  (u = w → ∃ α β : k, β ≠ 0 ∧ β^(p^s) = β ∧
                    α^(p^s) = α+β ∧ α^((p^s)^d) = α))) →
        ∀ o : I, ∃ j, o ≤ j ∧ ram o j ∧ ∃ f₀ : ∀ v, G j v →* Q v,
          ∀ i, ∀ e : j ≤ i, ∀ v,
            let f := (f₀ v).comp (g j i e v)
            let B := R i v
            let π₀ := inc i v (ϖ i)
            Continuous f ∧
            Function.Surjective f ∧ f.comp (a i v) = σ i v ∧
            (∀ x, f x * (t i v x)⁻¹ ∈ P v 0) ∧
            ∀ (K L : Type) [Field K] [Field L]
              (k₀ : B →+* K) (red : B →+* L),
              let A := Polynomial B
              let good := fun u : A => u.Monic ∧
                u.map red = Polynomial.X ^ u.natDegree ∧
                ∀ x : K, (u.eval₂ k₀ x = 0 → (Polynomial.derivative u).eval₂ k₀ x ≠ 0)
              let disc := fun u : A => good u ∧ Polynomial.X ∣ u
              ∀ (D : A → Type) [∀ u, Group (D u)]
                [∀ u, TopologicalSpace (D u)] [∀ u, T2Space (D u)]
                (π : ∀ u, G i v →* D u)
                (Y C : Type) [Group Y] [Group C] (q : Q v →* Y)
                (r : ∀ u, D u →* C) (w : C →* Y)
                (J : Type) (b : J → A) (U : J → Subgroup (G i v))
                (V : Subgroup (H i v)),
                V ≤ (σ i v).ker →
                CompactSpace (G i v) → T2Space (Q v) →
                P v 0 ≤ q.ker →
                (∀ u, disc u → Function.Surjective (π u) ∧ Continuous (π u) ∧
                  (∀ x, q (t i v x) = w (r u (π u x))) ∧
                  ∀ N : Subgroup (G i v), N.Normal → V.map (a i v) ≤ N → IsClosed (N : Set (G i v)) →
                    (∀ y, ¬(b y ∣ u) → U y ≤ N) → (π u).ker ≤ N) →
                (∀ y, good (b y) ∧ (P v 0 = ⊥ → U y ≤ f.ker) ∧ (b y).eval₂ k₀ 0 ≠ 0) →
                (∀ y z, y ≠ z → ∀ x, (b y).eval₂ k₀ x = 0 →
                  (b z).eval₂ k₀ x ≠ 0) →
                {y | ¬ (U y ≤ f.ker)}.Finite →
                ∃ h : A, disc h ∧ (P v 0 = ⊥ → h = Polynomial.X) ∧
                  (∀ u : A, disc u → h ∣ u →
                    ∃ ψ : D u →* Q v, Continuous ψ ∧ Function.Surjective ψ ∧
                      ψ.comp (π u) = f ∧
                      ψ.comp ((π u).comp (a i v)) = σ i v ∧
                      q.comp ψ = w.comp (r u)) ∧
                  ((∀ x : B, red x = 0 ↔ π₀ ∣ x) →
                    (∀ x : B, (∀ n : ℕ, π₀^n ∣ x) → x = 0) →
                    (∀ c : ℕ → B, ∃ x, ∀ n : ℕ,
                      π₀^n ∣ x-(∑ m ∈ Finset.range n, π₀^m*c m)) →
                    ∀ u : A, disc u → h ∣ u →
                      let z := (PowerSeries.X : PowerSeries B)
                      ∀ g : PowerSeries B, ∃! c : Fin u.natDegree → B,
                        u.eval₂ PowerSeries.C z ∣
                          g-∑ m, PowerSeries.C (c m) * z^m.val)) := by
  classical
  intro p k _ _ I S _ _ Base _ ϖ R _ _ inc Q _ _ _ G H _ _ _ a σ g h P d l t
    ram rel W err pull F hp chain init filtration maps gid hid composite start finish
    Xs Js _ res ord tr ok supp bad support tid tc obstruct clearInertia raiseLayer o
  have kill := killWild p k I S hp Xs Js res ord tr support tid tc clearInertia raiseLayer
  have erase (v : S) (n r : ℕ) : ∀ i (z : W i v), z ∈ F i v n r →
      ∃ j, ∃ e : i ≤ j, pull i j e v z ∈ F j v n 0 := by
    induction r with
    | zero =>
      intro i z hz
      refine ⟨i,le_rfl,?_⟩
      have eq : pull i i le_rfl v z = z := by
        apply Prod.ext
        · funext x y
          simp [pull, gid]
        · funext b
          simp [pull, hid]
      rwa [eq]
    | succ r ih =>
      intro i z hz
      obtain ⟨x,hx⟩ := obstruct i v n r z hz
      obtain ⟨j,e,he⟩ := kill i v x
      obtain ⟨m,u,hu⟩ := ih j _ (hx j e he)
      rw [composite] at hu
      exact ⟨m,e.trans u,hu⟩
  have transport (i j : I) (e : i ≤ j) (v : S) (n : ℕ) (u : G i v → Q v)
      (hu : rel i v n u) :
      rel j v n (u ∘ g i j e v) ∧
      pull i j e v (err i v u) = err j v (u ∘ g i j e v) := by
    obtain ⟨cg,ha,hs,ht⟩ := maps i j e v
    have ea (b : H j v) : a i v (h i j e v b) = g i j e v (a j v b) :=
      DFunLike.congr_fun ha b
    have es (b : H j v) : σ i v (h i j e v b) = σ j v b :=
      DFunLike.congr_fun hs b
    refine ⟨⟨hu.1.comp cg, ?_, ?_, ?_⟩, ?_⟩
    · intro x
      simpa [Function.comp_apply, mul_assoc] using (P v 0).mul_mem (hu.2.1 (g i j e v x)) (ht x)
    · intro x y
      simp only [Function.comp_apply, map_mul]
      exact hu.2.2.1 _ _
    · intro b
      simpa only [Function.comp_apply, ea, es] using hu.2.2.2 (h i j e v b)
    · apply Prod.ext
      · funext x y
        simp [pull, err, map_mul]
      · funext b
        simp [pull, err, ea, es]
  have liftOne (v : S) (n : ℕ) : ∀ i : I, ∃ j, i ≤ j ∧ ∃ u, rel j v n u := by
    induction n with
    | zero => exact fun i => ⟨i,le_rfl,t i v,(init i v).2⟩
    | succ n ih =>
      intro i
      obtain ⟨j,e,u,hu⟩ := ih i
      obtain ⟨m,r,hm⟩ := erase v n (l v) j _ (start j v n u hu)
      obtain ⟨hv,eq⟩ := transport j m r v n u hu
      rw [eq, finish] at hm
      obtain ⟨c,cc,cp,cm,ca⟩ := hm
      let f := u ∘ g j m r v
      have anti : Antitone (P v) :=
        antitone_nat_of_succ_le (fun i => ((filtration v).2 i).2.1)
      have incl : P v n ≤ P v 0 := anti (Nat.zero_le n)
      obtain ⟨normal,_,comm⟩ := (filtration v).2 n
      refine ⟨m,e.trans r,fun x => c x * f x,cc.mul hv.1,?_,?_,?_⟩
      · intro x
        rw [mul_assoc]
        exact (P v 0).mul_mem (incl (cp x)) (hv.2.1 x)
      · intro x y
        exact wildCorrect (P v 0) (P v n) (P v (n+1)) normal ((filtration v).2 (n+1)).1 comm
          (f x) (f y) (f (x*y)) (t m v x) (c x) (c y) (c (x*y))
          (hv.2.1 x) (cp y) (cm x y)
      · intro b
        rw [mul_inv_rev, ← mul_assoc]
        exact ca b
  have common (s : Finset S) : ∃ j, o ≤ j ∧ ∀ v ∈ s, ∃ u, rel j v (d v) u := by
    induction s using Finset.induction_on with
    | empty => exact ⟨o,le_rfl,by simp⟩
    | @insert v s _ ih =>
      obtain ⟨i,e,hi⟩ := ih
      obtain ⟨j,r,hj⟩ := liftOne v (d v) i
      refine ⟨j,e.trans r,?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact hj
      · obtain ⟨u,hu⟩ := hi w hw
        exact ⟨_,(transport i j r w _ u hu).1⟩
  obtain ⟨j,oj,all⟩ := common Finset.univ
  have hom (v : S) : ∃ f : G j v →* Q v, rel j v (d v) f := by
    obtain ⟨u,hu⟩ := all v (Finset.mem_univ v)
    have mul (x y : G j v) : u (x*y) = u x * u y := by
      have hx := hu.2.2.1 x y
      rw [(filtration v).1, Subgroup.mem_bot, mul_inv_eq_one] at hx
      exact hx.symm
    have one : u 1 = 1 := by
      have he := mul 1 1
      rw [one_mul] at he
      exact mul_eq_left.mp he.symm
    exact ⟨{ toFun := u, map_one' := one, map_mul' := mul },hu⟩
  choose f₀ hf using hom
  refine ⟨j,oj,ramChain Base ϖ o j (chain o j oj),f₀,?_⟩
  intro i e v f B π₀
  have hr : rel i v (d v) f := (transport j i e v _ _ (hf v)).1
  have fa : f.comp (a i v) = σ i v := by
    ext b
    have hb := hr.2.2.2 b
    rw [(filtration v).1, Subgroup.mem_bot, mul_inv_eq_one] at hb
    exact hb.symm
  have sf : Function.Surjective f := by
    intro y
    obtain ⟨b,rfl⟩ := (init i v).1 y
    exact ⟨a i v b, DFunLike.congr_fun fa b⟩
  exact ⟨hr.1,sf,fa,hr.2.1,wildDisc π₀ (a i v) (σ i v) (t i v) (P v 0)
    f hr.1 sf fa hr.2.1⟩
