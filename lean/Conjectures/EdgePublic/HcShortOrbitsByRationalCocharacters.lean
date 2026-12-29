import Mathlib

theorem Conjectures.EdgePublic.HcShortOrbitsByRationalCocharacters : (by
  classical
  exact ((∀ (G H T U Q D : Type) [Group G] [Group H] [Group T] [Group U]
      [Group D] [Countable D] [MeasurableSpace G] [MeasurableSpace H]
      [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace Q]
      [MeasurableMul₂ G] [MeasurableEq G]
      (p : G →* H) (q : T →* U) (i : T →* G) (j : U →* H)
      (d : D →* T) (s : H → G) (r : U → T) (t : Q → G)
      (μ : MeasureTheory.Measure G) (ν : MeasureTheory.Measure H)
      (a : MeasureTheory.Measure T) (b : MeasureTheory.Measure U) (ω : MeasureTheory.Measure Q),
      Measurable p → Measurable s → Measurable i → Function.RightInverse s p →
      Function.RightInverse r q → Function.Injective (fun x => i (d x)) →
      (∀ x, p (i x)=j (q x)) → (∀ x, q (d x)=1) →
      (∀ g, p g=1 → ∃ x, i (d x)=g) →
      (∀ f:G → ENNReal, Measurable f →
        (∫⁻ g, f g ∂μ) = ∫⁻ h, ∑' x:D, f (i (d x)*s h) ∂ν) →
      (∀ f:T → ENNReal, Measurable f →
        (∫⁻ g, f g ∂a) = ∫⁻ h, ∑' x:D, f (d x*r h) ∂b) →
      (∀ f:G → ENNReal, Measurable f →
        (∫⁻ g, f g ∂μ) = ∫⁻ z, ∫⁻ u, f (i u*t z) ∂a ∂ω) →
      ∀ F:H → ENNReal, Measurable F →
        (∫⁻ h, F h ∂ν) = ∫⁻ z, ∫⁻ u, F (j u*p (t z)) ∂b ∂ω) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (N V M : Subgroup G) (z : ℕ → ℕ → G) (d : G → ℝ) (q : ℝ),
      1<q →
      (∀ U:Set G, IsOpen U → 1 ∈ U → ∃ B : ℝ, 1≤B ∧
        (∀ b ∈ V, d b < B⁻¹ → b ∈ U) ∧
        ∃ C : ℕ, ∀ n R : ℕ, (n+1)/2+C ≤ R →
          ∃ e ∈ N, e ∈ U ∧ ∃ m ∈ M, ∃ v ∈ V, e⁻¹*z n R*e=v*m ∧
            d v ≤ B*q^(-(R:ℝ)) ∧
            (∀ y ∈ V, B*q^((n:ℝ)/2)*d y < B⁻¹ →
              ∃ b ∈ V, b*m*b⁻¹*m⁻¹=y ∧ d b ≤ B*q^((n:ℝ)/2)*d y)) →
      ∀ U:Set G, IsOpen U → 1 ∈ U → ∃ C : ℕ, ∀ n R : ℕ, (n+1)/2+C ≤ R →
        ∃ ξ ∈ U, ξ⁻¹*z n R*ξ ∈ M) ∧
    (∀ (G : Type) [Group G] (I : Subgroup G) (a : G ≃* G)
      (s t i r j ξ u m v x : G),
      let z := (i*t)⁻¹*x*(i*t)
      let c := a.symm ξ*s⁻¹*(a.symm ξ)⁻¹
      let h := i*t*r*j
      let y := i*t*c*(i*t)⁻¹
      let t' := t*s⁻¹
      a s=s → i ∈ I → j ∈ I → Commute s (ξ⁻¹*a z*ξ) →
      s*ξ*s⁻¹*ξ⁻¹ = u*m*v →
      t'*a.symm u*t'⁻¹ ∈ I → r⁻¹*a.symm (m*v)*r ∈ I →
      t*c=t'*a.symm (s*ξ*s⁻¹*ξ⁻¹) ∧ Commute y x ∧
      (y*h)⁻¹*x*(y*h)=h⁻¹*x*h ∧
      ∃ k ∈ I, ∃ l ∈ I, y*h=k*t'*r*l) ∧
    (∀ (r m b : ℕ) (l : Fin r → ℕ) (B : Finset (Fin r))
      (root : Fin m → Fin r → ℕ),
      0<b → B.Nonempty → (∀ j ∈ B, b ≤ l j) →
      (∀ j, ∃ i, 0 < root i j) →
      let height := fun v : Fin r → ℕ => ∑ i, ∑ j, root i j * v j
      let v := fun j => if j ∈ B then l j-b else l j
      (∀ j ∈ B, v j+b=l j) ∧ height v < height l) ∧
    ∀ (G T F J : Type) [Group G] [CommGroup T] [Field F] (π : Fˣ)
      (ι : T →* G) (rat : Subgroup (Fˣ →* T)) (alg:Set (Fˣ →* G)) (x : G)
      (I:Subgroup G) (D:Set G) (r m n C:ℕ) (cell:J → Set G)
      (l:J → Fin r → ℕ) (root:J → Fin m → Fin r → ℕ),
      let Λ := {g:G | ∃ χ ∈ rat, g=ι (χ π)}
      let A := ⋃ j, ⋃ (_ : ∀ k, l j k ≤ n+C), cell j
      let ht:=fun j => ∑ i, ∑ k, root j i k*l j k
      (∀ u, Commute (ι u) x) →
      (∀ φ ∈ alg, ∀ g:G, (∀ u, Commute (g*φ u*g⁻¹) x) →
        ∃ χ ∈ rat, ∀ u, ι (χ u)=g*φ u*g⁻¹) →
      (∀ j k, ∃ i, 0<root j i k) →
      (∀ h:G, ∃ j, h ∈ cell j) →
      (∀ j h, h ∈ cell j → h⁻¹*x*h ∈ D → (∃ k, n+C<l j k) →
        ∃ (a:G ≃* G) (i t w z ξ u v y:G) (φ:Fˣ →* G)
          (B:Finset (Fin r)) (b:ℕ) (j':J),
        let s:=φ π
        let t':=t*s⁻¹
        h=i*t*w*z ∧ i∈I ∧ z∈I ∧ φ∈alg ∧
        (∀ c, a (φ c)=φ c ∧ Commute (φ c) (ξ⁻¹*a ((i*t)⁻¹*x*(i*t))*ξ)) ∧
        s*ξ*s⁻¹*ξ⁻¹=u*v*y ∧ t'*a.symm u*t'⁻¹ ∈ I ∧ w⁻¹*a.symm (v*y)*w ∈ I ∧
        (∀ k ∈ I, ∀ k' ∈ I, k*t'*w*k' ∈ cell j') ∧
        0<b ∧ B.Nonempty ∧ (∀ k ∈ B, b≤l j k) ∧ root j'=root j ∧
        (∀ k, l j' k=if k∈B then l j k-b else l j k)) →
      (∀ j h, h ∈ cell j → h⁻¹*x*h ∈ D → (∃ k, n+C<l j k) →
        ∃ χ ∈ rat, ∃ j', ι (χ π)*h ∈ cell j' ∧ ht j' < ht j ∧
          (ι (χ π)*h)⁻¹*x*(ι (χ π)*h)=h⁻¹*x*h) ∧
      ∀ h:G, h⁻¹*x*h ∈ D →
        ∃ c ∈ Λ, ∃ u ∈ A, h=c*u ∧ u⁻¹*x*u=h⁻¹*x*h)) := by
  classical
  constructor
  · intro G H T U Q D _ _ _ _ _ _ _ _ _ _ _ _ _ p q i j d s r t μ ν a b ω hp hs hi ps qr inj compat ker lift hg ht ho F hF
    let f : G → ENNReal := fun g => if g = s (p g) then F (p g) else 0
    have hf : Measurable f := Measurable.ite
      (measurableSet_eq_fun measurable_id (hs.comp hp)) (hF.comp hp) measurable_const
    have period (g : G) : (∑' x : D, f (i (d x)*g)) = F (p g) := by
      obtain ⟨x,hx⟩ := lift (s (p g)*g⁻¹) (by simp [ps (p g)])
      have proj (y : D) : p (i (d y)*g) = p g := by simp [compat, ker]
      rw [tsum_eq_single x]
      · simp [f, hx, ps (p g)]
      · intro y hy
        have ne : i (d y)*g ≠ s (p g) := fun e => hy (inj ((eq_mul_inv_iff_mul_eq.mpr e).trans hx.symm))
        simp only [f, proj, if_neg ne]
    have first := hg f hf
    simp only [period, show ∀ h, p (s h) = h from ps] at first
    rw [← first, ho f hf]
    apply congrArg (fun L : Q → ENNReal => ∫⁻ z, L z ∂ω)
    funext z
    rw [ht (fun u => f (i u*t z)) (hf.comp (hi.mul measurable_const))]
    simp only [map_mul i, mul_assoc, period]
    simp only [map_mul, compat, show ∀ u, q (r u) = u from qr]
  constructor
  · intro G _ _ _ N V M z d q hq hyp U hU hu
    obtain ⟨W, hw, hw1, sub⟩ := exists_open_nhds_one_mul_subset (hU.mem_nhds hu)
    obtain ⟨B,hB,small,C,hC⟩ := hyp W hw hw1
    have bp : 0 < B := by linarith
    have qp : 0 < q := by linarith
    obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one (show 0 < B⁻¹ / (B*B) by positivity)
      (inv_lt_one_of_one_lt₀ hq)
    refine ⟨C+K, ?_⟩
    intro n R hr
    obtain ⟨e,_,he,m,hm,v,hv,eq,dv,solve⟩ := hC n R (by omega)
    have bound : B*q^((n:ℝ)/2)*d v < B⁻¹ := by
      have hn : n + 2*K ≤ 2*R := by omega
      have hr' : (n:ℝ) + 2*K ≤ 2*R := by exact_mod_cast hn
      calc
        _ ≤ B*q^((n:ℝ)/2)*(B*q^(-(R:ℝ))) := mul_le_mul_of_nonneg_left dv (by positivity)
        _ = B*B*q^((n:ℝ)/2 + -(R:ℝ)) := by rw [Real.rpow_add qp]; ring
        _ ≤ B*B*q^(-(K:ℝ)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)) (by positivity)
        _ < _ := by
          rw [Real.rpow_neg qp.le, Real.rpow_natCast, ← inv_pow, mul_comm]
          exact (lt_div_iff₀ (by positivity : 0 < B*B)).mp hK
    obtain ⟨b,hb,eb,db⟩ := solve v hv bound
    refine ⟨e*b, sub ⟨e,he,b,small b hb (db.trans_lt bound),rfl⟩, ?_⟩
    convert hm using 1
    calc
      _ = b⁻¹*(e⁻¹*z n R*e)*b := by group
      _ = m := by rw [eq, ← eb]; group
  have conj (G : Type) [Group G] (a : G ≃* G) (s ξ g x : G)
      (hs : a s = s) (hc : Commute s (ξ⁻¹*a (g⁻¹*x*g)*ξ)) :
      Commute (g*a.symm ξ*s*(g*a.symm ξ)⁻¹) x := by
    have h : Commute s ((g*a.symm ξ)⁻¹*x*(g*a.symm ξ)) := by
      apply a.injective
      simpa only [map_mul, map_inv, hs, a.apply_symm_apply, mul_inv_rev, mul_assoc] using hc.eq
    let k := g*a.symm ξ
    change k*s*k⁻¹*x = x*(k*s*k⁻¹)
    calc
      _ = k*(s*(k⁻¹*x*k))*k⁻¹ := by group
      _ = k*((k⁻¹*x*k)*s)*k⁻¹ := by rw [h.eq]
      _ = _ := by group
  have factor (G : Type) [Group G] (I : Subgroup G) (a : G ≃* G)
      (s t i r j ξ u m v : G) (hs : a s=s) (hi : i ∈ I) (hj : j ∈ I)
      (he : s*ξ*s⁻¹*ξ⁻¹=u*m*v)
      (hu : (t*s⁻¹)*a.symm u*(t*s⁻¹)⁻¹ ∈ I) (hv : r⁻¹*a.symm (m*v)*r ∈ I) :
      t*(a.symm ξ*s⁻¹*(a.symm ξ)⁻¹)=t*s⁻¹*a.symm (s*ξ*s⁻¹*ξ⁻¹) ∧
      ∃ k ∈ I, ∃ l ∈ I, (i*t*(a.symm ξ*s⁻¹*(a.symm ξ)⁻¹)*(i*t)⁻¹)*(i*t*r*j)=k*(t*s⁻¹)*r*l := by
    have hfix : a.symm s = s := a.symm_apply_eq.mpr hs.symm
    constructor
    · simp only [map_mul, map_inv, hfix]
      group
    refine ⟨_, I.mul_mem hi hu, _, I.mul_mem hv hj, ?_⟩
    have rel := congrArg a.symm he
    simp only [map_mul, map_inv, hfix] at rel
    simp only [map_mul]
    calc
      _ = i*(t*s⁻¹)*(a.symm s*a.symm ξ*s⁻¹*(a.symm ξ)⁻¹)*r*j := by rw [hfix]; group
      _ = _ := by rw [hfix, rel]; group
  constructor
  · intro G _ I a s t i r j ξ u m v x z c h y t' hs hi hj hc he hu hv
    obtain ⟨e,f⟩ := factor G I a s t i r j ξ u m v hs hi hj he hu hv
    have cy : Commute y x := by
      have hh := (conj G a s ξ (i*t) x hs hc).inv_left
      simpa only [y,c,mul_inv_rev,inv_inv,mul_assoc] using hh
    refine ⟨e,cy,?_,f⟩
    simp only [mul_inv_rev, mul_assoc]
    rw [← mul_assoc x, ← cy.eq]; group
  have drop (r m b : ℕ) (l : Fin r → ℕ) (B : Finset (Fin r))
      (root : Fin m → Fin r → ℕ) (hb : 0<b) (hne : B.Nonempty)
      (hl : ∀ j ∈ B, b ≤ l j) (hr : ∀ j, ∃ i, 0 < root i j) :
      (∑ i, ∑ j, root i j * (if j ∈ B then l j-b else l j)) <
        ∑ i, ∑ j, root i j * l j := by
    obtain ⟨k,hk⟩ := hne
    obtain ⟨i,hi⟩ := hr k
    have weak (a j) : root a j * (if j ∈ B then l j-b else l j) ≤ root a j*l j := by
      apply Nat.mul_le_mul_left
      split <;> omega
    apply Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum (fun j _ => weak a j))
    refine ⟨i,Finset.mem_univ _,Finset.sum_lt_sum (fun j _ => weak i j) ?_⟩
    refine ⟨k,Finset.mem_univ _,?_⟩
    rw [if_pos hk]
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (hb.trans_le (hl k hk)) hb) hi
  constructor
  · intro r m b l B root hb hn hl hr height v
    refine ⟨?_,drop r m b l B root hb hn hl hr⟩
    intro j hj
    simpa [v,hj] using Nat.sub_add_cancel (hl j hj)
  intro G T F J _ _ _ π ι rat alg x I D r m n C cell l root Λ A ht central rational pos cover data
  have step (j : J) (h : G) (hh : h ∈ cell j) (hd : h⁻¹*x*h ∈ D)
      (big : ∃ k, n+C<l j k) :
      ∃ χ ∈ rat, ∃ j', ι (χ π)*h ∈ cell j' ∧ ht j' < ht j ∧
        (ι (χ π)*h)⁻¹*x*(ι (χ π)*h)=h⁻¹*x*h := by
    obtain ⟨a,i,t,w,z,ξ,u,v,y,φ,B,b,j',eh,hi,hz,hφ,comm,he,hu,hv,mem,hb,hn,hl,er,el⟩ :=
      data j h hh hd big
    obtain ⟨χ,hχ,eχ⟩ := rational φ hφ (i*t*a.symm ξ)
      (fun c => conj G a (φ c) ξ (i*t) x (comm c).1 (comm c).2)
    refine ⟨χ⁻¹,rat.inv_mem hχ,j',?_,?_,?_⟩
    · obtain ⟨k,hk,o,ho,eq⟩ := (factor G I a (φ π) t i w z ξ u v y (comm π).1 hi hz he hu hv).2
      rw [eh, MonoidHom.inv_apply, map_inv, eχ]
      convert mem k hk o ho using 1
      rw [← eq]
      group
    · unfold ht
      rw [er, funext el]
      exact drop r m b (l j) B (root j) hb hn hl (pos j)
    · simp only [mul_inv_rev, mul_assoc]
      rw [← mul_assoc x, ← (central ((χ⁻¹) π)).eq]; group
  refine ⟨step, ?_⟩
  intro h hd
  obtain ⟨j,hj⟩ := cover h
  induction j using (measure ht).wf.induction generalizing h with
  | h j ih =>
    by_cases small : ∀ k, l j k ≤ n+C
    · refine ⟨1,⟨1,rat.one_mem,by simp⟩,h,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨small,hj⟩⟩,
        (one_mul h).symm,rfl⟩
    push_neg at small
    obtain ⟨χ,hχ,j',hc,lt,eq⟩ := step j h hj hd small
    obtain ⟨c,⟨ψ,hψ,rfl⟩,u,hu,eu,ex⟩ := ih j' lt (ι (χ π)*h) (by rw [eq]; exact hd) hc
    refine ⟨_,⟨χ⁻¹*ψ,rat.mul_mem (rat.inv_mem hχ) hψ,rfl⟩,u,hu,?_,ex.trans eq⟩
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv, mul_assoc, ← eu, inv_mul_cancel_left]
