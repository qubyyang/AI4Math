import Mathlib

theorem Conjectures.LanglandsBridges.UnitarySimultaneousHyperspecialPrescription : (by
  classical
  exact
    ∀ (N : ℕ) (F V A B G C : Type) [Field F] [CommGroup A] [CommGroup B] [Group G]
      (D R U : Set V) (j : Fˣ →* A) (norm : B →* A)
      (sym : A →* Multiplicative (V →₀ ZMod 2))
      (L : V → Subgroup G) (Ω : V → Type) (K : ∀ v, Ω v → Subgroup G)
      (std : ∀ v, Ω v) (kind : ∀ v, Ω v → ZMod 2)
      (E : C → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
      (ρ : ∀ i, G →* Module.End ℂ (E i))
      (P : ∀ i v, Ω v → Module.End ℂ (E i))
      (S : V → Type) (goal : ∀ v, S v) (sat : C → ∀ v, Ω v → S v)
      (b : C → Fˣ) (pull : C → Fˣ → C) (ad : Fˣ → G ≃* G) (π : C),
      0 < N → R ⊆ D → R ⊆ U → (Odd N → R = ∅) →
      let signs := fun a : A => (sym a).toAdd
      let parity := fun f : V →₀ ZMod 2 => ∑ v ∈ f.support, f v
      let fixes := fun i v (k : Ω v) (x : E i) => ∀ g ∈ K v k, ρ i g x = x
      let localOK := fun i v (k : Ω v) => ∃ x : E i, x ≠ 0 ∧ fixes i v k x
      let realizes := fun i (H : ∀ v, Ω v) =>
        ∃ x : E i, x ≠ 0 ∧ ∀ v ∈ D, fixes i v (H v) x ∧ sat i v (H v) = goal v
      (∀ a v, v ∉ U → signs a v = 0) →
      (∀ v ∈ U, ∃ a, signs a = Finsupp.single v 1) →
      (∀ y : B, signs (norm y) = 0) →
      (∀ a : A, parity (signs a) = 0 ↔ ∃ x : Fˣ, ∃ y : B, a = j x * norm y) →
      (∀ v k, K v k ≤ L v) →
      (∀ v w, v ≠ w → ∀ g ∈ L v, ∀ h ∈ L w, g * h = h * g) →
      (∀ v g, ∃ u ∈ L v, ∃ h : G, g = h * u ∧ ∀ r ∈ L v, h * r = r * h) →
      (∀ i, ∃ x : E i, x ≠ 0 ∧ Set.Finite {v | v ∈ D ∧ ¬ fixes i v (std v) x}) →
      (∀ i (x : E i), x ≠ 0 →
        Submodule.span ℂ (Set.range fun g : G => ρ i g x) = ⊤) →
      (∀ i v k (x : E i), fixes i v k (P i v k x) ∧
        (fixes i v k x → P i v k x = x) ∧
        ∀ h : G, (∀ r ∈ L v, h * r = r * h) → P i v k (ρ i h x) = ρ i h (P i v k x)) →
      (∀ v ∈ R, kind v (std v) = 0) →
      (∀ i v, v ∈ D → ∀ k, localOK i v k → sat i v k = goal v) →
      (∀ i v, v ∈ D → (∀ k, localOK i v k ↔ v ∉ R ∨ kind v k = signs (j (b i)) v)) →
      (∀ i, pull i 1 = i) →
      (Even N → ∀ i c, b (pull i c) = c * b i ∧
        ∃ T : E (pull i c) ≃ₗ[ℂ] E i, ∀ g x, T (ρ (pull i c) g x) = ρ i (ad c g) (T x)) →
      (∃ c : Fˣ, (Odd N → c = 1) ∧ realizes (pull π c) std) ∧
      (Even N → ∀ (H : ∀ v, Ω v) (ε : V →₀ ZMod 2),
        Set.Finite {v | v ∈ D ∧ H v ≠ std v} →
        (∀ v ∈ R, kind v (H v) = ε v) →
        let ok := (∃ v ∈ U, v ∉ R) ∨ (∑ v ∈ ε.support.filter (fun w => w ∈ R), ε v) = 0
        ((∃ c : Fˣ, realizes (pull π c) H) ↔ ok) ∧
        (¬ ok → ∀ i : C, ¬ realizes i H))) := by
  classical
  intro N F V A B G C _ _ _ _ D R U j norm sym L Ω K std kind E _ _ ρ P S goal sat b pull ad π
  intro _ hRD hRU hodd signs parity fixes localOK realizes
  intro hout hsingle hnorm hker hKL hcomm hsplit hsmooth hirr hav hstd hsat hloc _ hpull
  have act (i : C) (g h : G) (x : E i) : ρ i (g * h) x = ρ i g (ρ i h x) := by
    rw [map_mul]
    rfl
  have simultaneous (i : C) (H : ∀ v, Ω v)
      (hfin : Set.Finite {v | v ∈ D ∧ H v ≠ std v})
      (hmatch : ∀ v ∈ R, kind v (H v) = signs (j (b i)) v) : realizes i H := by
    have good (v : V) (hv : v ∈ D) : localOK i v (H v) := by
      apply (hloc i v hv _).2
      by_cases hr : v ∈ R
      · exact Or.inr (hmatch v hr)
      · exact Or.inl hr
    have step (v : V) (hv : v ∈ D) (x : E i) (hx : x ≠ 0) :
        ∃ u ∈ L v, P i v (H v) (ρ i u x) ≠ 0 := by
      by_contra! hz
      have incl : Submodule.span ℂ (Set.range fun g : G => ρ i g x) ≤
          LinearMap.ker (P i v (H v)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨g, rfl⟩
        obtain ⟨u, hu, h, rfl, hc⟩ := hsplit v g
        apply LinearMap.mem_ker.mpr
        change P i v (H v) (ρ i (h * u) x) = 0
        rw [act, (hav i v (H v) (ρ i u x)).2.2 h hc, hz u hu, map_zero]
      rw [hirr i x hx] at incl
      obtain ⟨y, hy, fy⟩ := good v hv
      have zero : P i v (H v) y = 0 := LinearMap.mem_ker.mp (incl (Submodule.mem_top (x := y)))
      exact hy (((hav i v (H v) y).2.1 fy).symm.trans zero)
    have repair (s : Finset V) (x : E i) (hx : x ≠ 0)
        (hf : ∀ w ∈ D, w ∉ s → fixes i w (H w) x) : realizes i H := by
      induction s using Finset.induction_on generalizing x with
      | empty =>
        exact ⟨x, hx, fun w hw => ⟨hf w hw (Finset.notMem_empty w), hsat i w hw _ (good w hw)⟩⟩
      | @insert v s _ ih =>
        by_cases hv : v ∈ D
        · obtain ⟨u, hu, hn⟩ := step v hv x hx
          refine ih _ hn ?_
          intro w hw hws
          by_cases he : w = v
          · subst w
            exact (hav i v (H v) _).1
          have fw := hf w hw (by simp [he, hws])
          intro g hg
          have cg := hcomm w v he g (hKL w (H w) hg)
          rw [← (hav i v (H v) (ρ i u x)).2.2 g cg, ← act, cg u hu, act, fw g hg]
        · refine ih x hx ?_
          intro w hw hws
          have he : w ≠ v := fun e => hv (e ▸ hw)
          exact hf w hw (by simp [he, hws])
    obtain ⟨x, hx, hf⟩ := hsmooth i
    refine repair (hf.union hfin).toFinset x hx ?_
    intro w hw hn
    have outside := mt ((hf.union hfin).mem_toFinset (a := w)).mpr hn
    have eq : H w = std w := by
      by_contra h
      exact outside (Or.inr ⟨hw, h⟩)
    rw [eq]
    by_contra h
    exact outside (Or.inl ⟨hw, h⟩)
  have smul (a d : A) : signs (a * d) = signs a + signs d := by
    unfold signs
    rw [map_mul]
    rfl
  have liftSigns (f : V →₀ ZMod 2) (hf : ∀ v, v ∉ U → f v = 0)
      (hp : parity f = 0) : ∃ x : Fˣ, signs (j x) = f := by
    have liftSum (s : Finset V) : ∃ a, signs a = ∑ v ∈ s, Finsupp.single v (f v) := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1, by simp [signs]⟩
      | @insert v s hv ih =>
        obtain ⟨a, ha⟩ := ih
        rw [Finset.sum_insert hv]
        by_cases hz : f v = 0
        · exact ⟨a, by simp [hz, ha]⟩
        have hu : v ∈ U := by
          by_contra h
          exact hz (hf v h)
        obtain ⟨d, hd⟩ := hsingle v hu
        have one : f v = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hz
        exact ⟨d * a, by rw [smul, hd, ha, one]⟩
    obtain ⟨a, ha⟩ := liftSum f.support
    have eq : signs a = f := ha.trans (Finsupp.sum_single f)
    obtain ⟨x, y, rfl⟩ := (hker a).mp (eq.symm ▸ hp : parity (signs a) = 0)
    rw [smul, hnorm, add_zero] at eq
    exact ⟨x, eq⟩
  have prescribe (he : Even N) (H : ∀ v, Ω v)
      (hfin : Set.Finite {v | v ∈ D ∧ H v ≠ std v})
      (f : V →₀ ZMod 2) (hf : ∀ v, v ∉ U → f v = 0)
      (hp : parity f = 0) (hm : ∀ v ∈ R, kind v (H v) = f v) :
      ∃ c : Fˣ, realizes (pull π c) H := by
    obtain ⟨x, hx⟩ := liftSigns f hf hp
    refine ⟨x / b π, simultaneous _ H hfin ?_⟩
    intro v hv
    rw [(hpull he π _).1, div_mul_cancel, hx, hm v hv]
  constructor
  · have fin : Set.Finite {v | v ∈ D ∧ std v ≠ std v} := by simp
    rcases Nat.even_or_odd N with he | ho
    · obtain ⟨c, hc⟩ := prescribe he std fin 0 (by simp) (by simp [parity]) hstd
      exact ⟨c, fun ho => (Nat.not_odd_iff_even.mpr he ho).elim, hc⟩
    · refine ⟨1, fun _ => rfl, simultaneous _ std fin ?_⟩
      simp [hodd ho]
  intro he H ε hfin hk ok
  let f := ε.filter (fun w => w ∈ R)
  have fr (v : V) (hv : v ∈ R) : f v = ε v := by simp [f, hv]
  have fo (v : V) (hv : v ∉ R) : f v = 0 := by simp [f, hv]
  have fu (v : V) (hv : v ∉ U) : f v = 0 := fo v (fun h => hv (hRU h))
  have fp : parity f = ∑ v ∈ ε.support.filter (fun w => w ∈ R), ε v := by
    unfold parity
    apply Finset.sum_congr (show f.support = ε.support.filter (fun w => w ∈ R) from rfl)
    exact fun v hv => fr v (Finset.mem_filter.mp hv).2
  have necessary (i : C) (hi : realizes i H) : ok := by
    by_cases extra : ∃ v ∈ U, v ∉ R
    · exact Or.inl extra
    obtain ⟨x, hx, hfix⟩ := hi
    have eq : f = signs (j (b i)) := by
      ext v
      by_cases hr : v ∈ R
      · have hv := hRD hr
        rw [fr v hr, ← hk v hr]
        exact ((hloc i v hv _).mp ⟨x, hx, (hfix v hv).1⟩).resolve_left (not_not.mpr hr)
      · rw [fo v hr, hout _ v (fun hu => extra ⟨v, hu, hr⟩)]
    right
    rw [← fp, eq]
    exact (hker _).mpr ⟨b i, 1, by simp⟩
  refine ⟨⟨fun ⟨c, hc⟩ => necessary _ hc, ?_⟩, fun hn i hi => hn (necessary i hi)⟩
  intro hok
  have fm (v : V) (hv : v ∈ R) : kind v (H v) = f v := (hk v hv).trans (fr v hv).symm
  rcases hok with ⟨w, hw, hwr⟩ | hz
  · refine prescribe he H hfin (f + Finsupp.single w (-parity f)) ?_ ?_ ?_
    · intro v hv
      have ne : w ≠ v := fun e => hv (e ▸ hw)
      simp [fu v hv, ne]
    · change (f + Finsupp.single w (-parity f)).sum (fun _ z => z) = 0
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index (by rfl)]
      exact add_neg_cancel (parity f)
    · intro v hv
      have ne : w ≠ v := fun e => hwr (e.symm ▸ hv)
      simp [fm v hv, ne]
  · exact prescribe he H hfin f fu (fp.trans hz) fm
