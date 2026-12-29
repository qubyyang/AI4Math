import Mathlib

namespace OppositionSectionProof

abbrev V := Fin 6 → ℤ

def p : Fin 6 → Fin 6 := ![0,1,4,5,2,3]
def flip (x : V) : V := fun i => x (p i)
def C (x : V) : V :=
  ![2*x 0-x 1-x 2-x 4,2*x 1-x 0,2*x 2-x 0-x 3,
    2*x 3-x 2,2*x 4-x 0-x 5,2*x 5-x 4]
def rho : V := ![21,11,15,8,15,8]
def norm (x : V) := ∑ i, x i * C x i
def pos (x : V) := norm x = 2 ∧ ∀ i, 0 ≤ x i

theorem twice (x : V) : flip (flip x) = x := by
  funext i
  fin_cases i <;> rfl

theorem orbit (x : V) (h : pos x) : pos (flip x) ∧ ¬ pos (x + flip x) := by
  have hf : norm (flip x) = norm x := by
    simp [norm, Fin.sum_univ_six, C, flip, p]
    <;> ring
  refine ⟨⟨hf.trans h.1, fun i => h.2 (p i)⟩, ?_⟩
  have hd : 4 ∣ norm (x + flip x) := by
    refine ⟨2*(x 0)^2 + 2*(x 1)^2 - 2*x 0*x 1 + (x 2+x 4)^2 +
      (x 3+x 5)^2 - 2*x 0*(x 2+x 4) - (x 2+x 4)*(x 3+x 5), ?_⟩
    simp [norm, Fin.sum_univ_six, C, flip, p]
    <;> ring
  intro hh
  rw [hh.1] at hd
  exact (by decide : ¬ (4 : ℤ) ∣ 2) hd

theorem inj : Function.Injective C := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  simp [C] at h0 h1 h2 h3 h4 h5
  funext i
  fin_cases i <;> simp <;> linarith only [h0,h1,h2,h3,h4,h5]

theorem addC (x y : V) : C (x+y) = C x + C y := by
  funext i
  fin_cases i <;> simp [C] <;> ring

theorem scaleC (n : ℤ) (x : V) : C (n • x) = n • C x := by
  funext i
  fin_cases i <;> simp [C, smul_eq_mul] <;> ring

theorem flipC (x : V) : C (flip x) = flip (C x) := by
  funext i
  fin_cases i <;> simp [C, flip, p] <;> ring

theorem pairing (x : V) : (∑ i, x i) = ∑ i, C x i * rho i := by
  simp [C, rho, Fin.sum_univ_six]
  <;> ring

def b : V := ![2,1,2,1,1,1]
def e (a : Fin 6) : V := fun i => if i = a then 1 else 0
def d (a : Fin 6) := C b - e a

theorem anti (a : Fin 6) (ha : a = 3 ∨ a = 5) : flip (d a) = -d a := by
  rcases ha with rfl | rfl <;> funext i <;> fin_cases i <;> decide

theorem orth (a : Fin 6) (ha : a = 3 ∨ a = 5) :
    (∑ i, d a i * rho i) = 0 := by
  rcases ha with rfl | rfl <;> rw [Fin.sum_univ_six] <;> decide

def shift (a : Fin 6) (z : V × ℤ) := z.1 + z.2 • d a

theorem shifted (a : Fin 6) (ha : a = 3 ∨ a = 5) (z : V × ℤ) :
    shift a (flip z.1, -z.2) = flip (shift a z) := by
  have h : flip (shift a z) = flip z.1 + z.2 • flip (d a) := rfl
  rw [h, anti a ha]
  simp [shift, neg_smul, smul_neg]

theorem section_exists (a : Fin 6) (ha : a = 3 ∨ a = 5)
    (L : Submodule ℤ (V × ℤ))
    (hL : ∀ z : V × ℤ, z ∈ L ↔
      ∃ u : V, ∀ i, z.1 i = C u i + if i = a then z.2 else 0) :
    (∀ x : V, (C x, (0 : ℤ)) ∈ L) ∧
    (∀ z ∈ L, (flip z.1, -z.2) ∈ L) ∧
    ∃ S : ↥L →ₗ[ℤ] V,
      (∀ (x : V) (v : ↥L), (v.val = (C x,0) → S v = x)) ∧
      (∀ v w : ↥L, (w.val = (flip v.val.1,-v.val.2) → S w = flip (S v))) ∧
      (∀ v : ↥L, (∑ i, S v i) = ∑ i, v.val.1 i * rho i) := by
  classical
  have mem (z : V × ℤ) : z ∈ L ↔ ∃ x, C x = shift a z := by
    rw [hL]
    have he (i : Fin 6) : (z.2 • e a) i = if i = a then z.2 else 0 := by
      by_cases hi : i = a <;> simp [e, hi]
    constructor
    · rintro ⟨u, hu⟩
      have hz : z.1 = C u + z.2 • e a := by
        funext i
        rw [Pi.add_apply, he, hu]
      refine ⟨u + z.2 • b, ?_⟩
      unfold shift d
      rw [addC, scaleC, hz, smul_sub]
      abel
    · rintro ⟨x, hx⟩
      refine ⟨x + (-z.2) • b, ?_⟩
      have hz : z.1 = C (x + (-z.2) • b) + z.2 • e a := by
        rw [addC, scaleC, hx, neg_smul]
        unfold shift d
        rw [smul_sub]
        abel
      intro i
      exact (congrFun hz i).trans (by rw [Pi.add_apply, he])
  have hex (v : ↥L) : ∃ x, C x = shift a v.val := (mem _).mp v.property
  choose s hs using hex
  have hadd (v w : ↥L) : s (v+w) = s v + s w := by
    apply inj
    rw [hs, addC, hs, hs]
    change (v.val.1 + w.val.1) + (v.val.2 + w.val.2) • d a =
      (v.val.1 + v.val.2 • d a) + (w.val.1 + w.val.2 • d a)
    rw [add_smul]
    abel
  let F : ↥L →+ V := AddMonoidHom.mk' s hadd
  refine ⟨?_, ?_, F.toIntLinearMap, ?_, ?_, ?_⟩
  · intro x
    exact (mem _).mpr ⟨x, by simp [shift]⟩
  · intro z hz
    obtain ⟨x,hx⟩ := (mem z).mp hz
    exact (mem _).mpr ⟨flip x, by rw [flipC, hx, shifted a ha]⟩
  · intro x v hv
    change s v = x
    apply inj
    rw [hs, hv]
    simp [shift]
  · intro v w hw
    change s w = flip (s v)
    apply inj
    rw [hs, hw, shifted a ha, flipC, hs]
  · intro v
    change (∑ i, s v i) = _
    rw [pairing, hs]
    simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, orth a ha, mul_zero, add_zero]

end OppositionSectionProof

theorem Conjectures.LanglandsBridges.OppositionEquivariantCentralSection : (by
  classical
  exact
    let V := Fin 6 → ℤ
    let p := (![0,1,4,5,2,3] : Fin 6 → Fin 6)
    let flip := fun x : V => fun i => x (p i)
    let C := fun x : V =>
      (![2*x 0-x 1-x 2-x 4,2*x 1-x 0,2*x 2-x 0-x 3,
        2*x 3-x 2,2*x 4-x 0-x 5,2*x 5-x 4] : V)
    let norm := fun x : V => ∑ i, x i * C x i
    let pos := fun x : V => norm x = 2 ∧ ∀ i, 0 ≤ x i
    let rho := (![21,11,15,8,15,8] : V)
    (∀ i, C rho i = 1) ∧
    (Finset.univ.filter (fun i => p i = i)).card = 2 ∧
    (∀ i, p (p i) = i) ∧
    (∀ (a : Fin 6), (a = 3 ∨ a = 5) →
      ∀ L : Submodule ℤ (V × ℤ),
        (∀ z : V × ℤ, (z ∈ L ↔
          ∃ u : V, ∀ i, z.1 i = C u i + if i = a then z.2 else 0)) →
        (∀ x : V, (C x, (0 : ℤ)) ∈ L) ∧
        (∀ z ∈ L, (flip z.1, -z.2) ∈ L) ∧
        ∃ S : ↥L →ₗ[ℤ] V,
          (∀ (x : V) (v : ↥L), (v.val = (C x,0) → S v = x)) ∧
          (∀ v w : ↥L, (w.val = (flip v.val.1,-v.val.2) → S w = flip (S v))) ∧
          (∀ v : ↥L, (∑ i, S v i) = ∑ i, v.val.1 i * rho i)) ∧
    (∀ x : V, (pos x → pos (flip x) ∧ ¬ pos (x + flip x))) ∧
    ∀ (G H R : Type) [Group G] [Group H] [CommRing R]
      (f : G →* H) (u : G ≃* G) (v : H ≃* H)
      (root : V → R → G) (tor : Rˣ → G)
      (σ : Rˣ → Rˣ) (a : V → R → R),
      (∀ g, v (f g) = f (u g)) →
      (∀ z, u (tor z) = tor (σ z)) →
      (∀ x t, (pos x → u (root x t) = root (flip x) (a x t))) →
      (∀ x y t s, (pos x → pos y → x ≠ y → ¬ pos (x+y) →
        Commute (root x t) (root y s))) →
      ∀ l : List V, (∀ x ∈ l, pos x) →
        let prod := fun (T : Type) [Group T] (g : G →* T) (b : V → R) =>
          (l.map (fun x => g (root x (b x)) *
            if flip x = x then 1 else g (root (flip x) (b (flip x))))).prod
        let change := fun (b : V → R) (x : V) => a (flip x) (b (flip x))
        ∃ lift : Rˣ → (V → R) → G,
          (∀ z b, lift z b = tor z * prod G (MonoidHom.id G) b) ∧
          (∀ z b, f (lift z b) = f (tor z) * prod H f b) ∧
          (∀ z b, u (lift z b) = lift (σ z) (change b)) ∧
          (∀ z b, v (f (lift z b)) = f (lift (σ z) (change b)))) := by
  classical
  intro V p flip C norm pos rho
  refine ⟨?_, ?_, ?_, OppositionSectionProof.section_exists, OppositionSectionProof.orbit, ?_⟩
  · intro i
    fin_cases i <;> decide +revert
  · decide +revert
  · intro i
    fin_cases i <;> rfl
  intro G H R _ _ _ f u v root tor σ a hv ht hr hc l hl prod change
  have inv (x : V) : flip (flip x) = x := OppositionSectionProof.twice x
  let lift := fun z b => tor z * prod G (MonoidHom.id G) b
  have hu (z : Rˣ) (b : V → R) : u (lift z b) = lift (σ z) (change b) := by
    unfold lift
    rw [map_mul, ht]
    apply congrArg (fun g => tor (σ z) * g)
    unfold prod
    rw [map_list_prod, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro x hx
    have hp := hl x hx
    have ho : pos (flip x) ∧ ¬ pos (x + flip x) := OppositionSectionProof.orbit x hp
    change u (root x (b x) *
        (if flip x = x then 1 else root (flip x) (b (flip x)))) =
      root x (change b x) *
        (if flip x = x then 1 else root (flip x) (change b (flip x)))
    by_cases h : flip x = x
    · rw [if_pos h, if_pos h, mul_one, mul_one, hr x (b x) hp]
      unfold change
      rw [h]
    · rw [if_neg h, if_neg h, map_mul, hr x (b x) hp,
        hr (flip x) (b (flip x)) ho.1]
      unfold change
      rw [inv x]
      exact (hc x (flip x) (a (flip x) (b (flip x))) (a x (b x))
        hp ho.1 (Ne.symm h) ho.2).eq.symm
  refine ⟨lift, fun _ _ => rfl, ?_, hu, ?_⟩
  · intro z b
    unfold lift
    rw [map_mul]
    apply congrArg (fun g => f (tor z) * g)
    unfold prod
    rw [map_list_prod, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro x _
    change f (root x (b x) *
        (if flip x = x then 1 else root (flip x) (b (flip x)))) =
      f (root x (b x)) *
        (if flip x = x then 1 else f (root (flip x) (b (flip x))))
    by_cases h : flip x = x
    · rw [if_pos h, if_pos h, map_mul, map_one]
    · rw [if_neg h, if_neg h, map_mul]
  · intro z b
    rw [hv, hu]
