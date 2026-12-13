import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Squarefree

theorem Conjectures.Goldbach.PortWangSquarefreeOccupationFactorialCount : (by
  classical
  exact
    let factorClass : ℕ → ℕ → Fin 5 := fun N q =>
        if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
        else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
        else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
        else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
        else 4
    let factorClasses : ℕ → ℕ → List (Fin 5) := fun N m =>
      m.primeFactorsList.map (factorClass N)
    let occupation : ℕ → ℕ → List ℕ := fun N m =>
      let c := factorClasses N m
      [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4]
    let occupancyFactors : ℕ → ℕ → Fin 5 → List ℕ := fun N m i =>
      m.primeFactorsList.filter (fun q => factorClass N q == i)
    let arrangements : ℕ → ℕ → Finset (Fin 5 → List ℕ) := fun N m =>
      Fintype.piFinset (fun i => (occupancyFactors N m i).permutations.toFinset)
    let labelled : ℕ → ℕ → Finset (List ℕ) := fun N m =>
      (arrangements N m).image (fun f => f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0)
    show Prop from
      ∀ N m : ℕ, Squarefree m → (labelled N m).card = ((occupation N m).map Nat.factorial).prod) := by
  dsimp only
  intro N m hsq
  let factorClass : ℕ → Fin 5 := fun q =>
    if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
    else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
    else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
    else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
    else 4
  let factorClasses : List (Fin 5) := m.primeFactorsList.map factorClass
  let occupancyFactors : Fin 5 → List ℕ := fun i =>
    m.primeFactorsList.filter (fun q => factorClass q == i)
  let arrangements : Finset (Fin 5 → List ℕ) :=
    Fintype.piFinset (fun i => (occupancyFactors i).permutations.toFinset)
  have hnodup_pf : m.primeFactorsList.Nodup := hsq.nodup_primeFactorsList
  have hnodup_occ : ∀ i : Fin 5, (occupancyFactors i).Nodup := fun i =>
    hnodup_pf.filter _
  have hlen_eq : ∀ i : Fin 5, (occupancyFactors i).length = factorClasses.count i := by
    intro i
    dsimp only [occupancyFactors, factorClasses]
    induction m.primeFactorsList with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]
      by_cases h : factorClass a == i
      · simp only [↓reduceIte, List.length_cons, beq_iff_eq.1 h, beq_self_eq_true, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, ih, add_zero]
  have hinj : Set.InjOn (fun f : Fin 5 → List ℕ => f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0) ↑arrangements := by
    intro f hf g hg hEq
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hf hg
    have hlen : ∀ i : Fin 5, (f i).length = (g i).length := fun i => by
      have hf' : (f i).Perm (occupancyFactors i) :=
        List.mem_permutations.1 (List.mem_toFinset.1 (hf i))
      have hg' : (g i).Perm (occupancyFactors i) :=
        List.mem_permutations.1 (List.mem_toFinset.1 (hg i))
      exact hf'.length_eq.trans hg'.length_eq.symm
    have h0 : f 4 ++ f 3 ++ f 2 ++ f 1 = g 4 ++ g 3 ++ g 2 ++ g 1 ∧ f 0 = g 0 :=
      List.append_inj hEq (by simp [hlen 4, hlen 3, hlen 2, hlen 1])
    have h1 : f 4 ++ f 3 ++ f 2 = g 4 ++ g 3 ++ g 2 ∧ f 1 = g 1 :=
      List.append_inj h0.1 (by simp [hlen 4, hlen 3, hlen 2])
    have h2 : f 4 ++ f 3 = g 4 ++ g 3 ∧ f 2 = g 2 :=
      List.append_inj h1.1 (by simp [hlen 4, hlen 3])
    have h3 : f 4 = g 4 ∧ f 3 = g 3 :=
      List.append_inj h2.1 (hlen 4)
    funext i
    fin_cases i
    · exact h0.2
    · exact h1.2
    · exact h2.2
    · exact h3.2
    · exact h3.1
  have hcard_img :
      (arrangements.image (fun f => f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0)).card = arrangements.card :=
    Finset.card_image_of_injOn hinj
  rw [show ((Fintype.piFinset (fun i : Fin 5 =>
      (m.primeFactorsList.filter (fun q => factorClass q == i)).permutations.toFinset)).image
      (fun f => f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0)).card = arrangements.card from hcard_img]
  rw [Fintype.card_piFinset]
  have hcard_each : ∀ i : Fin 5,
      ((occupancyFactors i).permutations.toFinset).card = (factorClasses.count i).factorial := by
    intro i
    rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (hnodup_occ i)),
      List.length_permutations, hlen_eq i]
  simp_rw [hcard_each]
  rw [Fin.prod_univ_five]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  rfl
