import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Set Finset
open scoped Interval

namespace GoldbachTrace

noncomputable section

def box (d : ℕ) : Set (Fin d → ℝ) := {w | ∀ j, 0 < w j ∧ w j ≤ 1}

def J : Set ℝ := Ioc 0 1

def mass (d : ℕ) : Measure (Fin d → ℝ) := volume.restrict (box d)

def P {d : ℕ} (w : Fin d → ℝ) : ℝ := ∏ j, w j

def D (d m : ℕ) (w : Fin d → ℝ) (u : ℝ) : ℝ :=
  ∑ E ∈ (Finset.univ : Finset (Fin d)).powerset,
    (-1 : ℝ)^E.card * (max (1-u-(∑ j ∈ E, w j)) 0)^m

theorem box_eq (d : ℕ) : box d = (Set.univ : Set (Fin d)).pi (fun _ => J) := by
  ext w
  simp [box, J]

theorem measurableBox (d : ℕ) : MeasurableSet (box d) := by
  rw [box_eq]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

theorem mass_eq (d : ℕ) : mass d = Measure.pi (fun _ : Fin d => volume.restrict J) := by
  rw [mass, box_eq, volume_pi, Measure.restrict_pi_pi]

theorem ppos {d : ℕ} {w : Fin d → ℝ} (hw : w ∈ box d) : 0 < P w :=
  Finset.prod_pos fun i _ => (hw i).1

theorem continuousP (d : ℕ) : Continuous (P : (Fin d → ℝ) → ℝ) := by
  unfold P
  exact continuous_finsetProd _ fun j _ => continuous_apply j

theorem continuousD (d m : ℕ) :
    Continuous (fun p : (Fin d → ℝ) × ℝ => D d m p.1 p.2) := by
  unfold D
  refine continuous_finsetSum _ fun E _ => ?_
  have hsum : Continuous (fun p : (Fin d → ℝ) × ℝ => ∑ j ∈ E, p.1 j) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_fst
  exact continuous_const.mul
    ((((continuous_const.sub continuous_snd).sub hsum).max continuous_const).pow m)

theorem continuousDZero (d m : ℕ) : Continuous (fun w : Fin d → ℝ => D d m w 0) :=
  (continuousD d m).comp (f := fun w : Fin d → ℝ => (w, (0 : ℝ)))
    (continuous_id.prodMk continuous_const)

-- Pair the subsets that differ in one coordinate.
theorem pairD {d m : ℕ} (w : Fin d → ℝ) (u : ℝ) (i : Fin d) :
    D d m w u =
    ∑ E ∈ ((Finset.univ : Finset (Fin d)).erase i).powerset,
      (-1 : ℝ)^E.card *
        ((max (1-u-(∑ j ∈ E, w j)) 0)^m -
          (max (1-u-(∑ j ∈ E, w j)-w i) 0)^m) := by
  classical
  unfold D
  conv_lhs => rw [← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase i _), ← sum_add_distrib]
  apply sum_congr rfl
  intro E hE
  have hi : i ∉ E := fun hi => notMem_erase i _ (mem_powerset.mp hE hi)
  rw [card_insert_of_notMem hi, sum_insert hi, pow_succ]
  ring_nf

theorem powersetMap {α β : Type*} (e : α ↪ β) (s : Finset α) :
    (s.map e).powerset = s.powerset.map (Finset.mapEmbedding e).toEmbedding := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro E hE
    obtain ⟨T, hT, rfl⟩ := mem_map.mp hE
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hT))
  · simp

theorem snocD (k m : ℕ) (w : Fin k → ℝ) (t : ℝ) :
    D (k+1) m (Fin.snoc w t) 0 = D k m w 0 - D k m w t := by
  classical
  rw [pairD _ _ (Fin.last k)]
  let e : Fin k ↪ Fin (k+1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  have he : (univ : Finset (Fin (k+1))).erase (Fin.last k) = univ.map e := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [e, Fin.castSucc_ne_last]
    · simp [e, Fin.castSucc_ne_last]
  rw [he, powersetMap, sum_map]
  unfold D
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro E _
  simp [e, sum_map, mul_sub]
  ring_nf

theorem permD {d m : ℕ} (w : Fin d → ℝ) (u : ℝ) (e : Equiv.Perm (Fin d)) :
    D d m (w ∘ e) u = D d m w u := by
  classical
  unfold D
  conv_rhs => rw [← Finset.map_univ_equiv e, powersetMap, sum_map]
  simp [sum_map]

theorem maxPowDiff {m : ℕ} {a t : ℝ} (ha : a ≤ 1) (ht : 0 ≤ t) :
    |(max a 0)^m - (max (a-t) 0)^m| ≤ (m : ℝ)*t := by
  let x := max a 0
  let y := max (a-t) 0
  have hx : x ≤ 1 := max_le ha zero_le_one
  have hy : 0 ≤ y := le_max_right _ _
  have hyx : y ≤ x := max_le_max (sub_le_self _ ht) le_rfl
  have hgap : x - y ≤ t := by
    dsimp [x, y]
    rcases le_total a 0 with h | h
    · rw [max_eq_right h]
      linarith [le_max_right (a-t) (0 : ℝ)]
    · rw [max_eq_left h]
      linarith [le_max_left (a-t) (0 : ℝ)]
  change |x^m - y^m| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx _))]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    have ha' := mul_le_mul_of_nonneg_right ih (show 0 ≤ x from hy.trans hyx)
    have hb := mul_le_mul_of_nonneg_left hgap (pow_nonneg hy m)
    have hc := mul_le_mul_of_nonneg_left hx (mul_nonneg (Nat.cast_nonneg m) ht)
    have hd := mul_le_mul_of_nonneg_right (pow_le_one₀ hy (hyx.trans hx) (n := m)) ht
    nlinarith only [ha', hb, hc, hd]

theorem boundD {d m : ℕ} {w : Fin d → ℝ} (hw : w ∈ box d) {u : ℝ}
    (hu : 0 ≤ u) (i : Fin d) : |D d m w u| ≤ ((2 : ℝ)^d * m) * w i := by
  classical
  rw [pairD w u i]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hb (E : Finset (Fin d)) :
      |(-1 : ℝ)^E.card *
        ((max (1-u-(∑ j ∈ E, w j)) 0)^m -
          (max (1-u-(∑ j ∈ E, w j)-w i) 0)^m)| ≤ (m : ℝ) * w i := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact maxPowDiff (by linarith [sum_nonneg (s := E) fun j _ => (hw j).1.le])
      (hw i).1.le
  refine (sum_le_sum fun E _ => hb E).trans ?_
  rw [sum_const, nsmul_eq_mul, card_powerset]
  have hcard : ((univ : Finset (Fin d)).erase i).card ≤ d := by
    exact (Finset.card_le_card (erase_subset _ _)).trans_eq (by simp)
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hcard) (mul_nonneg (Nat.cast_nonneg m) (hw i).1.le)

theorem maxCubeDeriv (x : ℝ) :
    HasDerivAt (fun z : ℝ => (max z 0)^3) (3*(max x 0)^2) x := by
  have ha := hasDerivAt_abs_rpow x (p := 3) (by norm_num)
  have h3 (z : ℝ) : |z| ^ (3 : ℝ) = |z| ^ (3 : ℕ) := by
    exact_mod_cast Real.rpow_natCast |z| 3
  have h1 (z : ℝ) : |z| ^ ((3 : ℝ) - 2) = |z| := by norm_num
  simp_rw [h3, h1] at ha
  have h := (((hasDerivAt_id x).pow 3).add ha).div_const 2
  convert h using 1
  · ext z
    change (max z 0)^3 = (z^3 + |z|^3)/2
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz, abs_of_nonpos hz]
      ring
    · rw [max_eq_left hz, abs_of_nonneg hz]
      ring
  · rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, abs_of_nonpos hx]
      simp
      ring
    · rw [max_eq_left hx, abs_of_nonneg hx]
      simp
      ring

def F {k : ℕ} (w : Fin k → ℝ) (u : ℝ) : ℝ := D k 3 w 0 - D k 3 w u

def G {k : ℕ} (w : Fin k → ℝ) (u : ℝ) : ℝ := 3 * D k 2 w u

theorem continuousF (k : ℕ) : Continuous (fun p : (Fin k → ℝ) × ℝ => F p.1 p.2) := by
  unfold F
  exact ((continuousDZero k 3).comp continuous_fst).sub (continuousD k 3)

theorem continuousG (k : ℕ) : Continuous (fun p : (Fin k → ℝ) × ℝ => G p.1 p.2) := by
  unfold G
  exact continuous_const.mul (continuousD k 2)

theorem derivF {k : ℕ} (w : Fin k → ℝ) (u : ℝ) : HasDerivAt (F w) (G w u) u := by
  have hd (E : Finset (Fin k)) :
      HasDerivAt (fun z : ℝ => (-1 : ℝ)^E.card * (max (1-z-(∑ j ∈ E, w j)) 0)^3)
        ((-1 : ℝ)^E.card * (3*(max (1-u-(∑ j ∈ E, w j)) 0)^2 * (-1))) u := by
    have h := (((hasDerivAt_id u).const_sub 1).sub_const (∑ j ∈ E, w j))
    exact ((maxCubeDeriv _).comp u h).const_mul _
  unfold F G D
  convert (hasDerivAt_const u _).sub (HasDerivAt.fun_sum fun E _ => hd E) using 1
  simp only [zero_sub, ← sum_neg_distrib, mul_sum]
  apply sum_congr rfl
  intro E _
  ring


theorem boundD' {d m : ℕ} {w : Fin d → ℝ} (hw : w ∈ box d) {u : ℝ}
    (hu : 0 ≤ u) : |D d m w u| ≤ (2 : ℝ)^d := by
  unfold D
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _E ∈ (univ : Finset (Fin d)).powerset, (1 : ℝ) := by
      apply sum_le_sum
      intro E _
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
        abs_of_nonneg (le_max_right _ _)]
      exact pow_le_one₀ (le_max_right _ _) (max_le (by
        linarith [sum_nonneg (s := E) fun j _ => (hw j).1.le]) zero_le_one)
    _ = _ := by simp

-- A product of one-dimensional integrable powers controls the boundary singularities.
def expn (d : ℕ) : ℝ := ((d : ℝ)+1)⁻¹

def major {d : ℕ} (w : Fin d → ℝ) : ℝ := ∏ j, (w j) ^ (expn d - 1)

theorem integrableMajor (d : ℕ) : Integrable (major : (Fin d → ℝ) → ℝ) (mass d) := by
  rw [mass_eq]
  have h : -1 < expn d - 1 := by
    have : 0 < expn d := by unfold expn; positivity
    linarith
  have h' : Integrable (fun x : ℝ => x ^ (expn d - 1)) (volume.restrict J) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) h).1
  exact Integrable.fin_nat_prod (E := fun _ : Fin d => ℝ)
    (μ := fun _ => (volume : Measure ℝ).restrict J)
    (f := fun _ x => x ^ (expn d - 1)) (fun _ => h')

theorem divBound {d : ℕ} {w : Fin d → ℝ} (hw : w ∈ box d)
    {x K : ℝ} (hK : 0 < K) (hx : |x| ≤ K) (h : ∀ j, |x| ≤ K * w j) :
    x^2 / P w ≤ K^2 * major w := by
  have hp := ppos hw
  have hM : 0 < major w := prod_pos fun j _ => Real.rpow_pos_of_pos (hw j).1 _
  by_cases hx0 : x = 0
  · simp [hx0, mul_nonneg (sq_nonneg K) hM.le]
  let a := |x| / K
  have ha : 0 < a := div_pos (abs_pos.mpr hx0) hK
  have ha1 : a ≤ 1 := (div_le_one hK).mpr hx
  have he : 0 < expn d := by unfold expn; positivity
  have hde : (d : ℝ) * expn d ≤ 1 := by
    unfold expn
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have hprod : a ≤ ∏ j, (w j) ^ expn d := by
    calc
      a ≤ a ^ ((d : ℝ) * expn d) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge ha ha1 hde
      _ = ∏ _j : Fin d, a ^ expn d := by
        rw [prod_const, card_univ, Fintype.card_fin, mul_comm, Real.rpow_mul ha.le,
          Real.rpow_natCast]
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos ha _).le)
        intro j _
        exact Real.rpow_le_rpow ha.le ((div_le_iff₀ hK).mpr (by simpa [mul_comm] using h j)) he.le
  have hprod' : P w * major w = ∏ j, (w j) ^ expn d := by
    unfold P major
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    nth_rw 1 [← Real.rpow_one (w j)]
    rw [← Real.rpow_add (hw j).1]
    congr 1
    ring
  change |x| / K ≤ _ at hprod
  rw [div_le_iff₀ hK, ← hprod'] at hprod
  apply (div_le_iff₀ hp).mpr
  calc
    x^2 = |x| * |x| := by rw [← sq_abs]; ring
    _ ≤ K * |x| := mul_le_mul_of_nonneg_right hx (abs_nonneg x)
    _ ≤ K * (P w * major w * K) := mul_le_mul_of_nonneg_left hprod hK.le
    _ = _ := by ring

def ν : Measure ℝ := volume.restrict J

instance : IsFiniteMeasure ν where
  measure_univ_lt_top := by simp [ν, J, Real.volume_Ioc]

instance (k : ℕ) : SigmaFinite (mass k) :=
  inferInstanceAs (SigmaFinite (volume.restrict (box k)))

def μ (k : ℕ) : Measure ((Fin k → ℝ) × ℝ) := (mass k).prod ν

theorem aeBox (d : ℕ) : ∀ᵐ w ∂mass d, w ∈ box d :=
  ae_restrict_mem (measurableBox d)

theorem aeBoxJ (k : ℕ) : ∀ᵐ p ∂μ k, p.1 ∈ box k ∧ p.2 ∈ J := by
  rw [μ, ν, mass, Measure.prod_restrict]
  exact ae_restrict_mem ((measurableBox k).prod measurableSet_Ioc)

def dens {d : ℕ} (w : Fin d → ℝ) : ℝ := (D d 3 w 0)^2 / P w

theorem integrableDens (d : ℕ) : Integrable (dens : (Fin d → ℝ) → ℝ) (mass d) := by
  let K : ℝ := (2 : ℝ)^d * 3
  have hK : 0 < K := by dsimp [K]; positivity
  apply ((integrableMajor d).const_mul (K^2)).mono'
  · unfold dens
    exact (((continuousDZero d 3).measurable.pow_const 2).div
      (continuousP d).measurable).aestronglyMeasurable
  · filter_upwards [aeBox d] with w hw
    rw [Real.norm_eq_abs, dens, abs_of_nonneg (div_nonneg (sq_nonneg _) (ppos hw).le)]
    exact divBound hw hK ((boundD' hw le_rfl).trans (by dsimp [K]; linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) d]))
      (boundD hw le_rfl)

def slope {k : ℕ} (p : (Fin k → ℝ) × ℝ) : ℝ := (G p.1 p.2)^2 / P p.1

theorem integrableSlope (k : ℕ) : Integrable (slope (k := k)) (μ k) := by
  let K : ℝ := (2 : ℝ)^k * 6
  have hK : 0 < K := by dsimp [K]; positivity
  have hM : Integrable (fun p : (Fin k → ℝ) × ℝ => K^2 * major p.1 * (1 : ℝ)) (μ k) :=
    ((integrableMajor k).const_mul _).mul_prod (integrable_const _)
  apply hM.mono'
  · unfold slope
    exact (((continuousG k).measurable.pow_const 2).div
      ((continuousP k).comp continuous_fst).measurable).aestronglyMeasurable
  · filter_upwards [aeBoxJ k] with p hp
    have hu : 0 ≤ p.2 := hp.2.1.le
    rw [Real.norm_eq_abs, slope, abs_of_nonneg (div_nonneg (sq_nonneg _) (ppos hp.1).le), mul_one]
    apply divBound hp.1 hK
    · unfold G
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      dsimp [K]
      linarith [boundD' (m := 2) hp.1 hu, pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k]
    · intro j
      unfold G
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      dsimp [K]
      convert mul_le_mul_of_nonneg_left (boundD (m := 2) hp.1 hu j) (by norm_num : (0 : ℝ) ≤ 3) using 1
      ring

def snocEquiv (k : ℕ) : ((Fin k → ℝ) × ℝ) ≃ᵐ (Fin (k+1) → ℝ) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)).symm

theorem snocEquiv_apply (k : ℕ) (p : (Fin k → ℝ) × ℝ) :
    snocEquiv k p = Fin.snoc p.1 p.2 := by
  simp [snocEquiv, Fin.insertNthEquiv, MeasurableEquiv.prodComm]

theorem mpSnoc (k : ℕ) : MeasurePreserving (snocEquiv k) (μ k) (mass (k+1)) := by
  rw [μ, mass_eq, mass_eq]
  exact ((measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν) (Fin.last k)).symm)
    |>.comp Measure.measurePreserving_swap


-- Apply Cauchy–Schwarz on the product of the cube and the interval.
def X {k : ℕ} (p : (Fin k → ℝ) × ℝ) : ℝ := |F p.1 p.2| / Real.sqrt (P p.1)

def Z {k : ℕ} (p : (Fin k → ℝ) × ℝ) : ℝ := |G p.1 p.2| / Real.sqrt (P p.1)

theorem xp {k : ℕ} (p : (Fin k → ℝ) × ℝ) : 0 ≤ X p := by unfold X; positivity

theorem zp {k : ℕ} (p : (Fin k → ℝ) × ℝ) : 0 ≤ Z p := by unfold Z; positivity

theorem xsq {k : ℕ} {p : (Fin k → ℝ) × ℝ} (hp : p.1 ∈ box k) :
    (X p)^2 = (F p.1 p.2)^2 / P p.1 := by
  rw [X, div_pow, sq_abs, Real.sq_sqrt (ppos hp).le]

theorem zsq {k : ℕ} {p : (Fin k → ℝ) × ℝ} (hp : p.1 ∈ box k) :
    (Z p)^2 = slope p := by
  rw [Z, div_pow, sq_abs, Real.sq_sqrt (ppos hp).le, slope]

theorem xz {k : ℕ} {p : (Fin k → ℝ) × ℝ} (hp : p.1 ∈ box k) :
    X p * Z p = |F p.1 p.2 * G p.1 p.2| / P p.1 := by
  rw [X, Z, abs_mul, div_mul_div_comm, ← pow_two, Real.sq_sqrt (ppos hp).le]

theorem xCont (k : ℕ) : Measurable (X (k := k)) := by
  unfold X
  exact (continuousF k).abs.measurable.div ((continuousP k).comp continuous_fst).measurable.sqrt

theorem zCont (k : ℕ) : Measurable (Z (k := k)) := by
  unfold Z
  exact (continuousG k).abs.measurable.div ((continuousP k).comp continuous_fst).measurable.sqrt

theorem prodSnoc {k : ℕ} (w : Fin k → ℝ) (t : ℝ) : P (Fin.snoc w t) = P w * t := by
  rw [P, Fin.prod_univ_castSucc]
  simp [P]

theorem sqDom {k : ℕ} {p : (Fin k → ℝ) × ℝ} (hp : p.1 ∈ box k ∧ p.2 ∈ J) :
    (X p)^2 ≤ dens (snocEquiv k p) := by
  have ht := hp.2
  change 0 < p.2 ∧ p.2 ≤ 1 at ht
  rw [xsq hp.1, snocEquiv_apply, dens, snocD, prodSnoc]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (ppos hp.1) ht.1)
    (mul_le_of_le_one_right (ppos hp.1).le ht.2)

theorem intX (k : ℕ) : Integrable (fun p => (X p)^2) (μ k) := by
  apply ((mpSnoc k).integrable_comp_of_integrable (integrableDens (k+1))).mono'
  · exact ((xCont k).pow_const 2).aestronglyMeasurable
  · filter_upwards [aeBoxJ k] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sqDom hp

theorem intZ (k : ℕ) : Integrable (fun p => (Z p)^2) (μ k) :=
  (integrableSlope k).congr (by filter_upwards [aeBoxJ k] with p hp using (zsq hp.1).symm)

def kernel {k : ℕ} (p : (Fin k → ℝ) × ℝ) : ℝ := X p * Z p

theorem intKernel (k : ℕ) : Integrable (kernel (k := k)) (μ k) := by
  apply ((intX k).add (intZ k)).mono'
  · exact ((xCont k).mul (zCont k)).aestronglyMeasurable
  · exact ae_of_all _ fun p => by
      rw [kernel, Real.norm_of_nonneg (mul_nonneg (xp p) (zp p))]
      change X p * Z p ≤ X p ^ 2 + Z p ^ 2
      nlinarith [sq_nonneg (X p - Z p), mul_nonneg (xp p) (zp p)]

def b (k : ℕ) : ℝ := ∫ v, dens v ∂mass (k+1)

def c (k : ℕ) : ℝ := ∫ p, slope p ∂μ k

theorem bNonneg (k : ℕ) : 0 ≤ b k := by
  apply integral_nonneg_of_ae
  filter_upwards [aeBox (k+1)] with v hv using div_nonneg (sq_nonneg _) (ppos hv).le

theorem cNonneg (k : ℕ) : 0 ≤ c k := by
  apply integral_nonneg_of_ae
  filter_upwards [aeBoxJ k] with p hp using div_nonneg (sq_nonneg _) (ppos hp.1).le

theorem kernelBound (k : ℕ) : (∫ p, kernel p ∂μ k) ≤ Real.sqrt (b k * c k) := by
  have hmpX := (memLp_two_iff_integrable_sq ((xCont k).aestronglyMeasurable (μ := μ k))).mpr (intX k)
  have hmpZ := (memLp_two_iff_integrable_sq ((zCont k).aestronglyMeasurable (μ := μ k))).mpr (intZ k)
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all (μ k) xp) (ae_of_all (μ k) zp) (htwo ▸ hmpX) (htwo ▸ hmpZ)
  simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hh
  simp only [Nat.cast_ofNat, ← Real.sqrt_eq_rpow] at hh
  have hB : (∫ p, (X p)^2 ∂μ k) ≤ b k := by
    rw [b, ← (mpSnoc k).integral_comp' (f := snocEquiv k)]
    exact integral_mono_ae (intX k)
      ((mpSnoc k).integrable_comp_of_integrable (integrableDens (k+1)))
      (by filter_upwards [aeBoxJ k] with p hp using sqDom hp)
  have hC : (∫ p, (Z p)^2 ∂μ k) = c k := by
    exact integral_congr_ae (by filter_upwards [aeBoxJ k] with p hp using zsq hp.1)
  rw [hC] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)).trans_eq
    (Real.sqrt_mul (bNonneg k) _).symm)

theorem slopeIntegral (k : ℕ) :
    c k = ∫ w, (∫ u in (0 : ℝ)..1, (G w u)^2) / P w ∂mass k := by
  rw [c, μ, integral_prod _ (integrableSlope k)]
  apply integral_congr_ae
  filter_upwards [aeBox k] with w _
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp only [slope, ν, J, integral_div]

def tail {k : ℕ} (Y : ℝ) (w : Fin k → ℝ) : ℝ := Y - ∑ i, w i

theorem continuousTail (k : ℕ) (Y : ℝ) : Continuous (tail (k := k) Y) := by
  unfold tail
  exact continuous_const.sub
    (continuous_finsetSum (Finset.univ : Finset (Fin k)) fun i _ => continuous_apply i)

def slice (k : ℕ) (Y : ℝ) : Set (Fin k → ℝ) := {w | w ∈ box k ∧ tail Y w ∈ J}

theorem mSlice (k : ℕ) (Y : ℝ) : MeasurableSet (slice k Y) :=
  (measurableBox k).inter (measurableSet_Ioc.preimage (continuousTail k Y).measurable)

def weighted {k : ℕ} (Y : ℝ) (w : Fin k → ℝ) : ℝ :=
  (slice k Y).indicator (fun w => (F w (tail Y w))^2 / P w) w

theorem weightedBound {k : ℕ} (Y : ℝ) {w : Fin k → ℝ} (hw : w ∈ box k) :
    weighted Y w ≤ 2 * ∫ u, kernel (w,u) ∂ν := by
  have hP := ppos hw
  have hk : ∀ u : ℝ, 0 ≤ kernel (w,u) := fun u => mul_nonneg (xp _) (zp _)
  by_cases hs : w ∈ slice k Y
  · have ht : 0 < tail Y w ∧ tail Y w ≤ 1 := hs.2
    have hcontF : Continuous (F w) := (continuousF k).comp (f := fun u : ℝ => (w,u)) (continuous_const.prodMk continuous_id)
    have hcontG : Continuous (G w) := (continuousG k).comp (f := fun u : ℝ => (w,u)) (continuous_const.prodMk continuous_id)
    have hcont : Continuous (fun u => 2 * F w u * G w u) :=
      (continuous_const.mul hcontF).mul hcontG
    have hcontK : Continuous (fun u => kernel (w,u)) := by
      change Continuous (fun u => (|F w u| / Real.sqrt (P w)) * (|G w u| / Real.sqrt (P w)))
      exact (hcontF.abs.div_const (Real.sqrt (P w))).mul (hcontG.abs.div_const (Real.sqrt (P w)))
    have hder (u : ℝ) : HasDerivAt (fun z => (F w z)^2) (2 * F w u * G w u) u := by
      convert (derivF w u).pow 2 using 1
      simp
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := tail Y w) (fun u _ => hder u) (hcont.intervalIntegrable _ _)
    have hz : F w 0 = 0 := sub_self _
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at heq
    rw [weighted, indicator_of_mem hs, ← heq, ← intervalIntegral.integral_div]
    calc
      _ ≤ ∫ u in (0 : ℝ)..tail Y w, 2 * kernel (w,u) := by
        apply intervalIntegral.integral_mono_on ht.1.le
          ((hcont.div_const _).intervalIntegrable _ _)
          ((continuous_const.mul hcontK).intervalIntegrable _ _)
        intro u _
        change 2 * F w u * G w u / P w ≤ 2 * (X (w,u) * Z (w,u))
        rw [xz (p := (w,u)) hw]
        simpa [mul_div_assoc, mul_assoc] using
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_abs_self (F w u * G w u)) (by norm_num : (0:ℝ) ≤ 2))
            hP.le)
      _ ≤ ∫ u in (0 : ℝ)..1, 2 * kernel (w,u) :=
        intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2
          (ae_of_all _ fun u => mul_nonneg (by norm_num) (hk u))
          ((continuous_const.mul hcontK).intervalIntegrable _ _)
      _ = _ := by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]; rfl
  · rw [weighted, indicator_of_notMem hs]
    exact mul_nonneg (by norm_num) (integral_nonneg hk)

theorem weightedNN {k : ℕ} (Y : ℝ) (w : Fin k → ℝ) : 0 ≤ weighted Y w := by
  by_cases h : w ∈ slice k Y
  · rw [weighted, indicator_of_mem h]
    exact div_nonneg (sq_nonneg _) (ppos h.1).le
  · simp [weighted, indicator_of_notMem h]

theorem intWeighted (k : ℕ) (Y : ℝ) : Integrable (weighted Y : (Fin k → ℝ) → ℝ) (mass k) := by
  apply ((intKernel k).integral_prod_left.const_mul 2).mono'
  · unfold weighted
    have hF := (continuousF k).comp (continuous_id.prodMk (continuousTail k Y))
    exact (((hF.measurable.pow_const 2).div (continuousP k).measurable).indicator
      (mSlice k Y)).aestronglyMeasurable
  · filter_upwards [aeBox k] with w hw
    rw [Real.norm_of_nonneg (weightedNN Y w)]
    exact weightedBound Y hw

theorem weightedIntegral (k : ℕ) (Y : ℝ) :
    (∫ w, weighted Y w ∂mass k) ≤ 2 * Real.sqrt (b k * c k) := by
  calc
    _ ≤ ∫ w, 2 * ∫ u, kernel (w,u) ∂ν ∂mass k := integral_mono_ae (intWeighted k Y)
      ((intKernel k).integral_prod_left.const_mul 2)
      (by filter_upwards [aeBox k] with w hw using weightedBound Y hw)
    _ = 2 * ∫ p, kernel p ∂μ k := by rw [integral_const_mul, ← integral_prod _ (intKernel k)]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (kernelBound k) (by norm_num)


-- Exchanging an explicit coordinate with the eliminated coordinate is a fiberwise reflection.
def swapW {k : ℕ} (Y : ℝ) (i : Fin k) (w : Fin k → ℝ) : Fin k → ℝ :=
  Function.update w i (tail Y w)

theorem sumUpdate {k : ℕ} (i : Fin k) (w : Fin k → ℝ) (a : ℝ) :
    ∑ j, Function.update w i a j = a + (∑ j, w j) - w i := by
  classical
  rw [← Finset.sum_erase_add _ _ (mem_univ i), ← Finset.sum_erase_add _ w (mem_univ i)]
  rw [Function.update_self]
  have h : ∑ j ∈ Finset.univ.erase i, Function.update w i a j =
      ∑ j ∈ Finset.univ.erase i, w j := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h]
  ring

theorem tailSwap {k : ℕ} (Y : ℝ) (i : Fin k) (w : Fin k → ℝ) :
    tail Y (swapW Y i w) = w i := by
  simp only [tail, swapW, sumUpdate]
  ring

theorem invSwap {k : ℕ} (Y : ℝ) (i : Fin k) : Function.Involutive (swapW Y i) := by
  intro w
  ext j
  by_cases h : j = i
  · subst j
    rw [swapW, Function.update_self, tailSwap]
  · simp [swapW, Function.update_of_ne h]

theorem snocSwap {k : ℕ} (Y : ℝ) (i : Fin k) (w : Fin k → ℝ) :
    Fin.snoc (swapW Y i w) (tail Y (swapW Y i w)) =
      Fin.snoc w (tail Y w) ∘ Equiv.swap i.castSucc (Fin.last k) := by
  classical
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [tailSwap, Equiv.swap_apply_right]
  · by_cases h : j = i
    · subst j
      simp [swapW, Equiv.swap_apply_left]
    · have hh : j.castSucc ≠ i.castSucc := fun hh => h (Fin.castSucc_injective _ hh)
      simp [swapW, Function.update_of_ne h, Equiv.swap_apply_of_ne_of_ne hh (Fin.castSucc_ne_last j)]

theorem sliceEquiv {k : ℕ} (Y : ℝ) (w : Fin k → ℝ) :
    w ∈ slice k Y ↔ Fin.snoc w (tail Y w) ∈ box (k+1) := by
  constructor
  · intro h j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.snoc_last, J, Set.mem_Ioc] using h.2
    · simpa only [Fin.snoc_castSucc] using h.1 i
  · intro h
    exact ⟨fun i => by simpa only [Fin.snoc_castSucc] using h i.castSucc,
      by simpa only [Fin.snoc_last, J, Set.mem_Ioc] using h (Fin.last k)⟩

theorem sliceSwap {k : ℕ} (Y : ℝ) (i : Fin k) (w : Fin k → ℝ) :
    swapW Y i w ∈ slice k Y ↔ w ∈ slice k Y := by
  rw [sliceEquiv, sliceEquiv, snocSwap]
  constructor
  · intro h j
    simpa using h (Equiv.swap i.castSucc (Fin.last k) j)
  · exact fun h j => h _

theorem mpSwap {k : ℕ} (Y : ℝ) (i : Fin k) : MeasurePreserving (swapW Y i) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    let cst (v : Fin n → ℝ) : ℝ := Y - ∑ j, v j
    have hsk : MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => (p.1, cst p.1 - p.2))
        ((volume : Measure (Fin n → ℝ)).prod volume) ((volume : Measure (Fin n → ℝ)).prod volume) :=
      (MeasurePreserving.id volume).skew_product (g := fun v x => cst v - x)
        (by dsimp [Function.uncurry, cst]; fun_prop)
        (ae_of_all _ fun v => (volume.measurePreserving_sub_left (cst v)).map_eq)
    have h := he.symm.comp (Measure.measurePreserving_swap.comp (hsk.comp (Measure.measurePreserving_swap.comp he)))
    convert h using 1
    funext w
    change swapW Y i w = e.symm (cst (e w).2 - (e w).1, (e w).2)
    funext j
    have hs : tail Y w = cst (e w).2 - (e w).1 := by
      change Y - ∑ j, w j = (Y - ∑ j, w (i.succAbove j)) - w i
      rw [Fin.sum_univ_succAbove w i]
      ring
    refine i.succAboveCases ?_ (fun j => ?_) j
    · simpa [e, swapW, Fin.insertNthEquiv] using hs
    · simp [e, swapW, Fin.insertNthEquiv, Fin.removeNth]

def swapEquiv {k : ℕ} (Y : ℝ) (i : Fin k) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toEquiv := ⟨swapW Y i, swapW Y i, invSwap Y i, invSwap Y i⟩
  measurable_toFun := (mpSwap Y i).measurable
  measurable_invFun := (mpSwap Y i).measurable

def traced {k : ℕ} (Y : ℝ) (w : Fin k → ℝ) : ℝ :=
  (slice k Y).indicator (fun w => dens (Fin.snoc w (tail Y w))) w

theorem weightedEq {k : ℕ} (Y : ℝ) (w : Fin k → ℝ) :
    weighted Y w = traced Y w * tail Y w := by
  by_cases h : w ∈ slice k Y
  · rw [weighted, traced, indicator_of_mem h, indicator_of_mem h, dens, prodSnoc, snocD]
    have ht : 0 < tail Y w := h.2.1
    field_simp [ht.ne', (ppos h.1).ne']
    rfl
  · simp [weighted, traced, indicator_of_notMem h]

theorem tracedSwap {k : ℕ} (Y : ℝ) (i : Fin k) (w : Fin k → ℝ) :
    traced Y (swapW Y i w) = traced Y w := by
  have hs := sliceSwap Y i w
  by_cases h : w ∈ slice k Y
  · rw [traced, traced, indicator_of_mem (hs.mpr h), indicator_of_mem h, snocSwap]
    unfold dens P
    rw [permD]
    rw [show (∏ j, (Fin.snoc w (tail Y w) ∘ Equiv.swap i.castSucc (Fin.last k)) j) =
      ∏ j, Fin.snoc w (tail Y w) j from Equiv.prod_comp _ _]
  · simp [traced, indicator_of_notMem h, indicator_of_notMem (mt hs.mp h)]

theorem traceSum {k : ℕ} (Y : ℝ) (w : Fin k → ℝ) :
    Y * traced Y w = (∑ i, weighted Y (swapW Y i w)) + weighted Y w := by
  simp_rw [weightedEq, tracedSwap, tailSwap, ← mul_sum, tail]
  ring

theorem indicatorBoxWeighted (k : ℕ) (Y : ℝ) :
    (box k).indicator (weighted Y) = (weighted Y : (Fin k → ℝ) → ℝ) := by
  funext w
  by_cases h : w ∈ box k
  · simp [indicator_of_mem h]
  · have hs : w ∉ slice k Y := fun hs => h hs.1
    simp [indicator_of_notMem h, weighted, indicator_of_notMem hs]

theorem indicatorBoxTraced (k : ℕ) (Y : ℝ) :
    (box k).indicator (traced Y) = (traced Y : (Fin k → ℝ) → ℝ) := by
  funext w
  by_cases h : w ∈ box k
  · simp [indicator_of_mem h]
  · have hs : w ∉ slice k Y := fun hs => h hs.1
    simp [indicator_of_notMem h, traced, indicator_of_notMem hs]

theorem traceIntegral (k : ℕ) (Y : ℝ) :
    Y * (∫ w, traced Y w ∂mass k) = ((k : ℝ)+1) * (∫ w, weighted Y w ∂mass k) := by
  have hw : Integrable (weighted Y : (Fin k → ℝ) → ℝ) := by
    rw [← indicatorBoxWeighted k Y, integrable_indicator_iff (measurableBox k)]
    exact intWeighted k Y
  have hsw (i : Fin k) : Integrable (fun w => weighted Y (swapW Y i w)) :=
    (mpSwap Y i).integrable_comp_of_integrable hw
  rw [mass, ← integral_indicator (measurableBox k), indicatorBoxTraced,
    ← integral_const_mul]
  simp_rw [traceSum]
  rw [integral_add (integrable_finsetSum _ fun i _ => hsw i) hw,
    integral_finsetSum _ (fun i _ => hsw i)]
  have he (i : Fin k) : (∫ w, weighted Y (swapW Y i w)) = ∫ w, weighted Y w :=
    (mpSwap Y i).integral_comp' (f := swapEquiv Y i) _
  simp_rw [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← integral_indicator (measurableBox k), indicatorBoxWeighted]
  ring

theorem traceZero (k : ℕ) (Y : ℝ) (hY : ((k+1 : ℕ) : ℝ) < Y) :
    (∫ w, traced Y w ∂mass k) = 0 := by
  have hs : ∀ w, w ∉ slice k Y := by
    intro w hw
    have hsum : ∑ j, w j ≤ (k : ℝ) := by
      simpa using (sum_le_sum (s := (univ : Finset (Fin k))) fun j _ => (hw.1 j).2)
    have ht : tail Y w ≤ 1 := hw.2.2
    unfold tail at ht
    push_cast at hY
    linarith
  simp [traced, indicator_of_notMem (hs _)]

end
end GoldbachTrace

open GoldbachTrace in
theorem Conjectures.Goldbach.FixedEvenAllSmallCubicSimplexTraceBound : (by
  classical
  exact ∀ (k : ℕ) (Y : ℝ), 0 < Y →
    let cube := fun d : ℕ => {w : Fin d → ℝ | ∀ j, 0 < w j ∧ w j ≤ 1}
    let D := fun (d m : ℕ) (w : Fin d → ℝ) (u : ℝ) =>
      ∑ E ∈ (Finset.univ : Finset (Fin d)).powerset,
        (-1 : ℝ)^E.card * (max (1-u-(∑ j ∈ E, w j)) 0)^m
    let B := (∫ v in cube (k+1), (D (k+1) 3 v 0)^2 / (∏ j, v j)) /
      ((k+1).factorial : ℝ)
    let C := (∫ w in cube k,
        (∫ u in (0 : ℝ)..1, (3*D k 2 w u)^2) / (∏ j, w j)) / (k.factorial : ℝ)
    let A := (∫ w in cube k,
        let t := Y - ∑ j, w j
        if 0 < t ∧ t ≤ 1 then
          (D (k+1) 3 (Fin.snoc w t) 0)^2 / ((∏ j, w j)*t) else 0) /
      ((k+1).factorial : ℝ)
    (((k+1 : ℕ) : ℝ) < Y → A = 0) ∧
    A ≤ 2 * Real.sqrt (((k+1 : ℕ) : ℝ)*B*C) / Y) := by
  intro k Y hY
  let A₀ := ∫ w, traced Y w ∂mass k
  let At := (∫ w in box k,
        let t := Y - ∑ j, w j
        if 0 < t ∧ t ≤ 1 then
          (D (k+1) 3 (Fin.snoc w t) 0)^2 / ((∏ j, w j)*t) else 0)
  have hA : At = A₀ := by
    apply integral_congr_ae
    filter_upwards [aeBox k] with w hw
    change (if 0 < tail Y w ∧ tail Y w ≤ 1 then
      (D (k+1) 3 (Fin.snoc w (tail Y w)) 0)^2 / (P w * tail Y w) else 0) = traced Y w
    by_cases ht : 0 < tail Y w ∧ tail Y w ≤ 1
    · have hs : w ∈ slice k Y := ⟨hw, ht⟩
      rw [ite_eq_left ht, traced, indicator_of_mem hs, GoldbachTrace.dens, prodSnoc]
    · have hs : w ∉ slice k Y := fun hs => ht hs.2
      rw [ite_eq_right ht, traced, indicator_of_notMem hs]
  change (((k+1 : ℕ) : ℝ) < Y → At / ((k+1).factorial : ℝ) = 0) ∧ At / ((k+1).factorial : ℝ) ≤
    2 * Real.sqrt (((k+1 : ℕ) : ℝ) * (b k / ((k+1).factorial : ℝ)) *
      ((∫ w, (∫ u in (0 : ℝ)..1, (G w u)^2) / P w ∂mass k) / (k.factorial : ℝ))) / Y
  rw [hA, ← slopeIntegral]
  constructor
  · intro h
    change (∫ w, traced Y w ∂mass k) / _ = 0
    rw [traceZero k Y h, zero_div]
  · let n : ℝ := (k : ℝ) + 1
    let f : ℝ := (k.factorial : ℝ)
    have hn : 0 < n := by dsimp [n]; positivity
    have hf : 0 < f := by dsimp [f]; exact_mod_cast Nat.factorial_pos k
    have hfac : ((k+1).factorial : ℝ) = n * f := by
      rw [Nat.factorial_succ]
      push_cast
      rfl
    have heq : Y * A₀ = n * (∫ w, weighted Y w ∂mass k) := traceIntegral k Y
    have hbound := weightedIntegral k Y
    have harg : n * (b k / (n * f)) * (c k / f) = (b k * c k) / f^2 := by
      field_simp [hn.ne', hf.ne']
    change A₀ / ((k+1).factorial : ℝ) ≤ _
    rw [hfac]
    push_cast
    change A₀ / (n*f) ≤ 2 * Real.sqrt (n * (b k / (n*f)) * (c k / f)) / Y
    rw [harg, Real.sqrt_div (mul_nonneg (bNonneg k) (cNonneg k)), Real.sqrt_sq hf.le]
    apply (div_le_div_iff₀ (mul_pos hn hf) hY).mpr
    calc
      A₀ * Y = n * (∫ w, weighted Y w ∂mass k) := by linarith only [heq]
      _ ≤ n * (2 * Real.sqrt (b k * c k)) := mul_le_mul_of_nonneg_left hbound hn.le
      _ = 2 * (Real.sqrt (b k * c k) / f) * (n*f) := by field_simp
