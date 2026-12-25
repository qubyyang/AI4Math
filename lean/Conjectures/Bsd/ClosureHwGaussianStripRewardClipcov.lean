import Mathlib
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout
import Conjectures.Bsd.ClosureHwCanonicalFirstPowerScore

open MeasureTheory
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

private lemma stripPayInner (q q' : Strip) (d : Recipe) (h φ x y : ℝ) :
    (∫ v : ℝ × ℝ, q.pay q' d h x y v.1 (rot φ v).1 ∂gauss.prod gauss) =
      q.f x * q'.f y * (q.bankAt x * q'.bankAt y +
        h * clipCov φ (q.clipAt x) (q'.clipAt y) +
        d.η ^ 2 / 3 * clipCov φ (q.clipAt x / d.η) (q'.clipAt y / d.η)) := by
  have hm : Measurable (fun v : ℝ × ℝ => q.pay q' d h x y v.1 v.2) := by
    unfold Strip.pay clip
    fun_prop
  have eq := int_map (pair_mp φ) (fun v : ℝ × ℝ => q.pay q' d h x y v.1 v.2)
    hm.aestronglyMeasurable
  change (∫ v : ℝ × ℝ, q.pay q' d h x y v.1 (rot φ v).1 ∂gauss.prod gauss) = _ at eq
  rw [eq]
  unfold Strip.pay clipCov
  rw [integral_const_mul, integral_add _ ((clip_prod_int _ _).const_mul _),
    integral_add (integrable_const _) ((clip_prod_int _ _).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  exact (integrable_const _).add ((clip_prod_int _ _).const_mul _)

private lemma stripPayIntegrable (q q' : Strip) (d : Recipe) (h φ : ℝ) (p : PPIdx) :
    Integrable (fun z : RailPoint =>
      q.pay q' d h z.1 (z.1 + shift p) z.2.1 (rot φ z.2).1)
      ((volume.restrict (q.meet q' p)).prod (gauss.prod gauss)) := by
  let B : ℝ → ℝ := fun x =>
    |q.f x * q'.f (x + shift p)| *
      (|q.bankAt x * q'.bankAt (x + shift p)| +
        |h| * (|q.clipAt x| * |q'.clipAt (x + shift p)|) +
        |d.η ^ 2 / 3| * (|q.clipAt x / d.η| * |q'.clipAt (x + shift p) / d.η|))
  have hc : Continuous B := by
    unfold B Strip.f Strip.bankAt Strip.clipAt
    fun_prop
  have hb : IntegrableOn B q.band volume := hc.integrableOn_Ioc
  have hi : Integrable B (volume.restrict (q.meet q' p)) :=
    hb.mono_set (fun _ hx => hx.1)
  apply intable_of_bound (fun z : RailPoint => B z.1) (hi.comp_fst (gauss.prod gauss))
  · apply Measurable.aestronglyMeasurable
    unfold Strip.pay Strip.f Strip.bankAt Strip.clipAt rot clip
    fun_prop
  · intro z
    unfold B Strip.pay
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_add_le ..).trans
    apply add_le_add
    · apply (abs_add_le ..).trans
      apply add_le_add le_rfl
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (clip_prod_le ..) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (clip_prod_le ..) (abs_nonneg _)

theorem Conjectures.Bsd.ClosureHwGaussianStripRewardClipcov : (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ (∀ (q q' : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe) (χ : Conjectures.Bsd.SeedTests.Window.Color) (p : Conjectures.Bsd.SeedTests.Window.PPIdx), p.1 ∈ S → q.reward q' d R χ p = Conjectures.Bsd.SeedTests.Window.weight p * MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p) + q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p)) + d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) (q.clipAt x / d.η) (q'.clipAt (x + Conjectures.Bsd.SeedTests.Window.shift p) / d.η)))) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (χ : Conjectures.Bsd.SeedTests.Window.Color), (∀ a, (L.step a).q.1 ∈ S) → L.reward R χ = ∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)) (fun x => (L.slot (L.step a).low).f x * (L.slot (L.step a).high).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) * ((L.slot (L.step a).low).bankAt x * (L.slot (L.step a).high).bankAt (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) + (L.slot (L.step a).low).σ * (L.slot (L.step a).high).σ * Conjectures.Bsd.SeedTests.Window.hue χ (L.step a).q * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ (L.step a).q) ((L.slot (L.step a).low).clipAt x) ((L.slot (L.step a).high).clipAt (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q)) + L.d.η ^ 2 / 3 * Conjectures.Bsd.SeedTests.Window.clipCov (Conjectures.Bsd.SeedTests.Window.ppAngle θ (L.step a).q) ((L.slot (L.step a).low).clipAt x / L.d.η) ((L.slot (L.step a).high).clipAt (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) / L.d.η)))) := by
  intro S θ
  obtain ⟨R, hR, _⟩ := Conjectures.Bsd.ClosureHwCanonicalFirstPowerScore S θ
  have hs (q q' : Strip) (d : Recipe) (χ : Color) (p : PPIdx) (hp : p.1 ∈ S) :
      q.reward q' d R χ p = weight p * ∫ x in q.meet q' p,
        q.f x * q'.f (x + shift p) * (q.bankAt x * q'.bankAt (x + shift p) +
          q.σ * q'.σ * hue χ p * clipCov (ppAngle θ p)
            (q.clipAt x) (q'.clipAt (x + shift p)) +
          d.η ^ 2 / 3 * clipCov (ppAngle θ p)
            (q.clipAt x / d.η) (q'.clipAt (x + shift p) / d.η)) := by
    have hm : R.strip p.1 (q.meet q' p) =
        (volume.restrict (q.meet q' p)).prod (gauss.prod gauss) := by
      rw [Tracks.strip, dite_eq_left hp, Rail.strip, hR p.1 hp,
        show Prod.fst ⁻¹' (q.meet q' p) = (q.meet q' p) ×ˢ (Set.univ : Set (ℝ × ℝ))
          by ext; simp,
        ← Measure.prod_restrict, Measure.restrict_univ]
    rw [Strip.reward, hm, integral_prod _
      (stripPayIntegrable q q' d (q.σ * q'.σ * hue χ p) (ppAngle θ p) p)]
    apply congrArg (fun t : ℝ => weight p * t)
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x =>
      stripPayInner q q' d (q.σ * q'.σ * hue χ p) (ppAngle θ p) x (x + shift p)
  refine ⟨R, hR, hs, ?_⟩
  intro I E _ _ L χ hL
  unfold Layout.reward
  exact Finset.sum_congr rfl fun a _ => hs _ _ L.d χ (L.step a).q (hL a)
