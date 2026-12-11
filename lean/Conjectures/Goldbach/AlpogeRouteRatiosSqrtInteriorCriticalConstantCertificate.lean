import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinTotalInterior

namespace CriticalCertificateCombine

theorem combine {C A θ κ : ℝ} (hC : 0 < C) (hA : 0 < A) (hCA : C ≤ A) :
    (max 1 (A / C)) ^ κ * C ^ (1 - θ) * A ^ θ =
      A ^ (θ + κ) * C ^ (1 - θ - κ) := by
  rw [max_eq_right ((le_div_iff₀ hC).mpr (by simpa using hCA)),
    Real.div_rpow hA.le hC.le, Real.rpow_add hA θ κ, Real.rpow_sub hC (1 - θ) κ]
  ring

theorem shifted_weight {n γ a x u m : ℝ} (hn : 0 < n)
    (hx : x = Real.log (2 * n) + a)
    (hmax : Real.exp (-γ * x) * x ^ m ≤ Real.exp (-γ * u) * u ^ m) :
    n ^ (-γ) * x ^ m ≤ Real.exp (γ * (Real.log 2 + a - u)) * u ^ m := by
  have hlog : Real.log n = x - (Real.log 2 + a) := by
    rw [hx, Real.log_mul (by norm_num) hn.ne']
    ring
  have hfactor : n ^ (-γ) = Real.exp (γ * (Real.log 2 + a)) * Real.exp (-γ * x) := by
    rw [Real.rpow_def_of_pos hn, hlog, ← Real.exp_add]
    congr 1
    ring
  calc
    n ^ (-γ) * x ^ m = Real.exp (γ * (Real.log 2 + a)) *
        (Real.exp (-γ * x) * x ^ m) := by rw [hfactor, mul_assoc]
    _ ≤ Real.exp (γ * (Real.log 2 + a)) *
        (Real.exp (-γ * u) * u ^ m) := mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le
    _ = Real.exp (γ * (Real.log 2 + a - u)) * u ^ m := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

end CriticalCertificateCombine

namespace CriticalCertificateLogProduct

theorem bound {L b : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b) :
    (1 + 100 * L) ^ b * ((1 + (30 * L + 60)) ^ (5 : ℕ) - 1) ≤
      (100 : ℝ) ^ b * (30 : ℝ) ^ 5 * (L + 61 / 30) ^ (b + 5) := by
  let x := L + 61 / 30
  have hx : 0 < x := by dsimp [x]; linarith
  have hbase : 1 + 100 * L ≤ 100 * x := by dsimp [x]; linarith
  have hpow := Real.rpow_le_rpow (show 0 ≤ 1 + 100 * L by positivity) hbase hb
  have hheight : 1 + (30 * L + 60) = 30 * x := by dsimp [x]; ring
  have hh : (1 + (30 * L + 60)) ^ (5 : ℕ) - 1 ≤ (30 * x) ^ (5 : ℕ) := by
    rw [hheight]
    exact sub_le_self _ zero_le_one
  change _ ≤ (100 : ℝ) ^ b * (30 : ℝ) ^ 5 * x ^ (b + 5)
  calc
    _ ≤ (1 + 100 * L) ^ b * (30 * x) ^ (5 : ℕ) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (100 * x) ^ b * (30 * x) ^ (5 : ℕ) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 100) hx.le, mul_pow,
        Real.rpow_add hx b 5,
        show x ^ (5 : ℝ) = x ^ (5 : ℕ) from Real.rpow_natCast x 5]
      ring

end CriticalCertificateLogProduct

namespace CriticalCertificateMaximum

theorem maximum {γ m x₀ x : ℝ} (hγ : 0 < γ) (hm : 0 ≤ m)
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) :
    let u := max x₀ (m/γ)
    Real.exp (-γ*x) * x^m ≤ Real.exp (-γ*u) * u^m := by
  let u := max x₀ (m/γ)
  change Real.exp (-γ*x) * x^m ≤ Real.exp (-γ*u) * u^m
  have hx0 : 0 < x := hx₀.trans_le hx
  have hu : 0 < u := hx₀.trans_le (le_max_left _ _)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx0 hu)
  rw [Real.log_div hx0.ne' hu.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hm
  have heq : m*(x/u-1) = (m/u)*(x-u) := by
    field_simp [hu.ne']
  rw [heq] at hmul
  have hslope : (m/u)*(x-u) ≤ γ*(x-u) := by
    by_cases hux : u ≤ x
    · have hmu₁ : m/γ ≤ u := le_max_right _ _
      have hmu : m/u ≤ γ := (div_le_iff₀ hu).mpr <| by
        simpa only [mul_comm] using (div_le_iff₀ hγ).mp hmu₁
      exact mul_le_mul_of_nonneg_right hmu (sub_nonneg.mpr hux)
    · have hmax : u = m/γ := by
        apply max_eq_right
        by_contra! hl
        have he : u = x₀ := max_eq_left hl.le
        exact hux (he ▸ hx)
      have hmγ : m = u*γ := (div_eq_iff hγ.ne').mp hmax.symm
      have hs : m/u = γ := (div_eq_iff hu.ne').mpr (hmγ.trans (mul_comm u γ))
      rw [hs]
  have hh := hmul.trans hslope
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hu, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hh]

end CriticalCertificateMaximum

namespace CriticalCertificateThreshold

theorem budget {C J lossPower B : ℝ}
    (hC : 0 ≤ C) (hJ : 0 < J) (hp : 0 < lossPower) (hB : 0 ≤ B)
    (h : C ≤ (B / J) ^ (1 / lossPower)) :
    J * C ^ lossPower ≤ B := by
  calc
    J * C ^ lossPower ≤ J * ((B / J) ^ (1 / lossPower)) ^ lossPower :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hC h hp.le) hJ.le
    _ = B := by
      rw [← Real.rpow_mul (div_nonneg hB hJ.le), one_div_mul_cancel hp.ne',
        Real.rpow_one, mul_div_cancel₀ B hJ.ne']

theorem threshold {C J lossPower cap : ℝ}
    (hC : 0 ≤ C) (hJ : 0 < J) (hp : 0 < lossPower)
    (h : C ≤ min cap (((3 / 32 : ℝ) / J) ^ (1 / lossPower))) :
    J * C ^ lossPower ≤ 3 / 32 :=
  budget hC hJ hp (by norm_num) (le_min_iff.mp h).2

end CriticalCertificateThreshold

set_option maxHeartbeats 3000000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let raw := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1-b) (1-a) s t
    let box := fun (q : ℕ) (η : ℝ) (a b s t : ℂ) =>
      a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))
    let M := fun (q : ℕ) [NeZero q] (a b s t V : ℂ) =>
      if a+b=1 then Filter.Tendsto (fun z : ℂ => raw q z b s t)
        (nhdsWithin a {a}ᶜ) (nhds V) else V = raw q a b s t
    let RC := fun (ω : ℝ) =>
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, box q η a b s t → ∃ V : ℂ,
          M q a b s t V ∧
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - V‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let R := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ.LFunction a * (star χ).LFunction b /
        (χ.LFunction s * (star χ).LFunction t)
    let E := fun (q : ℕ) [NeZero q] (a b s t : ℂ) => R q a b s t-regularMain q a b s t
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let signedH := fun (q : ℕ) [NeZero q] (a b : ℂ) =>
      (Me q 0 : ℂ)*Xqe q 0 a*Xqe q 0 b-(Me q 1 : ℂ)*Xqe q 1 a*Xqe q 1 b
    let signedR := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))
    let F := fun (q : ℕ) [NeZero q] (s t u v : ℂ) =>
      let a := s+u
      let b := t+v
      W s t * (signedR q a b s t -
        ((Me q 0 : ℂ)-(Me q 1 : ℂ))*ζq q (a+b)*Bq q a b s t -
        signedH q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t)
    GRH → ∀ (η ρ C₀ C₁ B ω ε τ : ℝ),
      0 < η → η ≤ 1/16 → 0 < ρ → ρ ≤ η/4 →
      0 < C₀ → 0 < C₁ → 0 ≤ B → 0 < ω → ω ≤ 1/2 → 0 < ε → 0 < τ →
      ∀ P : ℕ, 4 ≤ P → 4 ≤ τ*Real.sqrt P →
    let K := fun P : ℕ => ∏ p ∈ (Finset.range P).filter Nat.Prime,
      (((p : ℝ)/(p-1))/(1-1/Real.sqrt p))
    let θ := 8*(η+ρ)
    let A := fun (q : ℕ) (L : ℝ) => C₀*(q : ℝ)^(1-ω+ε)*(1+100*L)^B
    let U := fun (q : ℕ) (L : ℝ) => C₁*(q : ℝ)^11*(4+400*L)^10
    let s := (1-θ)*(1-ω+ε)+11*θ
    let b := (1-θ)*B+10*θ
    let D := Real.exp 1 * (max 1 (4^10*C₁/C₀))^(Real.sqrt 2/Real.cosh (36*Real.pi*Real.log 6)) * C₀^(1-θ)*(4^10*C₁)^θ
    let H := fun q : ℕ => 30*Real.log (2*(q : ℝ))+60
    let spectrum := fun y : ℝ => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let term := fun (q : ℕ) [NeZero q] =>
      ∫ p : ℝ × ℝ in {p | |p.1| ≤ H q ∧ |p.2| ≤ H q},
        ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q (spectrum p.1) (spectrum p.2) u v) 0) 0‖
    let B₀ : ℝ := 4000000000000000000
    let κ := Real.sqrt 2/Real.cosh (36*Real.pi*Real.log 6)
    let γ := 1-s-2*η-τ
    let lossPower := 1-θ-κ
    let a₀ : ℝ := 61/30
    let m := b+5
    let u := max (Real.log (2*B₀)+a₀) (m/γ)
    let J := (65*Real.exp 22)/(η*ρ^2) * (4^10*C₁)^(θ+κ) * K P * (16/25) *
      (100 : ℝ)^b * 30^5 * Real.exp (γ*(Real.log 2+a₀-u)) * u^m
    0 < γ → 0 < lossPower →
      C₀ ≤ min (4^10*C₁) (((3/32)/J)^(1/lossPower)) →
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      let Q := N.divisors.filter (fun q => 3 ≤ q)
      (∀ (q : ℕ) [NeZero q], q ∈ Q →
        let L := Real.log (2*(q : ℝ))
        ∀ z w : ℂ, z.re = 1/2+η → w.re = 1/2+η → |z.im| ≤ H q → |w.im| ≤ H q →
          (∀ a b : ℂ, a.re = 1/2 → b.re = 1/2 → |a.im| ≤ 100*L → |b.im| ≤ 100*L →
            a+b ≠ 1 → ‖E q a b z w‖ ≤ A q L) ∧
          (∀ a b : ℂ, |a.re-1/2| ≤ 1/8 → |b.re-1/2| ≤ 1/8 →
            |a.im| ≤ 100*L → |b.im| ≤ 100*L → a+b ≠ 1 → ‖E q a b z w‖ ≤ U q L)) →
      (N : ℝ)^(2*η)/(N.totient : ℝ) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else @term q ⟨hq⟩) ≤ 3/32) := by
  classical
  dsimp only
  intro hGRH η ρ C₀ C₁ B ω ε τ hη hη' hρ hρ' hC₀ hC₁ hB hω hω' hε hτ P hP hP'
  intro hγ hLoss hContract N hN hBox
  let K : ℝ := ∏ p ∈ (Finset.range P).filter Nat.Prime,
    ((p : ℝ) / (p - 1)) / (1 - 1 / Real.sqrt p)
  let θ : ℝ := 8 * (η + ρ)
  let s : ℝ := (1 - θ) * (1 - ω + ε) + 11 * θ
  let b : ℝ := (1 - θ) * B + 10 * θ
  let κ : ℝ := Real.sqrt 2 / Real.cosh (36 * Real.pi * Real.log 6)
  let γ : ℝ := 1 - s - 2 * η - τ
  let ℓ : ℝ := 1 - θ - κ
  let A : ℝ := 4^10 * C₁
  let L : ℝ := Real.log (2 * (N : ℝ))
  let x : ℝ := L + 61 / 30
  let x₀ : ℝ := Real.log (2 * 4000000000000000000) + 61 / 30
  let m : ℝ := b + 5
  let u : ℝ := max x₀ (m / γ)
  let V : ℝ := Real.exp (γ * (Real.log 2 + 61 / 30 - u)) * u ^ m
  let J : ℝ := (65 * Real.exp 22) / (η * ρ^2) * A ^ (θ + κ) * K * (16 / 25) *
      (100 : ℝ)^b * 30^5 * Real.exp (γ * (Real.log 2 + 61 / 30 - u)) * u ^ m
  change 0 < γ at hγ
  change 0 < ℓ at hLoss
  change C₀ ≤ min A ((3 / 32 / J) ^ (1 / ℓ)) at hContract
  have hbase := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinTotalInterior
    hGRH η ρ C₀ C₁ B ω ε τ hη hη' hρ hρ' hC₀ hC₁ hB hω hω' hε hτ P hP hP' N hN hBox
  let T : ℝ := (65 * Real.exp 21) / (η * ρ^2)
  change _ ≤ T * (Real.exp 1 * (max 1 (A / C₀)) ^ κ * C₀ ^ (1 - θ) * A ^ θ) * K *
    (N : ℝ) ^ (s + 2 * η + τ - 1) * (1 + 100 * L) ^ b * (16 / 25) *
    ((1 + (30 * L + 60)) ^ (5 : ℕ) - 1) at hbase
  have hA : 0 < A := by dsimp [A]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hK : 0 < K := by
    dsimp only [K]
    apply Finset.prod_pos
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hsqrt : 1 < Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hden : 0 < 1 - 1 / Real.sqrt (p : ℝ) := by
      apply sub_pos.mpr
      exact (div_lt_one (by linarith)).mpr hsqrt
    exact div_pos (div_pos (by linarith) (by linarith)) hden
  have hb : 0 ≤ b := by
    have hθ : 0 ≤ θ := by dsimp [θ]; linarith
    have hθ' : θ ≤ 1 := by dsimp [θ]; linarith
    dsimp [b]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ') hB) (by positivity)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hn₀ : (4000000000000000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N : ℝ) := by linarith
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hx₀ : 0 < x₀ := by
    have hlog : 0 ≤ Real.log (2 * 4000000000000000000 : ℝ) :=
      Real.log_nonneg (by norm_num)
    exact add_pos_of_nonneg_of_pos hlog (by norm_num : (0 : ℝ) < 61 / 30)
  have hx : x₀ ≤ x := by
    dsimp [x₀, x, L]
    exact add_le_add (Real.log_le_log (by norm_num) (by linarith)) (le_refl (61 / 30 : ℝ))
  have hu : 0 < u := hx₀.trans_le (le_max_left _ _)
  have hV : 0 < V := by dsimp [V]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hlogprod := CriticalCertificateLogProduct.bound hL hb
  have hxmax := CriticalCertificateMaximum.maximum hγ hm hx₀ hx
  have hweight : (N : ℝ)^(-γ) * x^m ≤ V :=
    CriticalCertificateCombine.shifted_weight hn rfl hxmax
  have hfactor := CriticalCertificateCombine.combine (θ := θ) (κ := κ) hC₀ hA
    (le_trans hContract (min_le_left _ _))
  have hD : Real.exp 1 * (max 1 (A / C₀)) ^ κ * C₀ ^ (1 - θ) * A ^ θ =
      Real.exp 1 * (A ^ (θ + κ) * C₀ ^ ℓ) := by
    calc
      _ = Real.exp 1 * ((max 1 (A / C₀)) ^ κ * C₀ ^ (1 - θ) * A ^ θ) := by ring
      _ = _ := congrArg (fun t : ℝ => Real.exp 1 * t) hfactor
  rw [show s + 2 * η + τ - 1 = -γ by dsimp [γ]; ring, hD] at hbase
  let C : ℝ := (65 * Real.exp 22) / (η * ρ^2) * A ^ (θ + κ) * K * (16 / 25)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hconstant : T * Real.exp 1 = (65 * Real.exp 22) / (η * ρ^2) := by
    dsimp [T]
    rw [show (22 : ℝ) = 21 + 1 by norm_num, Real.exp_add]
    ring
  refine hbase.trans ?_
  calc
    _ = C * C₀ ^ ℓ * (N : ℝ)^(-γ) *
        ((1 + 100 * L)^b * ((1 + (30 * L + 60))^(5:ℕ) - 1)) := by
      dsimp [C]
      rw [← hconstant]
      ring
    _ ≤ C * C₀ ^ ℓ * (N : ℝ)^(-γ) * ((100 : ℝ)^b * (30:ℝ)^5 * x^m) :=
      mul_le_mul_of_nonneg_left hlogprod (by positivity)
    _ = (C * C₀ ^ ℓ * (100 : ℝ)^b * 30^5) * ((N : ℝ)^(-γ) * x^m) := by ring
    _ ≤ (C * C₀ ^ ℓ * (100 : ℝ)^b * 30^5) * V :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = J * C₀ ^ ℓ := by dsimp [J, C, V]; ring
    _ ≤ 3 / 32 := CriticalCertificateThreshold.threshold hC₀.le hJ hLoss hContract
