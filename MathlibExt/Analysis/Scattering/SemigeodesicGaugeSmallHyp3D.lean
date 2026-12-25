/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmall3D
public import MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg
public import MathlibExt.Analysis.Scattering.HyperbolicBackground3D

/-!
# Smallness of the semigeodesic gauge on a curved height background (BR1-Curved R4)

Background `g₀ = e^{2m(x₀)} δ` (cometric `G₀ = heightCometric m`, any smooth `m`), start plane
`x₀ = c`, Euclidean ball `B = ball 0 r` above the plane (`c ≤ -r`, `|c| + 3r ≤ R`). For every
`ε > 0` there is `δ > 0` such that every cometric `G = g⁻¹` with `‖D^k (G - G₀)‖ ≤ δ`
(`k ≤ 18`, all `x`) has, at every `x ∈ B`, with `ψ = gaugeMap hG hR m c` and
`f = gaugeTensor hG hR g m c`:

* (S1) `‖Dψ x - id‖ ≤ ε`, (S2) `‖D^16 f_ij x‖ ≤ ε`, (S3) `|f_ij x| ≤ ε`

(`exists_gaugeSmall_height`), and the hyperbolic instance `exists_gaugeSmall_hyp`
(`m = hypProfile`). This is the curved analogue of `SemigeodesicGaugeSmall3D.exists_gaugeSmall`
(flat `m = 0`, cube).

Route. On `B` the gauge is `ψ̂_G = π ∘ Φ_G ∘ ι` with `Φ_G` the time-1 flow of the time-lifted cut-off
field (`liftFlow`) and `ι x = ((c, x'; e^{m(c)} e₀), τ̃(x₀))`, `τ̃` the gauge time `∫_c^{x₀} e^m`
multiplied by a bump that is `1` on `[-r₁, r₁]` (so `ι` has globally bounded derivatives).
`MetricFieldDifferenceBg.exists_fieldDiffBg` + `flowDiffBound` + Faà di Bruno give
`‖D^j (ψ̂_G - ψ̂_{G₀})‖ ≤ C δ` everywhere, and `ψ̂_{G₀} = id` on `B` since the `x₀`-lines are
`g₀`-geodesics (`gaugeMap_eq_self_of_segment`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D

open Real Metric Set Filter Function
open scoped RealInnerProductSpace NNReal Nat
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.MetricFieldDifference
open MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg
open MathlibExt.Analysis.Scattering.SemigeodesicGaugeC1Small3D
open MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmall3D
open MathlibExt.Analysis.ODE.FlowDifference
open MathlibExt.Analysis.ODE.FlowTimeLift
open MathlibExt.Analysis.Calculus.CompDifference

open ContinuousLinearMap (compL compL_apply norm_compL_le)

noncomputable section

local notation "E3" => Ed 3
local notation "P3" => Phase 3

local instance instNACGEnd3 : NormedAddCommGroup (E3 →L[ℝ] E3) := inferInstance
local instance instNSEnd3 : NormedSpace ℝ (E3 →L[ℝ] E3) := inferInstance

/-! ## Bounds on compact sets -/

/-- Finitely many derivatives of a smooth map are bounded on a compact set. -/
theorem exists_bound_iteratedFDeriv_on {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {K : Set X} (hK : IsCompact K) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
  have hc : Continuous fun x => ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i f x‖ :=
    continuous_finsetSum _ fun i _ =>
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun i hi x hx => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ i f x‖ ≤ ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i f x‖ :=
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have h2 := hB x hx
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h2
  exact h1.trans (h2.trans (le_max_left _ _))

/-! ## The bumped gauge time and the input map `ι` -/

variable (m : ℝ → ℝ) (c : ℝ)

/-- `1` on `[-r₁, r₁]`, `0` off `(-(r₁ + 1), r₁ + 1)`. -/
def timeBump {r₁ : ℝ} (hr₁ : 0 < r₁) : ContDiffBump (0 : ℝ) := ⟨r₁, r₁ + 1, hr₁, by linarith⟩

/-- The bumped gauge time `τ̃ = β · τ`. -/
def tauHat {r₁ : ℝ} (hr₁ : 0 < r₁) (s : ℝ) : ℝ := timeBump hr₁ s * gaugeTime m c s

lemma tauHat_eq {r₁ : ℝ} (hr₁ : 0 < r₁) {s : ℝ} (hs : |s| ≤ r₁) :
    tauHat m c hr₁ s = gaugeTime m c s := by
  rw [tauHat, (timeBump hr₁).one_of_mem_closedBall (by
    simpa [timeBump, mem_closedBall, Real.dist_eq] using hs), one_mul]

variable {m}

lemma contDiff_tauHat (hm : ContDiff ℝ (⊤ : ℕ∞) m) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ContDiff ℝ (⊤ : ℕ∞) (tauHat m c hr₁) := by
  have : ContDiff ℝ (⊤ : ℕ∞) (gaugeTime m c) :=
    contDiff_infty.mpr fun n => contDiff_gaugeTime hm c n
  exact (timeBump hr₁).contDiff.mul this

lemma tauHat_eq_zero {r₁ : ℝ} (hr₁ : 0 < r₁) (s : ℝ) (hs : r₁ + 1 ≤ ‖s‖) :
    tauHat m c hr₁ s = 0 := by
  rw [tauHat, (timeBump hr₁).zero_of_le_dist (by simpa [timeBump, Real.dist_eq] using hs),
    zero_mul]

/-- The affine part of `ι`. -/
def inAff : E3 →L[ℝ] P3 × ℝ :=
  (((ContinuousLinearMap.id ℝ E3) - proj0.smulRight e0).prod 0).prod 0

/-- The time part of `ι`. -/
def inTime : ℝ →L[ℝ] P3 × ℝ := ContinuousLinearMap.inr ℝ P3 ℝ

variable (m)

/-- The input map `ι x = ((c, x'; e^{m(c)} e₀), τ̃(x₀))`. -/
def gaugeInHat {r₁ : ℝ} (hr₁ : 0 < r₁) (x : E3) : P3 × ℝ :=
  (gaugeDatum m c x, tauHat m c hr₁ (x 0))

variable {m}

lemma gaugeInHat_eq {r₁ : ℝ} (hr₁ : 0 < r₁) :
    gaugeInHat m c hr₁ = fun x => (inAff x + (((c • e0, gaugeCovector m c) : P3), (0 : ℝ))) +
      inTime (tauHat m c hr₁ (proj0 x)) := by
  funext x
  simp only [gaugeInHat, gaugeDatum, gaugeBase, inAff, inTime]
  ext <;> simp [ContinuousLinearMap.prod_apply, sub_smul]
  · abel

lemma contDiff_gaugeInHat (hm : ContDiff ℝ (⊤ : ℕ∞) m) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ContDiff ℝ (⊤ : ℕ∞) (gaugeInHat m c hr₁) := by
  rw [gaugeInHat_eq]
  exact (inAff.contDiff.add contDiff_const).add
    (inTime.contDiff.comp ((contDiff_tauHat c hm hr₁).comp proj0.contDiff))

/-- **`ι` has globally bounded derivatives of order `≥ 1`.** -/
theorem exists_bound_gaugeInHat (hm : ContDiff ℝ (⊤ : ℕ∞) m) {r₁ : ℝ} (hr₁ : 0 < r₁) (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i, 1 ≤ i → i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i (gaugeInHat m c hr₁) x‖ ≤ D
    := by
  have hτb : IsBoundedContDiff n (tauHat m c hr₁) :=
    isBoundedContDiff_of_compact_support (contDiff_tauHat c hm hr₁) (tauHat_eq_zero c hr₁) n
  obtain ⟨Bτ, hBτ0, hBτ⟩ := exists_uniform_bound hτb.2
  have hpos : 0 ≤ ‖inAff‖ + ‖inTime‖ * Bτ := by positivity
  refine ⟨‖inAff‖ + ‖inTime‖ * Bτ + 1, by linarith, fun i hi1 hi x => ?_⟩
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  have ha : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E3 => inAff x + (((c • e0, gaugeCovector m c) : P3), (0 : ℝ))) :=
    inAff.contDiff.add contDiff_const
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => inTime (tauHat m c hr₁ (proj0 x))) :=
    inTime.contDiff.comp ((contDiff_tauHat c hm hr₁).comp proj0.contDiff)
  rw [gaugeInHat_eq, show (fun x : E3 => (inAff x + (((c • e0, gaugeCovector m c) : P3),
      (0 : ℝ))) + inTime (tauHat m c hr₁ (proj0 x))) =
      (fun x : E3 => inAff x + (((c • e0, gaugeCovector m c) : P3), (0 : ℝ))) +
        fun x : E3 => inTime (tauHat m c hr₁ (proj0 x)) from rfl,
    iteratedFDeriv_add_apply (ha.of_le hi').contDiffAt (ht.of_le hi').contDiffAt]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖iteratedFDeriv ℝ i
      (fun x : E3 => inAff x + (((c • e0, gaugeCovector m c) : P3), (0 : ℝ))) x‖ ≤ ‖inAff‖ := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [iteratedFDeriv_succ_add_const]
    have := inAff.norm_iteratedFDeriv_comp_left (f := fun x : E3 => x)
      contDiff_id.contDiffAt (le_refl ((j + 1 : ℕ) : WithTop ℕ∞)) (x := x)
    refine this.trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_iteratedFDeriv_id_le hi1 x)
  have h2 : ‖iteratedFDeriv ℝ i (fun x : E3 => inTime (tauHat m c hr₁ (proj0 x))) x‖ ≤
      ‖inTime‖ * Bτ := by
    have hc : ContDiff ℝ i (fun x : E3 => tauHat m c hr₁ (proj0 x)) :=
      ((contDiff_tauHat c hm hr₁).comp proj0.contDiff).of_le hi'
    refine (inTime.norm_iteratedFDeriv_comp_left hc.contDiffAt le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hcomp : (fun x : E3 => tauHat m c hr₁ (proj0 x)) = tauHat m c hr₁ ∘ proj0 := rfl
    rw [hcomp, proj0.iteratedFDeriv_comp_right ((contDiff_tauHat c hm hr₁).of_le hi') x le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hp : ‖proj0‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [proj0_apply, one_mul]
      exact PiLp.norm_apply_le w 0
    calc ‖iteratedFDeriv ℝ i (tauHat m c hr₁) (proj0 x)‖ * ∏ _ : Fin i, ‖proj0‖
        ≤ Bτ * 1 := by
          refine mul_le_mul (hBτ i hi _) ?_ (by positivity) hBτ0
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_one₀ (norm_nonneg _) hp
      _ = Bτ := mul_one _
  linarith


/-! ## The global gauge map `ψ̂` -/

section Hat

variable {T : ℝ} (hT : 0 ≤ T) {R : ℝ} (hR : 0 < R)

variable (m) in
/-- The global gauge map `ψ̂ = π ∘ Φ ∘ ι`. -/
def gaugeHatB {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {r₁ : ℝ} (hr₁ : 0 < r₁) (x : E3) : E3 :=
  (liftFlow hT hR hG (gaugeInHat m c hr₁ x)).1.1

lemma contDiff_gaugeHatB (hm : ContDiff ℝ (⊤ : ℕ∞) m) {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (n : ℕ) : ContDiff ℝ n (gaugeHatB m c hT hR hG hr₁) :=
  contDiff_fst.comp (contDiff_fst.comp ((contDiff_liftFlow hT hR hG n).comp
    ((contDiff_gaugeInHat c hm hr₁).of_le (by exact_mod_cast le_top))))

/-- **`ψ̂ = ψ` where `|x₀| ≤ r₁` and the gauge time is at most `T + 1`.** -/
theorem gaugeHatB_eq_gaugeMap {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {r₁ : ℝ}
    (hr₁ : 0 < r₁) {x : E3} (hx : |x 0| ≤ r₁) (hτ : |gaugeTime m c (x 0)| ≤ T + 1) :
    gaugeHatB m c hT hR hG hr₁ x = gaugeMap hG hR m c x := by
  have e : gaugeInHat m c hr₁ x = (gaugeDatum m c x, gaugeTime m c (x 0)) := by
    simp only [gaugeInHat, tauHat_eq m c hr₁ hx]
  have hb := hamCutoffField_bounds (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R)
  have h := odeGlobalFlow_timeLift_one hb.choose_spec.choose_spec.1 hb.choose_spec.choose_spec.2
    (liftBounds hT hR hG).choose_spec.choose_spec.1 (liftBounds hT hR hG).choose_spec.choose_spec.2
    (gaugeDatum m c x) (gaugeTime m c (x 0)) 1
  rw [one_mul, timeWeight_eq hT hτ] at h
  simp only [gaugeHatB, liftFlow, e, h, gaugeMap]
  rfl

/-- **The background gauge is the identity on the ball.** -/
theorem gaugeHatB_bg_eventuallyEq (hm : ContDiff ℝ (⊤ : ℕ∞) m) {r r₁ : ℝ} (hr₁ : 0 < r₁)
    (hrr : r ≤ r₁) (hcr : c ≤ -r) (hRr : 2 * |c| + 3 * r ≤ R)
    (hTt : ∀ y ∈ ball (0 : E3) r, |gaugeTime m c (y 0)| ≤ T + 1) {x : E3}
    (hx : x ∈ ball (0 : E3) r) :
    gaugeHatB m c hT hR (isCometric_height hm) hr₁ =ᶠ[nhds x] fun y => y := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  have hyn : ‖y‖ < r := mem_ball_zero_iff.mp hy
  have hy0 : |y 0| ≤ ‖y‖ := by
    have := PiLp.norm_apply_le y 0
    rwa [Real.norm_eq_abs] at this
  have hcy : c ≤ y 0 := by linarith [neg_abs_le (y 0)]
  rw [gaugeHatB_eq_gaugeMap c hT hR _ hr₁ (by linarith) (hTt y hy)]
  refine (gaugeMap_eq_self_of_segment (isCometric_height hm) hR hm hcy
    (fun _ _ => EventuallyEq.rfl) fun s hs => ?_).2
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hc : |c| = -c := abs_of_nonpos (by linarith [hcr, (show (0 : ℝ) ≤ r by
    linarith [norm_nonneg y])])
  simp only [linePoint, gaugeBase]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le y ((y 0 - c) • e0)) ‖(s - c) • e0‖).trans ?_
  rw [norm_smul, norm_smul, he0, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ y 0 - c), abs_of_nonneg (by linarith [hs.1] : 0 ≤ s - c)]
  linarith [hs.2, le_abs_self (y 0)]

end Hat

/-- **Order-`k` closeness of `ψ̂_G` to `ψ̂_{G₀}`, everywhere.** -/
theorem exists_gaugeHatB_diff (hm : ContDiff ℝ (⊤ : ℕ∞) m) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C δ₁ : ℝ, 0 ≤ C ∧ 0 < δ₁ ∧ ∀ G : E3 → E3 →L[ℝ] E3, ∀ hG : IsCometric G, ∀ δ : ℝ,
      δ ≤ δ₁ →
      (∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j (fun y => G y - heightCometric m y) x‖ ≤ δ) →
      ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fun y => gaugeHatB m c hT hR hG hr₁ y -
        gaugeHatB m c hT hR (isCometric_height hm) hr₁ y) x‖ ≤ C * δ := by
  have hG₀ := isCometric_height hm
  obtain ⟨CF, BF, δ₀, hCF, hBF, hδ₀, hfield⟩ := exists_fieldDiffBg hG₀ hR k
  obtain ⟨B0, hB00, hB0⟩ := exists_uniform_bound (isBoundedContDiff_cutField hG₀ hR (k + 1)).2
  obtain ⟨Kh, hKh0, hKh⟩ := exists_bound_timeWeight hT (k + 1)
  obtain ⟨D, hD1, hD⟩ := exists_bound_gaugeInHat c hm hr₁ k
  set B : ℝ := 2 ^ (k + 1) * Kh * max BF B0
  obtain ⟨Cφ, hCφ, hflow⟩ := flowDiffBound k hk (P3 × ℝ) 1 B
  refine ⟨k ! * (Cφ * (2 ^ k * Kh * CF)) * D ^ k, δ₀, by positivity, hδ₀,
    fun G hG δ hδ hGb j hj x => ?_⟩
  obtain ⟨hdiff, hVGb⟩ := hfield G hG δ hδ hGb
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hGb 0 (Nat.zero_le _) 0)
  set η := 2 ^ k * Kh * (CF * δ)
  have hw : ∀ n : ℕ, ContDiff ℝ n (timeWeight T hT) := fun n =>
    (contDiff_timeWeight hT).of_le (by exact_mod_cast le_top)
  have hcG : ∀ n : ℕ, ContDiff ℝ n (cutField G hR) := fun n =>
    (contDiff_cutField hG hR).of_le (by exact_mod_cast le_top)
  have hc0 : ∀ n : ℕ, ContDiff ℝ n (cutField (heightCometric m) hR) := fun n =>
    (contDiff_cutField hG₀ hR).of_le (by exact_mod_cast le_top)
  have hpow : ∀ i ≤ k + 1, (2 : ℝ) ^ i ≤ 2 ^ (k + 1) := fun i hi =>
    pow_le_pow_right₀ (by norm_num) hi
  have hVb : ∀ i, 1 ≤ i → i ≤ k → ∀ p,
      ‖iteratedFDeriv ℝ i (liftField hT hR G) p‖ ≤ B := fun i _ hi p => by
    refine (norm_iteratedFDeriv_timeLift_le (n := k) (hw k) (hcG k) hBF
      (fun i hi a => hKh i (by omega) a) hVGb i hi p).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hpow i (by omega)) hKh0) (le_max_left _ _)
      hBF (by positivity)
  have hWb : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ p,
      ‖iteratedFDeriv ℝ i (liftField hT hR (heightCometric m)) p‖ ≤ B := fun i _ hi p => by
    refine (norm_iteratedFDeriv_timeLift_le (n := k + 1) (hw (k + 1)) (hc0 (k + 1)) hB00 hKh hB0
      i hi p).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hpow i hi) hKh0) (le_max_right _ _)
      hB00 (by positivity)
  have hη : ∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i
      (fun y => liftField hT hR G y - liftField hT hR (heightCometric m) y) p‖ ≤ η := by
    intro i hi p
    have heq : (fun y => liftField hT hR G y - liftField hT hR (heightCometric m) y) =
        timeLift (timeWeight T hT)
          (fun y => cutField G hR y - cutField (heightCometric m) hR y) :=
      funext (timeLift_sub _ _ _)
    rw [heq]
    refine (norm_iteratedFDeriv_timeLift_le (n := k) (hw k) ((hcG k).sub (hc0 k))
      (by positivity) (fun i hi a => hKh i (by omega) a) hdiff i hi p).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) hKh0) (by positivity)
  have hfl := hflow (liftField hT hR G) (liftField hT hR (heightCometric m)) _ _ _ _
    (liftBounds hT hR hG).choose_spec.choose_spec.1 (liftBounds hT hR hG).choose_spec.choose_spec.2
    (liftBounds hT hR hG₀).choose_spec.choose_spec.1
    (liftBounds hT hR hG₀).choose_spec.choose_spec.2 η
    (contDiff_timeLift (hw k) (hcG k)) (contDiff_timeLift (hw (k + 1)) (hc0 (k + 1)))
    hVb hWb hη 1 ⟨zero_le_one, le_rfl⟩
  set Pr : P3 × ℝ →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ E3 E3).comp
    (ContinuousLinearMap.fst ℝ P3 ℝ)
  have hPr : ‖Pr‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ E3 E3)
      (ContinuousLinearMap.norm_fst_le ℝ P3 ℝ) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  set H : P3 × ℝ → E3 := fun p => Pr (liftFlow hT hR hG p - liftFlow hT hR hG₀ p)
  have hHc : ContDiff ℝ j H := Pr.contDiff.comp
    ((contDiff_liftFlow hT hR hG j).sub (contDiff_liftFlow hT hR hG₀ j))
  have heq : (fun y => gaugeHatB m c hT hR hG hr₁ y - gaugeHatB m c hT hR hG₀ hr₁ y) =
      H ∘ gaugeInHat m c hr₁ := by
    funext y; simp [H, Pr, gaugeHatB]
  rw [heq]
  have hH1 : ∀ i ≤ j, ∀ p, ‖iteratedFDeriv ℝ i H p‖ ≤ Cφ * η := by
    intro i hi p
    have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ i := le_rfl
    refine (Pr.norm_iteratedFDeriv_comp_left ((contDiff_liftFlow hT hR hG i).sub
      (contDiff_liftFlow hT hR hG₀ i)).contDiffAt hi').trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hPr).trans ?_
    rw [show (fun y => liftFlow hT hR hG y - liftFlow hT hR hG₀ y) =
        liftFlow hT hR hG - liftFlow hT hR hG₀ from rfl,
      iteratedFDeriv_sub_apply (contDiff_liftFlow hT hR hG i).contDiffAt
        (contDiff_liftFlow hT hR hG₀ i).contDiffAt]
    exact hfl i (by omega) p
  have hcomp := norm_iteratedFDeriv_comp_le hHc
    ((contDiff_gaugeInHat c hm hr₁).of_le (by exact_mod_cast le_top)) le_rfl x
    (C := Cφ * η) (D := D) (fun i hi => hH1 i hi _)
    (fun i hi1 hi => (hD i hi1 (by omega) x).trans (le_self_pow₀ hD1 (by omega)))
  refine hcomp.trans ?_
  have hf : (j ! : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_le hj
  have hp : D ^ j ≤ D ^ k := pow_le_pow_right₀ hD1 hj
  calc (j ! : ℝ) * (Cφ * η) * D ^ j ≤ k ! * (Cφ * η) * D ^ k :=
        mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity)) hp (by positivity)
          (by positivity)
    _ = k ! * (Cφ * (2 ^ k * Kh * CF)) * D ^ k * δ := by simp only [η]; ring


/-! ## The background metric and a local inverse layer -/

variable (m) in
/-- The background metric `g₀ = e^{2m(x₀)} I`. -/
def metric0 (y : E3) : E3 →L[ℝ] E3 := Real.exp (2 * m (y 0)) • ContinuousLinearMap.id ℝ E3

lemma contDiff_expHeight (hm : ContDiff ℝ (⊤ : ℕ∞) m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : E3 => Real.exp (2 * m (y 0))) :=
  (contDiff_const.mul (hm.comp proj0.contDiff)).exp

lemma contDiff_metric0 (hm : ContDiff ℝ (⊤ : ℕ∞) m) : ContDiff ℝ (⊤ : ℕ∞) (metric0 m) :=
  (contDiff_expHeight hm).smul contDiff_const

lemma heightCometric_apply (y : E3) :
    heightCometric m y = Real.exp (-2 * m (y 0)) • ContinuousLinearMap.id ℝ E3 := rfl

/-- **Local inverse layer.** If `g ∘ G = id` and `‖D^j (G - G₀)‖ ≤ δ` (`j ≤ n`) then on
`closedBall 0 (ρ + 1)` the metric `g` agrees with a smooth `g_l` with `‖D^j (g_l - g₀)‖ ≤ C δ`.
Proof by conformal rescaling: `G̃ = id + χ e^{2μ} (G - G₀)` is globally close to `id`, so
`MetricFieldDifference.exists_inverseDiff` applies, and `g = e^{2μ} G̃⁻¹` where `χ = 1`. -/
theorem exists_localInverse (hm : ContDiff ℝ (⊤ : ℕ∞) m) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ∃ C δ₂ : ℝ, 0 ≤ C ∧ 0 < δ₂ ∧ ∀ (G g : E3 → E3 →L[ℝ] E3) (δ : ℝ), δ ≤ δ₂ →
      ContDiff ℝ (⊤ : ℕ∞) G → (∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j (fun y => G y - heightCometric m y) x‖ ≤ δ) →
      ∃ gl : E3 → E3 →L[ℝ] E3, ContDiff ℝ (⊤ : ℕ∞) gl ∧ (∀ y : E3, ‖y‖ ≤ ρ + 1 → g y = gl y) ∧
        ∀ j ≤ n, ∀ x : E3, ‖x‖ ≤ ρ + 1 →
          ‖iteratedFDeriv ℝ j (fun y => gl y - metric0 m y) x‖ ≤ C * δ := by
  set bw : E3 → ℝ := fun y => locBump hρ y * Real.exp (2 * m (y 0))
  have hφs : ContDiff ℝ (⊤ : ℕ∞) bw := (contDiff_locBump hρ).mul (contDiff_expHeight hm)
  have hφb : IsBoundedContDiff n bw :=
    isBoundedContDiff_of_compact_support hφs (R := ρ + 2)
      (fun y hy => by simp [bw, locBump_eq_zero hρ y hy]) n
  obtain ⟨Bφ, hBφ0, hBφ⟩ := exists_uniform_bound hφb.2
  obtain ⟨Be, hBe0, hBe⟩ := exists_bound_iteratedFDeriv_on (contDiff_expHeight hm)
    (isCompact_closedBall (0 : E3) (ρ + 1)) n
  obtain ⟨Cinv, hCinv0, hinv⟩ := exists_inverseDiff (d := 3) n
  refine ⟨2 ^ n * (Be * (Cinv * (2 ^ n * Bφ))), 1 / (4 * (2 ^ n * (Bφ + 1))), by positivity,
    by positivity, fun G g δ hδ hGs hgG hGb => ?_⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hGb 0 (Nat.zero_le _) 0)
  have hG₀s : ContDiff ℝ (⊤ : ℕ∞) (heightCometric m) := (isCometric_height hm).smooth
  set Gt : E3 → E3 →L[ℝ] E3 := fun y =>
    ContinuousLinearMap.id ℝ E3 + bw y • (G y - heightCometric m y)
  have hGts : ContDiff ℝ (⊤ : ℕ∞) Gt := contDiff_const.add (hφs.smul (hGs.sub hG₀s))
  set δ' : ℝ := 2 ^ n * (Bφ * δ)
  have hδ'4 : δ' ≤ 1 / 4 := by
    have h1 : δ * (4 * (2 ^ n * (Bφ + 1))) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]; exact hδ
    have : δ' ≤ δ * (2 ^ n * (Bφ + 1)) := by
      simp only [δ']; nlinarith [pow_pos (two_pos (α := ℝ)) n]
    nlinarith
  have hGtb : ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j
      (fun y => Gt y - ContinuousLinearMap.id ℝ E3) x‖ ≤ δ' := by
    intro j hj x
    have heq : (fun y => Gt y - ContinuousLinearMap.id ℝ E3) =
        fun y => bw y • (G y - heightCometric m y) := by
      funext y; simp [Gt]
    rw [heq]
    have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
    refine (norm_iteratedFDeriv_smul_le' (hφs.of_le hj') ((hGs.sub hG₀s).of_le hj') x
      (fun i hi => hBφ i (by omega) x) (fun i hi => hGb i (by omega) x)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
  have hu : ∀ y, IsUnit (Gt y) := fun y => by
    have := hGtb 0 (Nat.zero_le _) y
    rw [norm_iteratedFDeriv_zero] at this
    exact isUnit_of_norm_sub_id_lt (this.trans_lt (by linarith))
  set gt : E3 → E3 →L[ℝ] E3 := fun y => Ring.inverse (Gt y)
  have hgt : ∀ y, (gt y).comp (Gt y) = ContinuousLinearMap.id ℝ E3 := fun y => by
    have := Ring.inverse_mul_cancel _ (hu y)
    rwa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] at this
  obtain ⟨hgts, hgtb⟩ := hinv Gt gt δ' hδ'4 hGts hgt hGtb
  refine ⟨fun y => Real.exp (2 * m (y 0)) • gt y, (contDiff_expHeight hm).smul hgts,
    fun y hy => ?_, fun j hj x hx => ?_⟩
  · have hχ : locBump hρ y = 1 := (locBump hρ).one_of_mem_closedBall (by
      simpa [locBump, mem_closedBall, dist_zero_right] using hy)
    set a := Real.exp (2 * m (y 0))
    have ha : Real.exp (-2 * m (y 0)) = a⁻¹ := by
      rw [show -2 * m (y 0) = -(2 * m (y 0)) by ring, Real.exp_neg]
    have hapos : a ≠ 0 := (Real.exp_pos _).ne'
    have hbw : bw y = a := by simp only [bw, hχ, one_mul, a]
    have hGty : Gt y = a • G y := by
      show ContinuousLinearMap.id ℝ E3 + bw y • (G y - heightCometric m y) = a • G y
      rw [hbw, heightCometric_apply, ha, smul_sub, smul_smul, mul_inv_cancel₀ hapos, one_smul]
      abel
    have h1 : gt y * Gt y = (a⁻¹ • g y) * Gt y := by
      rw [show gt y * Gt y = (gt y).comp (Gt y) from rfl, hgt y, hGty]
      show ContinuousLinearMap.id ℝ E3 = (a⁻¹ • g y).comp (a • G y)
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        inv_mul_cancel₀ hapos, one_smul, hgG y]
    have h2 : gt y = a⁻¹ • g y := (hu y).mul_left_inj.mp h1
    show g y = a • gt y
    rw [h2, smul_smul, mul_inv_cancel₀ hapos, one_smul]
  · have heq : (fun y => Real.exp (2 * m (y 0)) • gt y - metric0 m y) =
        fun y => Real.exp (2 * m (y 0)) • (gt y - ContinuousLinearMap.id ℝ E3) := by
      funext y; simp [metric0, smul_sub]
    rw [heq]
    have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
    have hxK : x ∈ closedBall (0 : E3) (ρ + 1) := by
      simpa [mem_closedBall, dist_zero_right] using hx
    refine (norm_iteratedFDeriv_smul_le' ((contDiff_expHeight hm).of_le hj')
      ((hgts.sub contDiff_const).of_le hj') x (fun i hi => hBe i (by omega) x hxK)
      (fun i hi => hgtb i (by omega) x)).trans ?_
    calc 2 ^ j * (Be * (Cinv * δ')) ≤ 2 ^ n * (Be * (Cinv * δ')) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
      _ = 2 ^ n * (Be * (Cinv * (2 ^ n * Bφ))) * δ := by simp only [δ']; ring


/-! ## The gauged tensor as three bilinear terms -/

/-- `ψ^*g - g₀` near a ball point, with `Ab = g ∘ ψ - g₀`, `P = Dψ`, `Pb = P - id`. -/
def threeTerm (i j : Fin 3) (P Pb Ab g0f : E3 → E3 →L[ℝ] E3) (y : E3) : ℝ :=
  pairForm i j (compL ℝ E3 E3 E3 (Ab y) (P y)) (P y) +
    (pairForm i j (compL ℝ E3 E3 E3 (g0f y) (Pb y)) (P y) + pairForm i j (g0f y) (Pb y))

theorem inner_pullback_sub_eq_bg (g₀ A P : E3 →L[ℝ] E3) (a b : E3) :
    ⟪(g₀ + A) (P a), P b⟫ - ⟪g₀ a, b⟫ =
      ⟪A (P a), P b⟫ + (⟪g₀ ((P - ContinuousLinearMap.id ℝ E3) a), P b⟫ +
        ⟪g₀ a, (P - ContinuousLinearMap.id ℝ E3) b⟫) := by
  simp only [add_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_sub, inner_add_left, inner_sub_left, inner_sub_right]
  ring

/-- **Leibniz on the three terms**, at every order `n ≤ 16`. -/
theorem norm_iteratedFDeriv_threeTerm_le (i j : Fin 3) {P Pb Ab g0f : E3 → E3 →L[ℝ] E3}
    {n : ℕ} (hn : n ≤ 16) (hPc : ContDiff ℝ 16 P) (hPbc : ContDiff ℝ 16 Pb)
    (hAbc : ContDiff ℝ 16 Ab) (hg0c : ContDiff ℝ 16 g0f) (x : E3) {a b e : ℝ}
    (hAbb : ∀ k ≤ n, ‖iteratedFDeriv ℝ k Ab x‖ ≤ a)
    (hP2 : ∀ k ≤ n, ‖iteratedFDeriv ℝ k P x‖ ≤ 2)
    (hPbb : ∀ k ≤ n, ‖iteratedFDeriv ℝ k Pb x‖ ≤ b)
    (hg0b : ∀ k ≤ n, ‖iteratedFDeriv ℝ k g0f x‖ ≤ e) :
    ‖iteratedFDeriv ℝ n (threeTerm i j P Pb Ab g0f) x‖ ≤
      2 ^ 16 * (2 ^ 16 * (a * 2) * 2) + (2 ^ 16 * (2 ^ 16 * (e * b) * 2) + 2 ^ 16 * (e * b)) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (hAbb 0 (Nat.zero_le _))
  have hb : 0 ≤ b := (norm_nonneg _).trans (hPbb 0 (Nat.zero_le _))
  have he : 0 ≤ e := (norm_nonneg _).trans (hg0b 0 (Nat.zero_le _))
  have hle : ∀ k ≤ n, ((k : ℕ) : WithTop ℕ∞) ≤ 16 := fun k hk => by exact_mod_cast hk.trans hn
  have hp : ∀ k ≤ n, (2 : ℝ) ^ k ≤ 2 ^ 16 := fun k hk =>
    pow_le_pow_right₀ (by norm_num) (hk.trans hn)
  have hAP : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun y => compL ℝ E3 E3 E3 (Ab y) (P y)) x‖ ≤
      2 ^ 16 * (a * 2) := by
    intro k hk
    refine (norm_iteratedFDeriv_bilinear_le (compL ℝ E3 E3 E3) (hAbc.of_le (hle k hk))
      (hPc.of_le (hle k hk)) x (fun i hi => hAbb i (by omega)) (fun i hi => hP2 i (by omega))).trans
      ?_
    refine (mul_le_of_le_one_left (by positivity) (norm_compL_le ℝ E3 E3 E3)).trans ?_
    exact mul_le_mul_of_nonneg_right (hp k hk) (by positivity)
  have hGP : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun y => compL ℝ E3 E3 E3 (g0f y) (Pb y)) x‖ ≤
      2 ^ 16 * (e * b) := by
    intro k hk
    refine (norm_iteratedFDeriv_bilinear_le (compL ℝ E3 E3 E3) (hg0c.of_le (hle k hk))
      (hPbc.of_le (hle k hk)) x (fun i hi => hg0b i (by omega)) (fun i hi => hPbb i (by omega))).trans
      ?_
    refine (mul_le_of_le_one_left (by positivity) (norm_compL_le ℝ E3 E3 E3)).trans ?_
    exact mul_le_mul_of_nonneg_right (hp k hk) (by positivity)
  have hn' := hle n le_rfl
  have c1 : ContDiff ℝ n (fun y => compL ℝ E3 E3 E3 (Ab y) (P y)) :=
    (hAbc.of_le hn').clm_comp (hPc.of_le hn')
  have c2 : ContDiff ℝ n (fun y => compL ℝ E3 E3 E3 (g0f y) (Pb y)) :=
    (hg0c.of_le hn').clm_comp (hPbc.of_le hn')
  have t1 := norm_iteratedFDeriv_bilinear_le (pairForm i j) c1 (hPc.of_le hn') x hAP hP2
  have t2 := norm_iteratedFDeriv_bilinear_le (pairForm i j) c2 (hPc.of_le hn') x hGP hP2
  have t3 := norm_iteratedFDeriv_bilinear_le (pairForm i j) (hg0c.of_le hn') (hPbc.of_le hn') x
    hg0b hPbb
  have hB := norm_pairForm_le i j
  have g1 : ContDiff ℝ n (fun y => pairForm i j (compL ℝ E3 E3 E3 (Ab y) (P y)) (P y)) :=
    ((pairForm i j).contDiff.comp c1).clm_apply (hPc.of_le hn')
  have g2 : ContDiff ℝ n (fun y => pairForm i j (compL ℝ E3 E3 E3 (g0f y) (Pb y)) (P y)) :=
    ((pairForm i j).contDiff.comp c2).clm_apply (hPc.of_le hn')
  have g3 : ContDiff ℝ n (fun y => pairForm i j (g0f y) (Pb y)) :=
    ((pairForm i j).contDiff.comp (hg0c.of_le hn')).clm_apply (hPbc.of_le hn')
  have hF : threeTerm i j P Pb Ab g0f =
      (fun y => pairForm i j (compL ℝ E3 E3 E3 (Ab y) (P y)) (P y)) +
      ((fun y => pairForm i j (compL ℝ E3 E3 E3 (g0f y) (Pb y)) (P y)) +
        (fun y => pairForm i j (g0f y) (Pb y))) := rfl
  have g23 : ContDiff ℝ n ((fun y => pairForm i j (compL ℝ E3 E3 E3 (g0f y) (Pb y)) (P y)) +
      (fun y => pairForm i j (g0f y) (Pb y))) := g2.add g3
  rw [hF, iteratedFDeriv_add_apply g1.contDiffAt g23.contDiffAt,
    iteratedFDeriv_add_apply g2.contDiffAt g3.contDiffAt]
  have s1 : ‖pairForm i j‖ * (2 ^ n * (2 ^ 16 * (a * 2) * 2)) ≤
      2 ^ 16 * (2 ^ 16 * (a * 2) * 2) :=
    (mul_le_of_le_one_left (by positivity) hB).trans
      (mul_le_mul_of_nonneg_right (hp n le_rfl) (by positivity))
  have s2 : ‖pairForm i j‖ * (2 ^ n * (2 ^ 16 * (e * b) * 2)) ≤
      2 ^ 16 * (2 ^ 16 * (e * b) * 2) :=
    (mul_le_of_le_one_left (by positivity) hB).trans
      (mul_le_mul_of_nonneg_right (hp n le_rfl) (by positivity))
  have s3 : ‖pairForm i j‖ * (2 ^ n * (e * b)) ≤ 2 ^ 16 * (e * b) :=
    (mul_le_of_le_one_left (by positivity) hB).trans
      (mul_le_mul_of_nonneg_right (hp n le_rfl) (by positivity))
  exact (norm_add_le _ _).trans (add_le_add (t1.trans s1)
    ((norm_add_le _ _).trans (add_le_add (t2.trans s2) (t3.trans s3))))


/-! ## The assembled statement -/

/-- **Smallness of the semigeodesic gauge on a height background** (BR1-Curved R4). Background
`g₀ = e^{2m(x₀)} δ` (`m` smooth), plane `x₀ = c`, ball `B = ball 0 r` with `c ≤ -r` and
`2|c| + 3r ≤ R`. For every `ε > 0` there is `δ > 0` such that every cometric `G` with
`g ∘ G = id` and `‖D^k (G - G₀)‖ ≤ δ` for `k ≤ 18` has, at every `x ∈ B`, with
`ψ = gaugeMap hG hR m c` and `f = gaugeTensor hG hR g m c`:
(S1) `‖Dψ x - id‖ ≤ ε`, (S2) `‖D^16 f_ij x‖ ≤ ε`, (S3) `|f_ij x| ≤ ε`. -/
theorem exists_gaugeSmall_height (hm : ContDiff ℝ (⊤ : ℕ∞) m) {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) (hcr : c ≤ -r) (hRr : 2 * |c| + 3 * r ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : E3 → E3 →L[ℝ] E3, ∀ hG : IsCometric G, ∀ g : E3 → E3 →L[ℝ] E3,
      (∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ k ≤ 18, ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric m y) x‖ ≤ δ) →
      ∀ x ∈ ball (0 : E3) r,
        ‖fderiv ℝ (gaugeMap hG hR m c) x - ContinuousLinearMap.id ℝ E3‖ ≤ ε ∧
        (∀ i j : Fin 3, ‖iteratedFDeriv ℝ 16 (gaugeTensor hG hR g m c i j) x‖ ≤ ε) ∧
        (∀ i j : Fin 3, |gaugeTensor hG hR g m c i j x| ≤ ε) := by
  have hG₀ := isCometric_height hm
  have htop : ∀ n : ℕ, ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n => by
    exact_mod_cast le_top
  -- the time window
  obtain ⟨Tb, hTb⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (contDiff_gaugeTime hm c 1).continuous.continuousOn
  set T : ℝ := max Tb 0
  have hT : 0 ≤ T := le_max_right _ _
  have habs : ∀ y : E3, |y 0| ≤ ‖y‖ := fun y => by
    have := PiLp.norm_apply_le y 0
    rwa [Real.norm_eq_abs] at this
  have hTt : ∀ y ∈ ball (0 : E3) r, |gaugeTime m c (y 0)| ≤ T + 1 := fun y hy => by
    have hy := mem_ball_zero_iff.mp hy
    have h := hTb (y 0) ⟨by linarith [neg_abs_le (y 0), habs y], by
      linarith [le_abs_self (y 0), habs y]⟩
    rw [Real.norm_eq_abs] at h
    linarith [le_max_left Tb 0]
  -- the layers
  obtain ⟨Cψ, δ₁, hCψ, hδ₁, hhat⟩ := exists_gaugeHatB_diff c hm hT hR hr 17 (by norm_num)
  obtain ⟨Cg, δ₂, hCg, hδ₂, hinvl⟩ := exists_localInverse hm hr 16
  set wF : E3 → ℝ := fun y => locBump hr y * Real.exp (2 * m (y 0))
  set F : E3 → E3 →L[ℝ] E3 := fun y => wF y • ContinuousLinearMap.id ℝ E3
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F :=
    ((contDiff_locBump hr).mul (contDiff_expHeight hm)).smul contDiff_const
  have hFb : IsBoundedContDiff 17 F := isBoundedContDiff_of_compact_support hFs (R := r + 2)
    (fun y hy => by simp [F, wF, locBump_eq_zero hr y hy]) 17
  obtain ⟨BF, hBF0, hBF⟩ := exists_uniform_bound hFb.2
  have hFeq : ∀ y : E3, ‖y‖ ≤ r + 1 → F y = metric0 m y := fun y hy => by
    have hχ : locBump hr y = 1 := (locBump hr).one_of_mem_closedBall (by
      simpa [locBump, mem_closedBall, dist_zero_right] using hy)
    simp [F, wF, hχ, metric0]
  obtain ⟨Ccd, hCcd0, hcd⟩ := compDiffBound 16 E3 E3 (E3 →L[ℝ] E3) (max BF 2)
  obtain ⟨Be, hBe0, hBe⟩ := exists_bound_iteratedFDeriv_on (contDiff_metric0 hm)
    (isCompact_closedBall (0 : E3) r) 16
  -- constants
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = (16 ! : ℝ) * Cg * 2 ^ 16 + Ccd * Cψ := ⟨_, rfl⟩
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ 16 * (2 ^ 16 * (A0 * 2) * 2) +
      (2 ^ 16 * (2 ^ 16 * (Be * Cψ) * 2) + 2 ^ 16 * (Be * Cψ)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (min δ₁ δ₂) (min (1 / (2 * (Cψ + 1))) (ε / (K + Cψ + 1))) :=
    ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]; exact lt_min (lt_min hδ₁ hδ₂) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ0, fun G hG g hgG hGb x hx => ?_⟩
  have hδ1 : δ ≤ δ₁ := by rw [hδ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := by rw [hδ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδh : δ ≤ 1 / (2 * (Cψ + 1)) := by
    rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / (K + Cψ + 1) := by rw [hδ]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hKε : (K + Cψ + 1) * δ ≤ ε := by
    rw [le_div_iff₀ (by positivity)] at hδε; linarith
  set η : ℝ := Cψ * δ
  have hη0 : 0 ≤ η := by positivity
  have hη2 : η ≤ 1 / 2 := by
    have : 2 * (Cψ + 1) * δ ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hδh; linarith
    simp only [η]; nlinarith
  have hηε : η ≤ ε := by simp only [η]; nlinarith
  have hd := hhat G hG δ hδ1 fun j hj y => hGb j (by omega) y
  obtain ⟨gl, hgls, hggl, hglb⟩ := hinvl G g δ hδ2 hG.smooth hgG fun j hj y => hGb j (by omega) y
  set ψ := gaugeHatB m c hT hR hG hr
  set ψ0 := gaugeHatB m c hT hR hG₀ hr
  have hψc := contDiff_gaugeHatB c hT hR hm hG hr
  have hψ0c := contDiff_gaugeHatB c hT hR hm hG₀ hr
  have hψ0 := gaugeHatB_bg_eventuallyEq c hT hR hm hr le_rfl hcr hRr hTt hx
  obtain ⟨hPbb, hP2, hψd⟩ := gauge_jet_bounds hψc hψ0c hψ0 (hη2.trans (by norm_num))
    (fun n hn => hd n hn x)
  have hxn : ‖x‖ < r := mem_ball_zero_iff.mp hx
  have hψx : ‖ψ x - x‖ ≤ η := by
    have := hd 0 (Nat.zero_le _) x
    have h0x : ψ0 x = x := hψ0.eq_of_nhds
    rwa [norm_iteratedFDeriv_zero, h0x] at this
  have hψxn : ‖ψ x‖ < r + 1 := by
    have := norm_le_norm_add_norm_sub' (ψ x) x
    linarith
  -- the composition-difference term
  set u' : E3 → E3 := fun y => y + (ψ y - ψ0 y)
  have hu'c : ContDiff ℝ 16 u' := contDiff_id.add ((hψc 16).sub (hψ0c 16))
  have hdu : (fun y => u' y - y) = fun y => ψ y - ψ0 y := by funext y; simp [u']
  have hcdb := hcd F u' (fun y => y) η (hFs.of_le (htop _)) hu'c contDiff_id
    (fun j hj1 hj y => (hBF j hj y).trans (le_max_left _ _))
    (fun i hi1 hi y => by
      have hsum : u' = (fun y => y) + fun y => ψ y - ψ0 y := rfl
      have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 16 := by exact_mod_cast hi
      rw [hsum, iteratedFDeriv_add_apply (f := fun y : E3 => y) (g := fun y => ψ y - ψ0 y)
        (contDiff_id.of_le (htop _)).contDiffAt
        (((hψc 16).sub (hψ0c 16)).of_le hi').contDiffAt]
      refine (norm_add_le _ _).trans ?_
      have e1 := norm_iteratedFDeriv_id_le (E := E3) hi1 y
      have e2 := hd i (by omega) y
      exact (show _ ≤ (2 : ℝ) by linarith).trans (le_max_right _ _))
    (fun i hi1 hi y => (norm_iteratedFDeriv_id_le (E := E3) hi1 y).trans
      ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)))
    (fun i hi y => by rw [hdu]; exact hd i (by omega) y)
  -- `Ab = g ∘ ψ - g₀` near `x`
  set Ab : E3 → E3 →L[ℝ] E3 := fun y => (gl (ψ y) - metric0 m (ψ y)) + (F (u' y) - F y)
  have hAbc : ContDiff ℝ 16 Ab :=
    (((hgls.sub (contDiff_metric0 hm)).of_le (htop _)).comp (hψc 16)).add
      (((hFs.of_le (htop _)).comp hu'c).sub
        (hFs.of_le (htop _)))
  have hAbb : ∀ k ≤ 16, ‖iteratedFDeriv ℝ k Ab x‖ ≤ A0 * δ := by
    intro k hk
    have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 16 := by exact_mod_cast hk
    have c1 : ContDiff ℝ k (fun y => gl (ψ y) - metric0 m (ψ y)) :=
      (((hgls.sub (contDiff_metric0 hm)).of_le (htop _)).comp (hψc 16)).of_le hk'
    have c2 : ContDiff ℝ k (fun y => F (u' y) - F y) :=
      ((((hFs.of_le (htop _)).comp hu'c).sub
        (hFs.of_le (htop _)))).of_le hk'
    rw [show Ab = (fun y => gl (ψ y) - metric0 m (ψ y)) + fun y => F (u' y) - F y from rfl,
      iteratedFDeriv_add_apply c1.contDiffAt c2.contDiffAt]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖iteratedFDeriv ℝ k (fun y => gl (ψ y) - metric0 m (ψ y)) x‖ ≤
        (16 ! : ℝ) * (Cg * δ) * 2 ^ 16 := by
      have hcomp : (fun y => gl (ψ y) - metric0 m (ψ y)) = (fun z => gl z - metric0 m z) ∘ ψ :=
        rfl
      rw [hcomp]
      refine (norm_iteratedFDeriv_comp_le ((hgls.sub (contDiff_metric0 hm)).of_le
        (htop _) : ContDiff ℝ k (fun z => gl z - metric0 m z)) (hψc k) le_rfl x
        (C := Cg * δ) (D := 2) (fun i hi => hglb i (by omega) (ψ x) hψxn.le)
        (fun i hi1 hi => hψd i hi1 (by omega))).trans ?_
      have hf : (k ! : ℝ) ≤ 16 ! := by exact_mod_cast Nat.factorial_le hk
      exact mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity))
        (pow_le_pow_right₀ (by norm_num) hk) (by positivity) (by positivity)
    have h2 := hcdb k hk x
    have : (16 ! : ℝ) * (Cg * δ) * 2 ^ 16 + Ccd * η = A0 * δ := by
      rw [hA0]; simp only [η]; ring
    linarith
  have hg0b : ∀ k ≤ 16, ‖iteratedFDeriv ℝ k (metric0 m) x‖ ≤ Be := fun k hk =>
    hBe k hk x (by simpa [mem_closedBall, dist_zero_right] using hxn.le)
  -- the local identities
  have hψU : ψ =ᶠ[nhds x] gaugeMap hG hR m c := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact gaugeHatB_eq_gaugeMap c hT hR hG hr
      ((habs y).trans (mem_ball_zero_iff.mp hy).le) (hTt y hy)
  have hgψ : ∀ᶠ y in nhds x, g (ψ y) = metric0 m y + Ab y := by
    have hopen : IsOpen (ψ ⁻¹' ball (0 : E3) (r + 1)) :=
      isOpen_ball.preimage ((hψc 0).continuous)
    filter_upwards [hopen.mem_nhds (mem_ball_zero_iff.mpr hψxn), hψ0,
      isOpen_ball.mem_nhds hx] with y hy hy0 hyb
    have hyn : ‖ψ y‖ ≤ r + 1 := (mem_ball_zero_iff.mp hy).le
    have hu : u' y = ψ y := by
      have h0' : ψ0 y = y := hy0
      show y + (ψ y - ψ0 y) = ψ y
      rw [h0']; abel
    simp only [Ab, hu, hFeq (ψ y) hyn, hFeq y (by linarith [(mem_ball_zero_iff.mp hyb)]),
      ← hggl (ψ y) hyn]
    abel
  have hT3eq : ∀ i j : Fin 3, gaugeTensor hG hR g m c i j =ᶠ[nhds x]
      threeTerm i j (fun y => fderiv ℝ ψ y) (fun y => fderiv ℝ ψ y - ContinuousLinearMap.id ℝ E3)
        Ab (metric0 m) := by
    intro i j
    filter_upwards [hψU, hψU.fderiv (𝕜 := ℝ), hgψ] with y hy hdy hgy
    have hij : (if i = j then Real.exp (2 * m (y 0)) else 0) = ⟪metric0 m y (ev i), ev j⟫ := by
      rw [metric0, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left, inner_ev]
      split_ifs <;> simp
    simp only [gaugeTensor, gaugePullback]
    rw [hij, ← hy, ← hdy, hgy, inner_pullback_sub_eq_bg]
    simp only [threeTerm, pairForm_apply, compL_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply]
  -- the bound at every order `n ≤ 16`
  have hPc : ContDiff ℝ 16 (fun y => fderiv ℝ ψ y) := (hψc 17).fderiv_right (by norm_num)
  have hbound : ∀ n ≤ 16, ∀ i j : Fin 3,
      ‖iteratedFDeriv ℝ n (gaugeTensor hG hR g m c i j) x‖ ≤ ε := by
    intro n hn i j
    rw [((hT3eq i j).iteratedFDeriv ℝ n).eq_of_nhds]
    refine (norm_iteratedFDeriv_threeTerm_le i j hn hPc (hPc.sub contDiff_const) hAbc
      ((contDiff_metric0 hm).of_le (htop _)) x
      (fun k hk => hAbb k (by omega)) (fun k hk => hP2 k (by omega))
      (fun k hk => hPbb k (by omega)) (fun k hk => hg0b k (by omega))).trans ?_
    have : 2 ^ 16 * (2 ^ 16 * (A0 * δ * 2) * 2) + (2 ^ 16 * (2 ^ 16 * (Be * η) * 2) +
        2 ^ 16 * (Be * η)) = K * δ := by rw [hK]; simp only [η]; ring
    rw [this]; nlinarith
  refine ⟨?_, fun i j => hbound 16 le_rfl i j, fun i j => ?_⟩
  · rw [← hψU.fderiv_eq]
    have := hPbb 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans hηε
  · have := hbound 0 (Nat.zero_le _) i j
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this

/-- **Gauge smallness on the hyperbolic ball** (`m = hypProfile`, `g₀ = e^{2 m(x₀)} δ`, which is
the hyperbolic metric `(1 + x₀)^{-2} δ` on `x₀ ≥ -1/2`). -/
theorem exists_gaugeSmall_hyp {c r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hcr : c ≤ -r)
    (hRr : 2 * |c| + 3 * r ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : E3 → E3 →L[ℝ] E3, ∀ hG : IsCometric G, ∀ g : E3 → E3 →L[ℝ] E3,
      (∀ x, (g x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ k ≤ 18, ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric HyperbolicBackground3D.hypProfile y) x‖ ≤ δ) →
      ∀ x ∈ ball (0 : E3) r,
        ‖fderiv ℝ (gaugeMap hG hR HyperbolicBackground3D.hypProfile c) x - ContinuousLinearMap.id ℝ E3‖ ≤ ε ∧
        (∀ i j : Fin 3, ‖iteratedFDeriv ℝ 16 (gaugeTensor hG hR g HyperbolicBackground3D.hypProfile c i j) x‖ ≤ ε) ∧
        (∀ i j : Fin 3, |gaugeTensor hG hR g HyperbolicBackground3D.hypProfile c i j x| ≤ ε) :=
  exists_gaugeSmall_height c HyperbolicBackground3D.contDiff_hypProfile hr hR hcr hRr hε

end

end MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D
