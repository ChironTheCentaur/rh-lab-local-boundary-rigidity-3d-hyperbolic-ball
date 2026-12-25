/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D
public import MathlibExt.Analysis.Scattering.VerticalLensBall3D
public import MathlibExt.Analysis.Scattering.HyperbolicRayUpper3D
public import MathlibExt.Analysis.Scattering.NearHypSimple3D
public import MathlibExt.Analysis.Scattering.SemigeodesicGaugeSmallHyp3D

/-!
# Local boundary rigidity of a small hyperbolic ball: assembly (BR1-Curved, rung R7)

Background `g₀ = e^{2μ} δ`, `μ(x) = m(x₀)` with `m = hypProfile` (`g₀` is the upper half-space
model of `H³` shifted by `e₀` near the domain, curvature `-1` on the slab `x₀ > -1/2`).
Domain `Ω = ball 0 ρ`, `0 < r < ρ ≤ 1/4`; the perturbation lives in `K₀ = closedBall 0 r`.

STATUS: CONDITIONAL. The general theorem takes two named inputs; R4 is discharged here
(`gaugeSmallnessHypBall`), so `local_boundary_rigidity_hyperbolic_ball_of_noConj` takes only R6b:

* `GaugeSmallnessHypBall` (R4, "Bound the gauge on the hyperbolic ball"): `C^18`-closeness of the
  cometric `G` to `G₀ = heightCometric m` makes the semigeodesic gauge `ψ` from the plane
  `x₀ = c` `C¹`-close to the identity and the gauge tensor small in `C⁰` and in its sixteenth
  derivatives, on `ball 0 ρ'`.
* `NoConjugateNearHyp` (R6b, "Prove near-hyperbolic metrics are simple"): `C²`-closeness of `G`
  to `G₀` rules out conjugate points on `ball 0 ρ'`.

Everything else is proved: Pestov stability and quadratic ray rigidity for the hyperbolic
background (R1), the ray lower bound (R2) and upper bound (R3) from boundary distances on `∂Ω`,
the identity `ψ = id` off `K₀` from boundary distances (R5), and the simplicity bundle of `g`
from no conjugate points (R6a).

## The construction
`ρ' = 3/8`, `c = -ρ'`. `ψ = gaugeMap hG hR m c`, cut off to the identity outside `U = ball 0 ρ'`
(`cutGauge`): since `ψ = id` on `U \ K₀` (R5), the cut-off map `Φ` is smooth, and a
diffeomorphism once `‖Dψ - id‖ < 1` on `U`. The tensor `f = Φ^* g - g₀` is supported in `K₀`,
satisfies `f(e₀, ·) = 0` (the gauge geodesics stay in `closedBall 0 R`, `gauge_confined_hyp`),
and has the boundary distances of `g`, hence those of `g₀`; quadratic ray rigidity gives `f = 0`.

## Main results
* `local_boundary_rigidity_hyperbolic_ball`: the theorem from both named inputs.
* `gaugeSmallnessHypBall`: R4 discharged from `SemigeodesicGaugeSmallHyp3D.exists_gaugeSmall_hyp`.
* `local_boundary_rigidity_hyperbolic_ball_of_noConj`: the theorem from R6b alone.

Wording: first Lean formalization of local boundary rigidity for a small hyperbolic ball (on
paper: Stefanov-Uhlmann 2005, Burago-Ivanov 2013).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D

open Real Metric Set Filter Function
open scoped _root_.Topology NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.HyperbolicSimple3D
open MathlibExt.Analysis.Scattering.HyperbolicRayUpper3D
open MathlibExt.Analysis.Scattering.NearHypSimple3D
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityFlat3D (cutGauge cutGauge_of_mem
  cutGauge_eventuallyEq_of_mem cutGauge_eventuallyEq_id cutGauge_eq_self contDiff_cutGauge
  norm_fderiv_cutGauge_sub_id_le mem_iff_of_injective_of_eq_self gaugeBase_linePoint
  matrix_eq_one_of_mulVec clmToMat_id pullbackMetric_apply_eq_inner)
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (rayTensor)
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D (perturbedMetric)

local notation "E3" => Ed 3

/-- The background cometric `G₀ = e^{-2μ} id` of the hyperbolic metric. -/
local notation "G₀" => heightCometric hypProfile

lemma heightCometric_hyp_apply (x : E3) :
    G₀ x = Real.exp (-2 * hypMu x) • ContinuousLinearMap.id ℝ E3 := rfl

lemma heightCometric_hyp_eq : G₀ = conformalCometric hypMu := rfl

/-! ## The gauged tensor `Φ^* g - g₀` -/

section Tensor

/-- The gauged perturbation `f = Φ^* g - e^{2μ} δ`, entrywise. -/
def gaugedTensorH (Φ : E3 → E3) (g : AnisoMatR 3) (i j : Fin 3) (x : E3) : ℝ :=
  pullbackMetric Φ g x i j - if i = j then Real.exp (2 * hypMu x) else 0

lemma perturbedMetric_gaugedTensorH (Φ : E3 → E3) (g : AnisoMatR 3) :
    perturbedMetric hypMu (gaugedTensorH Φ g) = pullbackMetric Φ g := by
  funext x; ext i j
  simp only [perturbedMetric, gaugedTensorH, Matrix.of_apply]
  ring

lemma gaugedTensorH_symm (Φ : E3 → E3) {g : AnisoMatR 3} (hg : ∀ x, (g x).IsSymm) (i j : Fin 3)
    (x : E3) : gaugedTensorH Φ g i j x = gaugedTensorH Φ g j i x := by
  have h := pullbackMetric_isSymm Φ hg x
  simp only [gaugedTensorH]
  rw [← Matrix.IsSymm.apply h i j]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]

/-- Off `K₀`, where `G = G₀`, the matrix `g = G⁻¹` is `e^{2μ}·1`. -/
lemma matrix_eq_exp_of_mulVec {G : E3 → E3 →L[ℝ] E3} {g : AnisoMatR 3}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {x : E3} (hx : G x = G₀ x) :
    g x = Real.exp (2 * hypMu x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h1 : Real.exp (-2 * hypMu x) • g x = 1 := matrix_eq_one_of_mulVec fun v => by
    have := hg x v
    rw [hx, heightCometric_hyp_apply, smul_apply,
      ContinuousLinearMap.id_apply, WithLp.ofLp_smul, Matrix.mulVec_smul] at this
    rw [Matrix.smul_mulVec]; exact this
  have h2 : g x = Real.exp (2 * hypMu x) • (Real.exp (-2 * hypMu x) • g x) := by
    rw [smul_smul, ← Real.exp_add, show 2 * hypMu x + -2 * hypMu x = 0 by ring, Real.exp_zero,
      one_smul]
  rw [h2, h1]

/-- **The gauged tensor vanishes off `K₀`**: there `Φ` is the identity near `x` and
`g = e^{2μ} δ`. -/
lemma gaugedTensorH_eq_zero {Φ : E3 → E3} {g : AnisoMatR 3} {x : E3}
    (hgx : g x = Real.exp (2 * hypMu x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (hΦ : Φ =ᶠ[𝓝 x] id)
    (i j : Fin 3) : gaugedTensorH Φ g i j x = 0 := by
  have hΦx : Φ x = x := hΦ.eq_of_nhds
  simp only [gaugedTensorH, pullbackMetric, hΦ.fderiv_eq, fderiv_id, clmToMat_id, hΦx, hgx,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp

lemma contDiff_gaugedTensorH {Φ : E3 → E3} {g : AnisoMatR 3} {n : ℕ}
    (hΦ : ContDiff ℝ (n + 1 : ℕ) Φ) (hg : ∀ k l, ContDiff ℝ n (fun x => g x k l)) (i j : Fin 3) :
    ContDiff ℝ n (gaugedTensorH Φ g i j) := by
  have h1 : ContDiff ℝ n (fderiv ℝ Φ) := hΦ.fderiv_right (by push_cast; exact le_rfl)
  have hJ : ∀ a b : Fin 3, ContDiff ℝ n (fun x => clmToMat (fderiv ℝ Φ x) a b) := fun a b =>
    (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.comp (h1.clm_apply contDiff_const)
  have hgΦ : ∀ k l, ContDiff ℝ n (fun x => g (Φ x) k l) := fun k l =>
    (hg k l).comp (hΦ.of_le (by exact_mod_cast Nat.le_succ n))
  have hexp : ContDiff ℝ n fun x : E3 => if i = j then Real.exp (2 * hypMu x) else 0 := by
    split_ifs
    · exact (contDiff_const.mul (contDiff_hypMu.of_le (by exact_mod_cast le_top))).exp
    · exact contDiff_const
  unfold gaugedTensorH pullbackMetric
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine ContDiff.sub ?_ hexp
  exact ContDiff.sum fun l _ =>
    (ContDiff.sum fun k _ => (hJ k i).mul (hgΦ k l)).mul (hJ l j)

end Tensor

/-! ## The named inputs -/

section Inputs

/-- **Named input R4, gauge smallness on the hyperbolic ball** (thread "Bound the gauge on the
hyperbolic ball"; form agreed 12-25): `C^18`-closeness of `G` to `G₀`, with `G = G₀` off `K₀`,
makes the gauge from the plane `x₀ = c` `C¹`-close to the identity and the gauge tensor small in
`C⁰` and in its sixteenth derivatives, on `ball 0 ρ'`. -/
def GaugeSmallnessHypBall (ρ' c : ℝ) {R : ℝ} (hR : 0 < R) (K₀ : Set E3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G)
    (gL : E3 → E3 →L[ℝ] E3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
    (∀ z ∉ K₀, G z = G₀ z) →
    (∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ) →
    (∀ x ∈ ball (0 : E3) ρ',
      ‖fderiv ℝ (gaugeMap hG hR hypProfile c) x - ContinuousLinearMap.id ℝ E3‖ ≤ ε) ∧
    (∀ i j, ∀ x ∈ ball (0 : E3) ρ',
      ‖iteratedFDeriv ℝ 16 (gaugeTensor hG hR gL hypProfile c i j) x‖ ≤ ε) ∧
    (∀ i j, ∀ x ∈ ball (0 : E3) ρ', |gaugeTensor hG hR gL hypProfile c i j x| ≤ ε)

/-- **Named input R6b, no conjugate points near `g₀`** (thread "Prove near-hyperbolic metrics
are simple"; form agreed 12-25): `C²`-closeness of `G` to `G₀`, with `G = G₀` off
`closedBall 0 r`, rules out conjugate points on `ball 0 ρ'`. -/
def NoConjugateNearHyp (r ρ' : ℝ) {R : ℝ} (hR : 0 < R) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G),
    (∀ z ∉ closedBall (0 : E3) r, G z = conformalCometric hypMu z) →
    (∀ k : ℕ, k ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => G y - conformalCometric hypMu y) x‖ ≤ δ) →
    MetricNoConjugatePointsOn hG hR (ball (0 : E3) ρ')

end Inputs

/-! ## The ball gauge -/

section Gauge

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The gauge geodesic through `x`, at gauge time `τ(s)`, is `ψ` of the point of the vertical
line at height `s`. -/
lemma flow_eq_gaugeMap_linePoint_gen (m : ℝ → ℝ) (c : ℝ) (x : E3) (s : ℝ) :
    (metricFlow hG hR (gaugeTime m c s) (gaugeDatum m c x)).1 =
      gaugeMap hG hR m c (linePoint c x s) := by
  simp only [gaugeMap, linePoint_zero, gaugeDatum, gaugeBase_linePoint]

lemma norm_linePoint_le_one {c : ℝ} {x : E3} (hx : ‖x‖ ^ 2 - x 0 ^ 2 ≤ 1 / 4) {s : ℝ}
    (hs : s ^ 2 ≤ 1 / 4) : ‖linePoint c x s‖ ≤ 1 := by
  have h := norm_linePoint_sq c x s
  nlinarith [norm_nonneg (linePoint c x s)]

lemma sq_le_of_mem_Icc {a b s : ℝ} (hs : s ∈ Icc a b) : s ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  rcases le_total 0 s with h | h
  · exact (pow_le_pow_left₀ h hs.2 2).trans (le_max_right _ _)
  · have : (-s) ^ 2 ≤ (-a) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [hs.1]) 2
    rw [neg_sq, neg_sq] at this
    exact this.trans (le_max_left _ _)

/-- **`ψ = id` off `K₀`** on the slab `c ≤ y₀ ≤ ρ'` near the axis, from equal boundary distances
on `∂Ω` (rung R5b, `gaugeMap_eq_self_hyp_ball`). -/
theorem hypGauge_eq_self {r ρ ρ' : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρρ' : ρ < ρ')
    (hρ'2 : ρ' < 1 / 2) (hR1 : 1 ≤ R) {g : AnisoMatR 3}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hU : IsMetricSimpleOn hG hR (ball (0 : E3) ρ'))
    (hGK : ∀ z ∉ closedBall (0 : E3) r, G z = G₀ z)
    (hdist : ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      riemDist (closure (ball (0 : E3) ρ)) g p p' =
        riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p')
    {y : E3} (hyK : y ∉ closedBall (0 : E3) r) (hcy : -ρ' ≤ y 0) (hyb : y 0 ≤ ρ')
    (hy : ‖y‖ ^ 2 - y 0 ^ 2 ≤ 1 / 4) :
    gaugeMap hG hR hypProfile (-ρ') y = y := by
  refine gaugeMap_eq_self_hyp_ball hG hR hr.le hrρ hρρ' hρ'2 (by linarith) (by linarith)
    hρρ'.le hg hU hGK hdist hyK hcy hyb fun s hs => ?_
  refine (norm_linePoint_le_one hy ?_).trans hR1
  refine (sq_le_of_mem_Icc hs).trans (max_le ?_ ?_) <;> nlinarith

/-- **The gauge geodesics from the plane `x₀ = -ρ'` stay in `closedBall 0 R`** up to the gauge
time of any point `x ∈ K₀ = closedBall 0 r`, once `ψ = id` off `K₀` (on the slab near the axis),
`‖Dψ - id‖ ≤ 1` on `ball 0 ρ'` and `ψ` fixes one point `y₀` of `ball 0 ρ'`. -/
theorem gauge_confined_hyp {r ρ' : ℝ} (hrρ' : r < ρ') (hρ'2 : ρ' < 1 / 2) (hR2 : 2 ≤ R)
    (hψ : ∀ y : E3, y ∉ closedBall (0 : E3) r → -ρ' ≤ y 0 → y 0 ≤ ρ' →
      ‖y‖ ^ 2 - y 0 ^ 2 ≤ 1 / 4 → gaugeMap hG hR hypProfile (-ρ') y = y)
    (hD : ∀ x ∈ ball (0 : E3) ρ',
      ‖fderiv ℝ (gaugeMap hG hR hypProfile (-ρ')) x - ContinuousLinearMap.id ℝ E3‖ ≤ 1)
    {y₀ : E3} (hy₀ : y₀ ∈ ball (0 : E3) ρ') (hψy₀ : gaugeMap hG hR hypProfile (-ρ') y₀ = y₀)
    {x : E3} (hx : x ∈ closedBall (0 : E3) r) :
    ∀ t ∈ Icc 0 (gaugeTime hypProfile (-ρ') (x 0)),
      ‖(metricFlow hG hR t (gaugeDatum hypProfile (-ρ') x)).1‖ ≤ R := by
  intro t ht
  have hxn : ‖x‖ ≤ r := by rwa [mem_closedBall_zero_iff] at hx
  have hx0 : x 0 ^ 2 ≤ ‖x‖ ^ 2 := sq_apply_le_norm_sq x
  have hr0 : 0 ≤ r := (norm_nonneg x).trans hxn
  have hxr2 : ‖x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hxn 2
  have hx0r : |x 0| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr0]; exact Real.sqrt_le_sqrt (by linarith)
  have hcx : -ρ' ≤ x 0 := by linarith [neg_abs_le (x 0)]
  have hm := contDiff_hypProfile.continuous
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc (-ρ') (x 0), gaugeTime hypProfile (-ρ') s = t := by
    have h := intermediate_value_Icc hcx (continuous_gaugeTime hm (-ρ')).continuousOn
    rw [gaugeTime_self] at h
    exact h ht
  rw [← hst, flow_eq_gaugeMap_linePoint_gen]
  set z := linePoint (-ρ') x s with hz
  have hs2 : s ^ 2 ≤ ρ' ^ 2 := (sq_le_of_mem_Icc hs).trans (max_le (by rw [neg_sq])
    (by nlinarith [abs_nonneg (x 0), sq_abs (x 0)]))
  have hzn : ‖z‖ ^ 2 = (‖x‖ ^ 2 - x 0 ^ 2) + s ^ 2 := norm_linePoint_sq _ _ _
  have hρ'0 : 0 < ρ' := lt_of_le_of_lt hr0 hrρ'
  by_cases hzK : z ∈ closedBall (0 : E3) r
  · -- inside `K₀ ⊆ ball 0 ρ'`: mean value from `y₀`
    have hzU : z ∈ ball (0 : E3) ρ' := closedBall_subset_ball hrρ' hzK
    have hdiff : ∀ w ∈ ball (0 : E3) ρ',
        DifferentiableAt ℝ (gaugeMap hG hR hypProfile (-ρ') - id) w :=
      fun w _ => ((contDiff_gaugeMap hG hR contDiff_hypProfile _ 1).differentiable one_ne_zero
        w).sub differentiableAt_id
    have hbound : ∀ w ∈ ball (0 : E3) ρ',
        ‖fderiv ℝ (gaugeMap hG hR hypProfile (-ρ') - id) w‖ ≤ 1 := fun w hw => by
      rw [fderiv_sub ((contDiff_gaugeMap hG hR contDiff_hypProfile _ 1).differentiable
        one_ne_zero w) differentiableAt_id, fderiv_id]
      exact hD w hw
    have hmv := (convex_ball (0 : E3) ρ').norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy₀ hzU
    simp only [Pi.sub_apply, id] at hmv
    rw [hψy₀, sub_self, sub_zero, one_mul] at hmv
    have h1 : ‖z‖ < ρ' := by rwa [mem_ball_zero_iff] at hzU
    have h2 : ‖y₀‖ < ρ' := by rwa [mem_ball_zero_iff] at hy₀
    have hzy : ‖z - y₀‖ ≤ ‖z‖ + ‖y₀‖ := norm_sub_le _ _
    calc ‖gaugeMap hG hR hypProfile (-ρ') z‖
        = ‖(gaugeMap hG hR hypProfile (-ρ') z - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖gaugeMap hG hR hypProfile (-ρ') z - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R := by linarith
  · -- outside `K₀`: `ψ z = z`
    have hz0 : z 0 = s := linePoint_zero _ _ _
    have hzr : ‖z‖ ^ 2 - z 0 ^ 2 ≤ 1 / 4 := by rw [hzn, hz0]; nlinarith
    rw [hψ z hzK (by rw [hz0]; exact hs.1) (by rw [hz0]; linarith [hs.2, le_abs_self (x 0)]) hzr]
    have : ‖z‖ ≤ 1 := by
      have : ‖z‖ ^ 2 ≤ 1 := by rw [hzn]; nlinarith
      nlinarith [norm_nonneg z]
    linarith

end Gauge

/-! ## The assembly -/

section Assembly

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- On `ball 0 ρ'`, the gauged tensor of the cut-off gauge is the gauge tensor of rung 2d-4
(indices swapped). -/
lemma gaugedTensorH_cutGauge_eq {ρ' c : ℝ} {g : AnisoMatR 3} {gL : E3 → E3 →L[ℝ] E3}
    (hlink : ∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) {y : E3} (hy : y ∈ ball (0 : E3) ρ')
    (i j : Fin 3) :
    gaugedTensorH (cutGauge (ball (0 : E3) ρ') (gaugeMap hG hR hypProfile c)) g i j y =
      gaugeTensor hG hR gL hypProfile c j i y := by
  have hev := cutGauge_eventuallyEq_of_mem (ψ := gaugeMap hG hR hypProfile c) isOpen_ball hy
  simp only [gaugedTensorH, gaugeTensor, gaugePullback, pullbackMetric_apply_eq_inner hlink,
    hev.fderiv_eq, cutGauge_of_mem hy]
  rw [show (if j = i then Real.exp (2 * hypProfile (y 0)) else 0) =
    if i = j then Real.exp (2 * hypMu y) else 0 by simp [eq_comm, hypMu]]
  rfl

/-- **Local boundary rigidity of a small hyperbolic ball** (BR1-Curved R7, CONDITIONAL on the
named inputs R4 `GaugeSmallnessHypBall` and R6b `NoConjugateNearHyp`).

`g₀ = e^{2μ} δ` hyperbolic (`μ(x) = m(x₀)`, `m = hypProfile`), `Ω = ball 0 ρ`, `0 < r < ρ ≤ 1/4`,
flow cut-off `R ≥ 2`. There is `δ > 0` such that every smooth metric `g = G⁻¹` with `G = G₀` off
`closedBall 0 r`, `G` `δ`-close to `G₀` with its derivatives of order `≤ 18`, and the same
boundary distances as `g₀` on `∂Ω × ∂Ω` (curves in `closure Ω`), satisfies `Φ^* g = g₀` for a
diffeomorphism `Φ` of `ℝ³` that is the identity off `closedBall 0 r`. -/
theorem local_boundary_rigidity_hyperbolic_ball {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hρ4 : ρ ≤ 1 / 4) (hR2 : 2 ≤ R)
    (hsmall : GaugeSmallnessHypBall (3 / 8) (-(3 / 8)) hR (closedBall 0 r))
    (hnoconj : NoConjugateNearHyp r (3 / 8) hR) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : E3) r, G z = G₀ z) →
      (∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ) →
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        riemDist (closure (ball (0 : E3) ρ)) g p p' =
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p') →
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ closedBall (0 : E3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x, pullbackMetric Φ g x = expConformalMetric hypMu x := by
  have hρ : 0 < ρ := hr.trans hrρ
  set ρ' : ℝ := 3 / 8 with hρ'def
  have hρρ' : ρ < ρ' := by rw [hρ'def]; linarith
  have hrρ' : r < ρ' := hrρ.trans hρρ'
  have hρ'2 : ρ' < 1 / 2 := by rw [hρ'def]; norm_num
  have hρ'R : ρ' < R := by rw [hρ'def]; linarith
  have hR1 : 1 ≤ R := by linarith
  set K₀ := closedBall (0 : E3) r with hK₀def
  have hK₀c : IsClosed K₀ := isClosed_closedBall
  have hK₀U : K₀ ⊆ ball (0 : E3) ρ' := closedBall_subset_ball hrρ'
  have hK₀Ω : K₀ ⊆ ball (0 : E3) ρ := closedBall_subset_ball hrρ
  -- R3: the ray upper bound; R1: quadratic ray rigidity
  obtain ⟨C₀, hC₀, hupper⟩ := rayTensor_le_hyp hR hρ hρρ' hρ'2 hρ'R.le
  obtain ⟨ε, hε, hrig⟩ := exists_gauge_rigidity_of_ray_le_hyp hR hρ (by linarith) (by linarith)
    (isCompact_closedBall 0 r) hK₀Ω hC₀
  -- R4 and R6b
  set ε₁ := min ε (1 / 8) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  have hε₁8 : ε₁ ≤ 1 / 8 := min_le_right _ _
  obtain ⟨δ₀, hδ₀, hsm⟩ := hsmall ε₁ hε₁0
  obtain ⟨δ₁, hδ₁, hnc⟩ := hnoconj
  refine ⟨min δ₀ (min δ₁ (1 / 16)), lt_min hδ₀ (lt_min hδ₁ (by norm_num)),
    fun G hG gL g hgG hlink hgs hgsm hGK hGδ hdist => ?_⟩
  have hGδ₀ : ∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ₀ :=
    fun k hk x => (hGδ k hk x).trans (min_le_left _ _)
  have hGδ₁ : ∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ₁ :=
    fun k hk x => (hGδ k hk x).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hGδ₂ : ∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ 1 / 16 :=
    fun k hk x => (hGδ k hk x).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hS1, hS2, hS3⟩ := hsm G hG gL hgG hGK hGδ₀
  -- the matrix `g`
  have hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp := fun x v => by
    rw [← hlink]
    have := congrArg (fun T : E3 →L[ℝ] E3 => T v) (hgG x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [this]
  have hgK : ∀ x ∉ K₀, g x = Real.exp (2 * hypMu x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    fun x hx => matrix_eq_exp_of_mulVec hg (hGK x hx)
  -- R6a + R6b: simplicity of `g` on `ball 0 ρ'`
  have hconj := hnc G hG hGK fun k hk x => hGδ₁ k (by omega) x
  have hsimple := simpleBallHyps_of_noConjugatePoints_iter hR hG hr hrρ' hρ'2 hρ'R
    (δ := 1 / 16) le_rfl hGK (fun k hk x => hGδ₂ k (by omega) x) hconj
  -- R5: `ψ = id` off `K₀`
  have hψ' : ∀ y : E3, y ∉ K₀ → -ρ' ≤ y 0 → y 0 ≤ ρ' → ‖y‖ ^ 2 - y 0 ^ 2 ≤ 1 / 4 →
      gaugeMap hG hR hypProfile (-ρ') y = y := fun y hyK hcy hyb hy =>
    hypGauge_eq_self hG hR hr hrρ hρρ' hρ'2 hR1 hg hsimple.simple hGK hdist hyK hcy hyb hy
  have hψ : ∀ y ∈ ball (0 : E3) ρ', y ∉ K₀ → gaugeMap hG hR hypProfile (-ρ') y = y := by
    intro y hy hyK
    have hyn : ‖y‖ < ρ' := by rwa [mem_ball_zero_iff] at hy
    have h0 : |y 0| ≤ ‖y‖ := by
      have := PiLp.norm_apply_le y 0; rwa [Real.norm_eq_abs] at this
    refine hψ' y hyK (by linarith [neg_abs_le (y 0)]) (by linarith [le_abs_self (y 0)]) ?_
    have : ‖y‖ ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hyn.le 2
    have h38 : ρ' ^ 2 ≤ 1 / 4 := by rw [hρ'def]; norm_num
    have h00 : 0 ≤ y 0 ^ 2 := sq_nonneg _
    have h14 : ‖y‖ ^ 2 ≤ 1 / 4 := this.trans h38
    exact (sub_le_self _ h00).trans h14
  -- the diffeomorphism
  set ψ := gaugeMap hG hR hypProfile (-ρ') with hψdef
  have hψc : ∀ n : ℕ, ContDiff ℝ n (cutGauge (ball (0 : E3) ρ') ψ) := fun n =>
    contDiff_cutGauge (contDiff_gaugeMap hG hR contDiff_hypProfile _ n) isOpen_ball hK₀c hK₀U hψ
  have hDΦ := norm_fderiv_cutGauge_sub_id_le isOpen_ball hK₀c hK₀U hψ hε₁0.le hS1
  obtain ⟨Φ, hΦ, -⟩ := exists_homeomorph_of_norm_fderiv_sub_id_le (hψc 1) le_rfl hε₁0.le
    (by linarith) hDΦ
  have hΦs : ∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3) := fun n => by
    obtain ⟨Ψ, hΨ, hsymm⟩ := exists_homeomorph_of_norm_fderiv_sub_id_le (hψc (n + 1))
      (by exact_mod_cast Nat.le_add_left 1 n) hε₁0.le (by linarith) hDΦ
    have : Ψ = Φ := Homeomorph.ext fun x => by rw [hΨ, hΦ]
    rw [this] at hsymm
    exact hsymm.of_le (by exact_mod_cast Nat.le_succ n)
  have hΦid : ∀ x ∉ K₀, (Φ : E3 → E3) =ᶠ[𝓝 x] id := fun x hx => by
    rw [hΦ]; exact cutGauge_eventuallyEq_id hK₀c hψ hx
  -- the gauged tensor
  set f := gaugedTensorH Φ g with hfdef
  have hfK : ∀ i j x, f i j x ≠ 0 → x ∈ K₀ := fun i j x h => by
    by_contra hx; exact h (gaugedTensorH_eq_zero (hgK x hx) (hΦid x hx) i j)
  have hf0near : ∀ i j x, x ∉ K₀ → f i j =ᶠ[𝓝 x] fun _ => 0 := fun i j x hx =>
    Filter.mem_of_superset (hK₀c.isOpen_compl.mem_nhds hx) fun y hy =>
      gaugedTensorH_eq_zero (hgK y hy) (hΦid y hy) i j
  have hfs : ∀ i j x, f i j x = f j i x := gaugedTensorH_symm Φ hgs
  have hfc : ∀ i j, ContDiff ℝ 16 (f i j) := fun i j => by
    have hc := contDiff_gaugedTensorH (n := 16) (g := g) (Φ := (Φ : E3 → E3))
      (by rw [hΦ]; exact hψc 17) (fun k l => hgsm k l 16) i j
    exact_mod_cast hc
  have hfU : ∀ {y : E3}, y ∈ ball (0 : E3) ρ' → ∀ i j, f i j =ᶠ[𝓝 y]
      gaugeTensor hG hR gL hypProfile (-ρ') j i := fun hy i j =>
    Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => by
      rw [Set.mem_ofPred_eq, hfdef, hΦ]; exact gaugedTensorH_cutGauge_eq hG hR hlink hz i j
  -- the gauge condition `f(∂₀, ·) = 0`
  set y₀ : E3 := ((r + ρ') / 2) • e0 with hy₀
  have hy₀n : ‖y₀‖ = (r + ρ') / 2 := by
    rw [hy₀, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hy₀K : y₀ ∉ K₀ := by
    rw [hK₀def, mem_closedBall, dist_zero_right, hy₀n]; push Not; linarith
  have hy₀U : y₀ ∈ ball (0 : E3) ρ' := by
    rw [mem_ball_zero_iff, hy₀n]; linarith
  have hGc : ∀ z : E3, z 0 = -ρ' →
      G z = Real.exp (-2 * hypProfile (-ρ')) • ContinuousLinearMap.id ℝ E3 := by
    intro z hz
    have hzK : z ∉ K₀ := fun hzK => by
      have h1 : ‖z‖ ≤ r := by rwa [hK₀def, mem_closedBall_zero_iff] at hzK
      have h2 := PiLp.norm_apply_le z 0
      rw [Real.norm_eq_abs, hz, abs_neg, abs_of_pos (by rw [hρ'def]; norm_num)] at h2
      linarith
    rw [hGK z hzK, heightCometric_hyp_apply, hypMu, hz]
  have hf0 : ∀ j x, f 0 j x = 0 := by
    intro j x
    by_cases hx : x ∈ K₀
    · have hxU := hK₀U hx
      rw [hfs, (hfU hxU j 0).eq_of_nhds]
      have hxn : ‖x‖ ≤ r := by rwa [hK₀def, mem_closedBall_zero_iff] at hx
      have h0 : |x 0| ≤ ‖x‖ := by
        have := PiLp.norm_apply_le x 0; rwa [Real.norm_eq_abs] at this
      exact gaugeTensor_zero_left hG hR hgG contDiff_hypProfile.continuous hGc
        (by linarith [neg_abs_le (x 0)])
        (gauge_confined_hyp hG hR hrρ' hρ'2 hR2 hψ'
          (fun z hz => (hS1 z hz).trans (by linarith)) hy₀U (hψ y₀ hy₀U hy₀K) hx) j
    · by_contra h; exact hx (hfK 0 j x h)
  -- the global smallness bounds
  have hf16 : ∀ i j x, ‖iteratedFDeriv ℝ 16 (f i j) x‖ ≤ ε := by
    intro i j x
    by_cases hxU : x ∈ ball (0 : E3) ρ'
    · rw [((hfU hxU i j).iteratedFDeriv ℝ 16).eq_of_nhds]
      exact (hS2 j i x hxU).trans hε₁ε
    · have hx : x ∉ K₀ := fun h => hxU (hK₀U h)
      rw [((hf0near i j x hx).iteratedFDeriv ℝ 16).eq_of_nhds,
        show (fun _ : E3 => (0 : ℝ)) = 0 from rfl, iteratedFDeriv_zero]
      simpa using hε.le
  have hfexp : ∀ i j x, |f i j x| ≤ Real.exp (2 * hypMu x) / 3 := by
    intro i j x
    by_cases hxU : x ∈ ball (0 : E3) ρ'
    · rw [(hfU hxU i j).eq_of_nhds]
      have hxn : ‖x‖ < 3 / 8 := by rw [mem_ball_zero_iff, hρ'def] at hxU; exact hxU
      have h0 : |x 0| ≤ ‖x‖ := by
        have := PiLp.norm_apply_le x 0; rwa [Real.norm_eq_abs] at this
      have hx0 : x 0 < 3 / 8 := by linarith [le_abs_self (x 0)]
      have hx0' : -1 / 2 ≤ x 0 := by linarith [neg_abs_le (x 0)]
      have hpos : 0 < 1 + x 0 := by linarith
      have hsq : (1 + x 0) ^ 2 ≤ 121 / 64 := by nlinarith
      have hexp : 64 / 121 ≤ Real.exp (2 * hypMu x) := by
        rw [exp_two_hypMu hx0']
        rw [le_inv_comm₀ (by norm_num) (by positivity)]
        calc (1 + x 0) ^ 2 ≤ 121 / 64 := hsq
          _ = (64 / 121 : ℝ)⁻¹ := by norm_num
      linarith [hS3 j i x hxU]
    · have hx : x ∉ K₀ := fun h => hxU (hK₀U h)
      rw [(hf0near i j x hx).eq_of_nhds, abs_zero]
      positivity
  -- boundary distances of the gauged metric
  have hnotK : ∀ z ∈ frontier (ball (0 : E3) ρ), z ∉ K₀ := fun z hz hzK => by
    rw [frontier_ball 0 hρ.ne', mem_sphere_zero_iff_norm] at hz
    rw [hK₀def, mem_closedBall_zero_iff, hz] at hzK
    linarith
  have hidK : ∀ x ∉ K₀, Φ x = x := fun x hx => (hΦid x hx).eq_of_nhds
  have hdΦ : ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      riemDist (closure (ball (0 : E3) ρ)) (perturbedMetric hypMu f) p p' =
        riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p' :=
    fun p hp p' hp' => by
      have hΦ1 : ContDiff ℝ 1 (Φ : E3 → E3) := by rw [hΦ]; exact_mod_cast hψc 1
      rw [hfdef, perturbedMetric_gaugedTensorH,
        boundary_rigidity_isometry_gauge_invariance hΦ1 (by exact_mod_cast hΦs 1)
          (fun x => Φ.symm_apply_apply x) (fun y => Φ.apply_symm_apply y)
          (mem_iff_of_injective_of_eq_self Φ.injective (hK₀Ω.trans subset_closure) hidK)
          (hidK p (hnotK p hp)) (hidK p' (hnotK p' hp')), hdist p hp p' hp']
  -- R1-R3: rigidity
  have hzero := hrig f hfc hfs hfK hf0 hf16
    (fun x hx s hs => rayTensor_nonneg_hyp hR hρ hρρ' hρ'2 hρ'R.le
      (fun i j => (hfc i j).continuous) (fun i j x h => hK₀Ω (hfK i j x h)) hfexp
      (fun p hp p' hp' => (hdΦ p hp p' hp').ge) hx hs)
    (fun M hM hb x hx s hs => hupper f (fun i j => (hfc i j).of_le (by norm_num))
      (fun i j x h => hK₀Ω (hfK i j x h)) M hM
      (fun i j m hm x => hb i j m (hm.trans (by norm_num)) x)
      (fun p hp p' hp' => (hdΦ p hp p' hp').le) x hx s hs)
  refine ⟨Φ, hidK, fun n => ?_, hΦs, fun x => ?_⟩
  · rw [hΦ]; exact hψc n
  · ext i j
    have := hzero i j x
    simp only [hfdef, gaugedTensorH, sub_eq_zero] at this
    rw [this, expConformalMetric, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp

end Assembly

/-! ## Discharging R4 -/

section Discharge

/-- **Named input R4 holds** (`SemigeodesicGaugeSmallHyp3D.exists_gaugeSmall_hyp`) for the plane
`x₀ = -ρ'` below `ball 0 ρ'`, once `5 ρ' ≤ R`. -/
theorem gaugeSmallnessHypBall {ρ' R : ℝ} (hρ' : 0 < ρ') (hR : 0 < R) (hρ'R : 5 * ρ' ≤ R)
    (K₀ : Set E3) : GaugeSmallnessHypBall ρ' (-ρ') hR K₀ := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := SemigeodesicGaugeSmallHyp3D.exists_gaugeSmall_hyp hρ' hR le_rfl
    (by rw [abs_neg, abs_of_pos hρ']; linarith) hε
  exact ⟨δ, hδ, fun G hG gL hgG _ hGδ => ⟨fun x hx => (h G hG gL hgG hGδ x hx).1,
    fun i j x hx => (h G hG gL hgG hGδ x hx).2.1 i j,
    fun i j x hx => (h G hG gL hgG hGδ x hx).2.2 i j⟩⟩

/-- **Local boundary rigidity of a small hyperbolic ball** (BR1-Curved R7), with R4 discharged:
CONDITIONAL only on the named input R6b `NoConjugateNearHyp r (3/8)` (no conjugate points for
`C²`-small perturbations of `g₀` on `ball 0 (3/8)`). Statement as in
`local_boundary_rigidity_hyperbolic_ball`. -/
theorem local_boundary_rigidity_hyperbolic_ball_of_noConj {r ρ R : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR2 : 2 ≤ R) (hnoconj : NoConjugateNearHyp r (3 / 8) hR) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : E3) r, G z = G₀ z) →
      (∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ) →
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        riemDist (closure (ball (0 : E3) ρ)) g p p' =
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p') →
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ closedBall (0 : E3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x, pullbackMetric Φ g x = expConformalMetric hypMu x :=
  local_boundary_rigidity_hyperbolic_ball hR hr hrρ hρ4 hR2
    (gaugeSmallnessHypBall (by norm_num) hR (by linarith) _) hnoconj

end Discharge

end MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D
