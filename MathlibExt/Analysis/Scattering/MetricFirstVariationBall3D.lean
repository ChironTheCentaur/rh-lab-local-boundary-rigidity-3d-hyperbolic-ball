/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFirstVariation3D

/-!
# First Variation of the Boundary Distance on a Sphere (BR1-Curved, rung R5a)

Ball analogue of `MetricFirstVariation3D` (the cube version). For a general smooth cometric
`G = g⁻¹` on `ℝ^d`, simple on an open `U ⊇ closedBall 0 ρ`, for which the closed ball is
geodesically convex (`IsMetricBallConvex`), the distance `d_g` in the closed ball between two
points `x ≠ y` is the polar radius `r_y(x)` (`riemDist_eq_metricPolarCalib_ball`), and so along
the sphere it varies by the arrival covector:

* `hasSphereFirstVariation_of_simple`: for `x ≠ y` on the closed ball with `x` on the sphere
  `‖x‖ = ρ`, and `exp_y ζ = x` (`ζ` in the polar domain), `d_g(x, y) = N(ζ)`, the arrival covector
  `ξ = ξ_end(ζ)` is outward-or-tangent (`⟨x, G ξ⟩ ≥ 0`), and for every tangent vector `w ⟂ x`
  (`‖w‖ = ρ`) the derivative of `h ↦ d_g(cos h x + sin h w, y)` at `0` is `⟨ξ, w⟩`.
* `eq_of_tangential_eq_sphere`: a unit covector at a sphere point is determined by its tangential
  part among the outward-or-tangent ones, once one of them is strictly outward.
* `endCovector_eq_of_boundaryDist_eq`: two metrics, equal on the sphere, with equal boundary
  distances: the polar geodesics from `y` to `x` arrive with the same covector and length.
* `metricFlow_eq_of_boundaryDist_eq`: **lens agreement on the sphere**: a unit geodesic of `G₂`
  from a sphere point `a` (strictly inward) to a sphere point `a'` (strictly outward), inside `U`,
  is also the `G₁`-geodesic of the same datum, with the same final point, covector and time.
* `isMetricBallConvex_of_eqOn`: ball convexity holds whenever `G` equals a conformal cometric
  `e^{-2μ} I` on `{‖x‖ > r}` (`r ≤ ρ`) with `1 + Dμ(x) x > 0` there. This covers the hyperbolic
  background itself and every perturbation supported in `closedBall 0 r`
  (`isMetricBallConvex_hyp_of_eqOn`).

No novelty is claimed for the mathematics (first variation of arc length; Stefanov-Uhlmann,
Burago-Ivanov); this is the ball form of the cube layer used by the flat local rigidity chain.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

variable {d : ℕ}

/-! ## The named convexity hypothesis -/

section Convex

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Ball convexity** (named hypothesis): a unit geodesic segment (`H = 1/2`) in
`closedBall 0 R` whose two endpoints lie in `closedBall 0 ρ` stays in `closedBall 0 ρ`. -/
def IsMetricBallConvex (ρ : ℝ) : Prop :=
  ∀ y θ : Ed d, metricHam G (y, θ) = 1 / 2 → ∀ T : ℝ, 0 ≤ T →
    (∀ t ∈ Icc 0 T, ‖(metricFlow hG hR t (y, θ)).1‖ ≤ R) →
    y ∈ closedBall (0 : Ed d) ρ → (metricFlow hG hR T (y, θ)).1 ∈ closedBall (0 : Ed d) ρ →
    ∀ t ∈ Icc 0 T, (metricFlow hG hR t (y, θ)).1 ∈ closedBall (0 : Ed d) ρ

end Convex

/-! ## Distance = polar radius on the closed ball -/

section Calib

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Upper bound.** Under ball convexity, on a simple `U ⊇ closedBall 0 ρ`, the distance in the
closed ball from `x'` to `y` is at most the polar radius `r_y(x')`. -/
theorem riemDist_le_metricPolarCalib_ball {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {ρ : ℝ} (hBU : closedBall (0 : Ed d) ρ ⊆ U) (hconv : IsMetricBallConvex hG hR ρ)
    {g : AnisoMatR d} (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {x' y : Ed d}
    (hx' : x' ∈ closedBall (0 : Ed d) ρ) (hy : y ∈ closedBall (0 : Ed d) ρ) (hne : x' ≠ y) :
    riemDist (closedBall (0 : Ed d) ρ) g x' y ≤ metricPolarCalib hG hR U y x' := by
  obtain ⟨ζ, hζ, rfl⟩ := (hU.bijOn y (hBU hy)).surjOn ⟨hBU hx', hne⟩
  rw [metricPolarCalib_metricExp hG hR hU (hBU hy) hζ]
  set N := metricNorm G y ζ
  set θ := metricDir G y ζ
  have hθ : metricHam G (y, θ) = 1 / 2 := metricHam_metricDir hG hζ.1
  have hN := (metricNorm_pos hG (p := y) hζ.1).le
  have hball := metricPolarDomain_ball hG hR hU (hBU hy) hζ
  have hend : (metricFlow hG hR N (y, θ)).1 = metricExp hG hR y ζ := rfl
  have hin := hconv y θ hθ N hN hball hy (by rw [hend]; exact hx')
  set γ : ℝ → Ed d := fun s => (metricFlow hG hR (N * (1 - s)) (y, θ)).1
  have hγ : AdmissibleCurve (closedBall (0 : Ed d) ρ) (metricExp hG hR y ζ) y γ := by
    refine ⟨by simp [γ, hend], by simp [γ, metricFlow_zero], fun s hs => ?_, ?_⟩
    · exact hin _ ⟨mul_nonneg hN (by linarith [hs.2]), by nlinarith [hs.1]⟩
    · have hlin : ContDiff ℝ 1 fun s : ℝ => ((y, θ), N * (1 - s)) :=
        contDiff_const.prodMk (contDiff_const.mul (contDiff_const.sub contDiff_id))
      exact (contDiff_metricFlow_fst hG hR 1).comp hlin
  calc riemDist (closedBall (0 : Ed d) ρ) g (metricExp hG hR y ζ) y ≤ riemCurveLen g γ 0 1 :=
        riemDist_le_riemCurveLen hγ
    _ = N := riemCurveLen_reverse_geodesic hG hR hg hθ hN hball

/-- **Lower bound (calibration).** On a simple `U ⊇ closedBall 0 ρ`, the distance in the closed
ball from `x' ≠ y` to `y` is at least the polar radius `r_y(x')`. -/
theorem metricPolarCalib_le_riemDist_ball {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {ρ : ℝ} (hBU : closedBall (0 : Ed d) ρ ⊆ U) {g : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {x' y : Ed d}
    (hx' : x' ∈ closedBall (0 : Ed d) ρ) (hy : y ∈ closedBall (0 : Ed d) ρ) (hne : x' ≠ y) :
    metricPolarCalib hG hR U y x' ≤ riemDist (closedBall (0 : Ed d) ρ) g x' y := by
  have hconv := convex_closedBall (0 : Ed d) ρ
  have hseg : AdmissibleCurve (closedBall (0 : Ed d) ρ) x' y (fun t => x' + t • (y - x')) := by
    refine ⟨by simp, by simp, fun t ht => ?_, by fun_prop⟩
    have := hconv hx' hy (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert this using 1
    dsimp only
    rw [smul_sub, sub_smul, one_smul]; abel
  refine le_csInf ⟨riemCurveLen g (fun t => x' + t • (y - x')) 0 1,
    ⟨fun t => x' + t • (y - x'), hseg, rfl⟩⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact metricPolarCalib_le_riemCurveLen hG hR
    (MetricBoundaryDetermination3D.continuous_of_cometric hG hg) hg hU hBU (hBU hy) hne hγ

/-- **`d = r_y` on the closed ball.** -/
theorem riemDist_eq_metricPolarCalib_ball {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {ρ : ℝ} (hBU : closedBall (0 : Ed d) ρ ⊆ U) (hconv : IsMetricBallConvex hG hR ρ)
    {g : AnisoMatR d} (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) {x' y : Ed d}
    (hx' : x' ∈ closedBall (0 : Ed d) ρ) (hy : y ∈ closedBall (0 : Ed d) ρ) (hne : x' ≠ y) :
    riemDist (closedBall (0 : Ed d) ρ) g x' y = metricPolarCalib hG hR U y x' :=
  le_antisymm (riemDist_le_metricPolarCalib_ball hG hR hU hBU hconv hg hx' hy hne)
    (metricPolarCalib_le_riemDist_ball hG hR hU hBU hg hx' hy hne)

end Calib

/-! ## Great circles on the sphere -/

/-- The great circle `h ↦ cos h • x + sin h • w` through `x` with velocity `w`. -/
noncomputable def sphereCurve (x w : Ed d) (h : ℝ) : Ed d := Real.cos h • x + Real.sin h • w

lemma sphereCurve_zero (x w : Ed d) : sphereCurve x w 0 = x := by simp [sphereCurve]

lemma hasDerivAt_sphereCurve (x w : Ed d) : HasDerivAt (sphereCurve x w) w 0 := by
  have h1 := (Real.hasDerivAt_cos 0).smul_const x
  have h2 := (Real.hasDerivAt_sin 0).smul_const w
  have := h1.add h2
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at this
  exact this

lemma norm_sphereCurve {x w : Ed d} (hxw : ⟪x, w⟫ = 0) (hw : ‖w‖ = ‖x‖) (h : ℝ) :
    ‖sphereCurve x w h‖ = ‖x‖ := by
  have hsq : ‖sphereCurve x w h‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [sphereCurve, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, hxw, hw, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-! ## First variation along the sphere -/

section FirstVariation

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Arrival covectors are outward or tangent.** If the closed ball is convex, a polar geodesic
from `y` in the closed ball arriving at a sphere point `x` arrives with `⟨x, G(x) ξ_end⟩ ≥ 0`. -/
theorem inner_endCovector_nonneg {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U) {ρ : ℝ}
    (hconv : IsMetricBallConvex hG hR ρ) {y : Ed d} (hyU : y ∈ U)
    (hy : y ∈ closedBall (0 : Ed d) ρ) {ζ : Ed d} (hζ : ζ ∈ metricPolarDomain hG hR y U)
    (hx : ‖metricExp hG hR y ζ‖ = ρ) :
    0 ≤ ⟪metricExp hG hR y ζ,
      G (metricExp hG hR y ζ) (metricEndCovector hG hR y ζ)⟫ := by
  set N := metricNorm G y ζ
  set θ := metricDir G y ζ
  set φ := fun t => metricFlow hG hR t (y, θ)
  have hθ : metricHam G (y, θ) = 1 / 2 := metricHam_metricDir hG hζ.1
  have hNpos : 0 < N := metricNorm_pos hG hζ.1
  have hball := metricPolarDomain_ball hG hR hU hyU hζ
  have hxN : (φ N).1 = metricExp hG hR y ζ := rfl
  have hin := hconv y θ hθ N hNpos.le hball hy (by
    rw [hxN, mem_closedBall_zero_iff, hx])
  have hband : metricHam G (y, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hθ]; norm_num
  have hv := metricFlow_velocity hG hR hband (t := N) (hball N ⟨hNpos.le, le_rfl⟩)
  have hf : HasDerivAt (fun t => ‖(φ t).1‖ ^ 2)
      (2 * ⟪(φ N).1, G (φ N).1 (φ N).2⟫) N := by
    have := hv.norm_sq
    simpa [φ, real_inner_comm] using this
  by_contra hneg
  push Not at hneg
  have hD : 2 * ⟪(φ N).1, G (φ N).1 (φ N).2⟫ < 0 := by
    change 2 * ⟪metricExp hG hR y ζ, G (metricExp hG hR y ζ) (metricEndCovector hG hR y ζ)⟫ < 0
    linarith
  have hsl := hf.tendsto_slope.mono_left
    (nhdsWithin_mono _ fun u (hu : u ∈ Iio N) => ne_of_lt hu)
  have hev : ∀ᶠ u in 𝓝[<] N, slope (fun t => ‖(φ t).1‖ ^ 2) N u < 0 := hsl (Iio_mem_nhds hD)
  obtain ⟨u, hu1, hu2⟩ := (hev.and (Ioo_mem_nhdsLT hNpos)).exists
  rw [slope_def_field] at hu1
  have hneg' : u - N < 0 := by linarith [hu2.2]
  rw [div_neg_iff] at hu1
  have hfN : ‖(φ N).1‖ ^ 2 = ρ ^ 2 := by rw [hxN, hx]
  have hgt : ρ ^ 2 < ‖(φ u).1‖ ^ 2 := by
    rcases hu1 with ⟨h1, -⟩ | ⟨-, h2⟩
    · linarith
    · linarith
  have hmem := hin u ⟨hu2.1.le, hu2.2.le⟩
  rw [mem_closedBall_zero_iff] at hmem
  have hρ : 0 ≤ ρ := by rw [← hx]; exact norm_nonneg _
  nlinarith [norm_nonneg (φ u).1]

/-- **First variation on the sphere** (named form): for `y` in the closed ball and `x ≠ y` on the
sphere `‖x‖ = ρ`, with `x = exp_y ζ` for `ζ` in the polar domain, the distance is the polar
length, the arrival covector is outward or tangent, and along every great circle through `x` with
tangent velocity `w ⟂ x` the distance `d_g(·, y)` has derivative `⟨ξ_end, w⟩`. -/
def HasSphereFirstVariation (U : Set (Ed d)) (g : AnisoMatR d) (ρ : ℝ) : Prop :=
  ∀ y ∈ closedBall (0 : Ed d) ρ, ∀ ζ ∈ metricPolarDomain hG hR y U,
    ‖metricExp hG hR y ζ‖ = ρ → metricExp hG hR y ζ ≠ y →
    metricNorm G y ζ = riemDist (closedBall (0 : Ed d) ρ) g (metricExp hG hR y ζ) y ∧
    0 ≤ ⟪metricExp hG hR y ζ, G (metricExp hG hR y ζ) (metricEndCovector hG hR y ζ)⟫ ∧
    ∀ w : Ed d, ⟪metricExp hG hR y ζ, w⟫ = 0 → ‖w‖ = ρ →
      HasDerivAt (fun h => riemDist (closedBall (0 : Ed d) ρ) g
        (sphereCurve (metricExp hG hR y ζ) w h) y) ⟪metricEndCovector hG hR y ζ, w⟫ 0

/-- **First variation on the sphere from simplicity and ball convexity** (rung R5a). -/
theorem hasSphereFirstVariation_of_simple {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {ρ : ℝ} (hBU : closedBall (0 : Ed d) ρ ⊆ U) (hconv : IsMetricBallConvex hG hR ρ)
    {g : AnisoMatR d} (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp) :
    HasSphereFirstVariation hG hR U g ρ := by
  intro y hy ζ hζ hx hne
  set x := metricExp hG hR y ζ with hxdef
  have hxB : x ∈ closedBall (0 : Ed d) ρ := by rw [mem_closedBall_zero_iff, hx]
  refine ⟨?_, inner_endCovector_nonneg hG hR hU hconv (hBU hy) hy hζ hx, fun w hxw hw => ?_⟩
  · rw [riemDist_eq_metricPolarCalib_ball hG hR hU hBU hconv hg hxB hy hne,
      metricPolarCalib_metricExp hG hR hU (hBU hy) hζ]
  · have hgrad := hasFDerivAt_metricPolarCalib hG hR hU (hBU hy) hζ
    have hc := hasDerivAt_sphereCurve x w
    have hcomp := hgrad.comp_hasDerivAt_of_eq (0 : ℝ) hc (sphereCurve_zero x w).symm
    have hval : innerSL ℝ (metricEndCovector hG hR y ζ) w = ⟪metricEndCovector hG hR y ζ, w⟫ :=
      rfl
    rw [hval] at hcomp
    refine hcomp.congr_of_eventuallyEq ?_
    have hcont : Tendsto (sphereCurve x w) (𝓝 0) (𝓝 x) := by
      simpa [sphereCurve_zero] using hc.continuousAt.tendsto
    have hne' : ∀ᶠ h in 𝓝 (0 : ℝ), sphereCurve x w h ≠ y :=
      hcont.eventually (isOpen_ne.mem_nhds hne)
    filter_upwards [hne'] with h hh
    have hmem : sphereCurve x w h ∈ closedBall (0 : Ed d) ρ := by
      rw [mem_closedBall_zero_iff, norm_sphereCurve hxw (by rw [hw, hx]), hx]
    exact riemDist_eq_metricPolarCalib_ball hG hR hU hBU hconv hg hmem hy hh

end FirstVariation

/-! ## The covector from its tangential part -/

/-- **A unit covector at a sphere point is determined by its tangential part** among the
outward-or-tangent ones, once one of them is strictly outward: if `⟨ξ, w⟩ = ⟨η, w⟩` for every
`w ⟂ x`, both are unit for `G(x)`, `⟨x, G ξ⟩ > 0` and `⟨x, G η⟩ ≥ 0`, then `η = ξ`. -/
theorem eq_of_tangential_eq_sphere {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {x ξ η : Ed d} (hξ : metricHam G (x, ξ) = 1 / 2) (hη : metricHam G (x, η) = 1 / 2)
    (htan : ∀ w, ⟪x, w⟫ = 0 → ⟪ξ, w⟫ = ⟪η, w⟫) (hout : 0 < ⟪x, G x ξ⟫)
    (hout' : 0 ≤ ⟪x, G x η⟫) : η = ξ := by
  have hx : x ≠ 0 := by rintro rfl; simp at hout
  have hxx : 0 < ‖x‖ ^ 2 := by positivity
  set v := η - ξ
  set l := ⟪v, x⟫ / ‖x‖ ^ 2
  set u := v - l • x
  have hxu : ⟪x, u⟫ = 0 := by
    simp only [u, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, l,
      real_inner_comm x v]
    field_simp; ring
  have hvu : ⟪v, u⟫ = 0 := by
    simp only [v, inner_sub_left]; rw [htan u hxu]; ring
  have huu : ⟪u, u⟫ = 0 := by
    calc ⟪u, u⟫ = ⟪v - l • x, u⟫ := rfl
      _ = ⟪v, u⟫ - l * ⟪x, u⟫ := by rw [inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [hvu, hxu]; ring
  have hu0 : u = 0 := inner_self_eq_zero.1 huu
  have hηe : η = ξ + l • x := by
    have : v = l • x := sub_eq_zero.1 hu0
    rw [← this]; simp [v]
  set A := ⟪x, G x ξ⟫
  set B := ⟪x, G x x⟫
  have hB : 0 < B := hG.pos x x hx
  have hsymm : ⟪ξ, G x x⟫ = A := by rw [← hG.symm, real_inner_comm]
  have hEξ : ⟪ξ, G x ξ⟫ = 1 := by unfold metricHam at hξ; simp only at hξ; linarith
  have hEη : ⟪η, G x η⟫ = 1 := by unfold metricHam at hη; simp only at hη; linarith
  have hexp : ⟪η, G x η⟫ = ⟪ξ, G x ξ⟫ + 2 * l * A + l ^ 2 * B := by
    rw [hηe]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsymm]
    ring
  have hlin : ⟪x, G x η⟫ = A + l * B := by
    rw [hηe]; simp only [map_add, map_smul, inner_add_right, real_inner_smul_right]; rfl
  have hl : l = 0 := by
    by_contra hl
    have h1 : l * (2 * A + l * B) = 0 := by nlinarith [hexp, hEξ, hEη]
    have h2 : 2 * A + l * B = 0 := (mul_eq_zero.1 h1).resolve_left hl
    nlinarith [hlin, hout']
  rw [hηe, hl, zero_smul, add_zero]


/-! ## Lens agreement on the sphere -/

section Lens

variable {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d} (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂)
  {R : ℝ} (hR : 0 < R)

lemma metricHam_congr_base {G G' : Ed d → Ed d →L[ℝ] Ed d} {q : Phase d} (h : G q.1 = G' q.1) :
    metricHam G q = metricHam G' q := by
  simp [metricHam, h]

/-- **Equal boundary distances give equal arrival covectors** (consequence of the sphere first
variation). If `G₁ = G₂` on the sphere `‖z‖ = ρ` and `d_{g₁} = d_{g₂}` on the sphere, then for
`y ≠ x` on the sphere, polar geodesics from `y` to `x` of the two metrics arrive with the same
covector and have the same length, provided the `G₂`-one arrives strictly outward. -/
theorem endCovector_eq_of_boundaryDist_eq {U : Set (Ed d)} {ρ : ℝ} {g₁ g₂ : AnisoMatR d}
    (hfv₁ : HasSphereFirstVariation hG₁ hR U g₁ ρ) (hfv₂ : HasSphereFirstVariation hG₂ hR U g₂ ρ)
    (hGs : ∀ z : Ed d, ‖z‖ = ρ → G₁ z = G₂ z)
    (hdist : ∀ p : Ed d, ‖p‖ = ρ → ∀ p' : Ed d, ‖p'‖ = ρ →
      riemDist (closedBall (0 : Ed d) ρ) g₁ p p' = riemDist (closedBall (0 : Ed d) ρ) g₂ p p')
    {x y : Ed d} (hx : ‖x‖ = ρ) (hy : ‖y‖ = ρ) (hxy : x ≠ y)
    {ζ₁ ζ₂ : Ed d} (hζ₁ : ζ₁ ∈ metricPolarDomain hG₁ hR y U) (he₁ : metricExp hG₁ hR y ζ₁ = x)
    (hζ₂ : ζ₂ ∈ metricPolarDomain hG₂ hR y U) (he₂ : metricExp hG₂ hR y ζ₂ = x)
    (hout : 0 < ⟪x, G₂ x (metricEndCovector hG₂ hR y ζ₂)⟫) :
    metricEndCovector hG₁ hR y ζ₁ = metricEndCovector hG₂ hR y ζ₂ ∧
      metricNorm G₁ y ζ₁ = metricNorm G₂ y ζ₂ := by
  have hyB : y ∈ closedBall (0 : Ed d) ρ := by rw [mem_closedBall_zero_iff, hy]
  obtain ⟨hN₁, hout₁, hd₁⟩ := hfv₁ y hyB ζ₁ hζ₁ (by rw [he₁, hx]) (by rw [he₁]; exact hxy)
  obtain ⟨hN₂, -, hd₂⟩ := hfv₂ y hyB ζ₂ hζ₂ (by rw [he₂, hx]) (by rw [he₂]; exact hxy)
  rw [he₁] at hN₁ hout₁ hd₁
  rw [he₂] at hN₂ hd₂
  have hE₁ := metricHam_endCovector hG₁ hR (p := y) hζ₁.1
  have hE₂ := metricHam_endCovector hG₂ hR (p := y) hζ₂.1
  rw [he₁] at hE₁
  rw [he₂] at hE₂
  set e₁ := metricEndCovector hG₁ hR y ζ₁
  set e₂ := metricEndCovector hG₂ hR y ζ₂
  have hGx := hGs x hx
  -- the tangential parts agree
  have htan1 : ∀ w : Ed d, ⟪x, w⟫ = 0 → ‖w‖ = ρ → ⟪e₂, w⟫ = ⟪e₁, w⟫ := by
    intro w hxw hw
    have h1 := hd₁ w hxw hw
    have h2 := hd₂ w hxw hw
    have hfun : (fun h => riemDist (closedBall (0 : Ed d) ρ) g₁ (sphereCurve x w h) y) =
        fun h => riemDist (closedBall (0 : Ed d) ρ) g₂ (sphereCurve x w h) y := by
      funext h
      exact hdist _ (by rw [norm_sphereCurve hxw (by rw [hw, hx]), hx]) y hy
    rw [hfun] at h1
    exact h2.unique h1
  have htan : ∀ w : Ed d, ⟪x, w⟫ = 0 → ⟪e₂, w⟫ = ⟪e₁, w⟫ := by
    intro w hxw
    by_cases hw0 : w = 0
    · simp [hw0]
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    set c := ρ / ‖w‖
    have hc : c ≠ 0 := by
      have hρ : ρ ≠ 0 := by
        intro h0; apply hxy
        rw [h0, norm_eq_zero] at hx hy; rw [hx, hy]
      exact div_ne_zero hρ hwpos.ne'
    have hnorm : ‖c • w‖ = ρ := by
      have hρ0 : 0 ≤ ρ := by rw [← hx]; exact norm_nonneg _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hρ0 hwpos.le),
        div_mul_cancel₀ _ hwpos.ne']
    have := htan1 (c • w) (by rw [real_inner_smul_right, hxw, mul_zero]) hnorm
    rw [real_inner_smul_right, real_inner_smul_right] at this
    exact mul_left_cancel₀ hc this
  have hE₁' : metricHam G₂ (x, e₁) = 1 / 2 := by
    rw [← hE₁]; exact (metricHam_congr_base hGx).symm
  have hout₁' : 0 ≤ ⟪x, G₂ x e₁⟫ := by rw [← hGx]; exact hout₁
  refine ⟨eq_of_tangential_eq_sphere hG₂ hE₂ hE₁' htan hout hout₁', ?_⟩
  rw [hN₁, hN₂]
  exact hdist x hx y hy

/-- The reversed trajectory of a unit datum is a polar ray from its endpoint, as long as the
trajectory stays in `U` before its endpoint. -/
lemma reverse_mem_metricPolarDomain {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G)
    {U : Set (Ed d)} {q : Phase d} (hq : metricHam G q = 1 / 2) {T : ℝ} (hT : 0 < T)
    (hin : ∀ u ∈ Ico 0 T, (metricFlow hG hR u q).1 ∈ U) :
    T • (-(metricFlow hG hR T q).2) ∈ metricPolarDomain hG hR (metricFlow hG hR T q).1 U := by
  obtain ⟨hN, hD, -, -⟩ := metricExp_reverse hG hR hq hT
  refine ⟨fun h0 => ?_, fun s hs => ?_⟩
  · have h := congrArg (metricNorm G (metricFlow hG hR T q).1) h0
    rw [hN, metricNorm_zero] at h
    exact hT.ne' h
  · rw [metricExp_smul hG hR _ _ hs.1, hN, hD]
    have hrev := metricFlow_reverse hG hR T (s * T) q
    rw [show ((metricFlow hG hR T q).1, -(metricFlow hG hR T q).2) =
      velFlip (metricFlow hG hR T q) from rfl, hrev]
    exact hin _ ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩

/-- **Lens agreement on the sphere from equal boundary distances.** Let `G₁, G₂` be simple on an
open `U`, with the sphere first variation on `closedBall 0 ρ`, equal on the sphere, with equal
boundary distances on the sphere. A unit `G₂`-geodesic from a sphere point `a` (strictly inward,
`⟨a, G₂ θ⟩ < 0`) that stays in `U` and reaches a different sphere point at time `T`, strictly
outward, is the `G₁`-geodesic of the same datum up to time `T`: same endpoint, same covector. -/
theorem metricFlow_eq_of_boundaryDist_eq {U : Set (Ed d)} (hU₁ : IsMetricSimpleOn hG₁ hR U)
    {ρ : ℝ} {g₁ g₂ : AnisoMatR d}
    (hfv₁ : HasSphereFirstVariation hG₁ hR U g₁ ρ) (hfv₂ : HasSphereFirstVariation hG₂ hR U g₂ ρ)
    (hGs : ∀ z : Ed d, ‖z‖ = ρ → G₁ z = G₂ z)
    (hdist : ∀ p : Ed d, ‖p‖ = ρ → ∀ p' : Ed d, ‖p'‖ = ρ →
      riemDist (closedBall (0 : Ed d) ρ) g₁ p p' = riemDist (closedBall (0 : Ed d) ρ) g₂ p p')
    {a θ : Ed d} (ha : ‖a‖ = ρ) (haU : a ∈ U) (hθ : metricHam G₂ (a, θ) = 1 / 2)
    {T : ℝ} (hT : 0 < T) (hin : ∀ t ∈ Ioc 0 T, (metricFlow hG₂ hR t (a, θ)).1 ∈ U)
    (hend : ‖(metricFlow hG₂ hR T (a, θ)).1‖ = ρ) (hne : (metricFlow hG₂ hR T (a, θ)).1 ≠ a)
    (hstart : ⟪a, G₂ a θ⟫ < 0)
    (hout : 0 < ⟪(metricFlow hG₂ hR T (a, θ)).1,
      G₂ (metricFlow hG₂ hR T (a, θ)).1 (metricFlow hG₂ hR T (a, θ)).2⟫) :
    metricFlow hG₁ hR T (a, θ) = metricFlow hG₂ hR T (a, θ) := by
  set a' := (metricFlow hG₂ hR T (a, θ)).1 with ha'def
  set θ' := (metricFlow hG₂ hR T (a, θ)).2 with hθ'def
  have hθ0 : θ ≠ 0 := by rintro rfl; simp [metricHam] at hθ
  have hN2 : metricNorm G₂ a (T • θ) = T := by
    rw [metricNorm_smul _ _ hT.le, metricNorm_eq_one hθ, mul_one]
  have hD2 : metricDir G₂ a (T • θ) = θ := by
    rw [metricDir_smul hG₂ _ _ hT, metricDir_eq_self hθ]
  have hζ₂ : T • θ ∈ metricPolarDomain hG₂ hR a U := by
    refine ⟨smul_ne_zero hT.ne' hθ0, fun s hs => ?_⟩
    rw [metricExp_smul hG₂ hR _ _ hs.1, hN2, hD2]
    exact hin _ ⟨mul_pos hs.1 hT, by nlinarith [hs.2]⟩
  have he₂ : metricExp hG₂ hR a (T • θ) = a' := by rw [metricExp, hN2, hD2]
  have hend₂ : metricEndCovector hG₂ hR a (T • θ) = θ' := by rw [metricEndCovector, hN2, hD2]
  have ha'U : a' ∈ U := hin T ⟨hT, le_rfl⟩
  obtain ⟨ζ₁, hζ₁, he₁⟩ := (hU₁.bijOn a haU).surjOn ⟨ha'U, hne⟩
  -- step 1: at the far end
  obtain ⟨hend₁, hN₁⟩ := endCovector_eq_of_boundaryDist_eq hG₁ hG₂ hR hfv₁ hfv₂ hGs hdist hend ha
    hne hζ₁ he₁ hζ₂ he₂ (by rw [hend₂]; exact hout)
  rw [hN2] at hN₁
  set θ₁ := metricDir G₁ a ζ₁
  have hθ₁ : metricHam G₁ (a, θ₁) = 1 / 2 := metricHam_metricDir hG₁ hζ₁.1
  have hflow₁ : metricFlow hG₁ hR T (a, θ₁) = (a', θ') := by
    ext1
    · change (metricFlow hG₁ hR T (a, θ₁)).1 = a'
      rw [← hN₁]; exact he₁
    · change (metricFlow hG₁ hR T (a, θ₁)).2 = θ'
      rw [← hN₁]; exact hend₁.trans hend₂
  -- step 2: at the near end, along the reversed chords
  have hin₂ : ∀ u ∈ Ico 0 T, (metricFlow hG₂ hR u (a, θ)).1 ∈ U := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero]; exact haU
    · exact hin u ⟨h, hu.2.le⟩
  have hin₁ : ∀ u ∈ Ico 0 T, (metricFlow hG₁ hR u (a, θ₁)).1 ∈ U := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero]; exact haU
    · have hs : u / T ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hT, (div_le_one hT).2 hu.2.le⟩
      have := hζ₁.2 _ hs
      rw [metricExp_smul hG₁ hR _ _ hs.1, hN₁, div_mul_cancel₀ _ hT.ne'] at this
      exact this
  have hP₂ := reverse_mem_metricPolarDomain hR hG₂ hθ hT hin₂
  have hP₁ := reverse_mem_metricPolarDomain hR hG₁ hθ₁ hT hin₁
  obtain ⟨hNr₂, hDr₂, her₂, hendr₂⟩ := metricExp_reverse hG₂ hR hθ hT
  obtain ⟨hNr₁, hDr₁, her₁, hendr₁⟩ := metricExp_reverse hG₁ hR hθ₁ hT
  rw [hflow₁] at hP₁ hNr₁ hDr₁ her₁ hendr₁
  simp only at hP₁ hNr₁ hDr₁ her₁ hendr₁
  have hstart' : 0 < ⟪a, G₂ a (metricEndCovector hG₂ hR a' (T • -θ'))⟫ := by
    have : metricEndCovector hG₂ hR a' (T • -θ') = -θ := hendr₂
    rw [this, map_neg, inner_neg_right]; linarith
  obtain ⟨hθeq, -⟩ := endCovector_eq_of_boundaryDist_eq hG₁ hG₂ hR hfv₁ hfv₂ hGs hdist ha hend
    (Ne.symm hne) hP₁ her₁ hP₂ her₂ hstart'
  have h1 : metricEndCovector hG₁ hR a' (T • -θ') = -θ₁ := hendr₁
  have h2 : metricEndCovector hG₂ hR a' (T • -θ') = -θ := hendr₂
  rw [h1, h2, neg_inj] at hθeq
  calc metricFlow hG₁ hR T (a, θ) = metricFlow hG₁ hR T (a, θ₁) := by rw [hθeq]
    _ = (a', θ') := hflow₁

end Lens

/-! ## Ball convexity from a radially monotone conformal factor off a small ball -/

section ConvexCrit

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Ball convexity criterion.** If `G = e^{-2μ} I` on `{‖z‖ > r}` with `1 + Dμ(z) z > 0` there
(inside `closedBall 0 R`), then every closed ball `closedBall 0 ρ`, `r ≤ ρ`, is convex for the
geodesics of `G`: at an interior maximum of `‖x(t)‖²` above `ρ²` the geodesic is in the conformal
region, where `⟨x, ξ⟩` is strictly increasing, so the maximum is not a maximum. -/
theorem isMetricBallConvex_of_eqOn {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {r ρ : ℝ}
    (hrρ : r ≤ ρ) (hGμ : ∀ z : Ed d, r < ‖z‖ → G z = conformalCometric μ z)
    (hrad : ∀ z : Ed d, r < ‖z‖ → ‖z‖ ≤ R → 0 < 1 + fderiv ℝ μ z z) :
    IsMetricBallConvex hG hR ρ := by
  intro y θ hH T hT hball hy hyT t ht
  by_contra hout
  set φ := fun s => metricFlow hG hR s (y, θ) with hφ
  set f := fun s => ‖(φ s).1‖ ^ 2 with hf
  have hcontφ : Continuous fun s => (φ s).1 :=
    (contDiff_metricFlow_fst hG hR 0).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hfc : Continuous f := (continuous_norm.comp hcontφ).pow 2
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hfc.continuousOn
  have hρ2 : ∀ z : Ed d, z ∈ closedBall (0 : Ed d) ρ → ‖z‖ ^ 2 ≤ ρ ^ 2 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hρ0 : 0 ≤ ρ := (norm_nonneg y).trans (mem_closedBall_zero_iff.1 hy)
  have hft : ρ ^ 2 < f t := by
    rw [mem_closedBall_zero_iff, not_le] at hout
    exact pow_lt_pow_left₀ hout hρ0 two_ne_zero
  have hft₀ : ρ ^ 2 < f t₀ := hft.trans_le (hmax ht)
  have hf0 : f 0 ≤ ρ ^ 2 := by
    simp only [hf, hφ, metricFlow_zero]; exact hρ2 y hy
  have hfT : f T ≤ ρ ^ 2 := hρ2 _ hyT
  have ht₀i : t₀ ∈ Ioo 0 T := by
    refine ⟨ht₀.1.lt_of_ne fun h => ?_, ht₀.2.lt_of_ne fun h => ?_⟩
    · rw [← h] at hft₀; linarith
    · rw [h] at hft₀; linarith
  have hz₀ : r < ‖(φ t₀).1‖ := by
    have : ρ < ‖(φ t₀).1‖ := by
      by_contra h; push Not at h
      have := pow_le_pow_left₀ (norm_nonneg _) h 2
      change ρ ^ 2 < ‖(φ t₀).1‖ ^ 2 at hft₀
      linarith
    linarith
  -- a neighbourhood of `t₀` on which the geodesic is in the conformal region
  have hopen : IsOpen {z : Ed d | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hev : ∀ᶠ s in 𝓝 t₀, r < ‖(φ s).1‖ ∧ s ∈ Ioo 0 T :=
    (hcontφ.continuousAt.eventually (hopen.mem_nhds hz₀)).and (Ioo_mem_nhds ht₀i.1 ht₀i.2)
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hev
  have hband : metricHam G (y, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hH]; norm_num
  -- derivatives on the conformal region
  have hderiv : ∀ s, r < ‖(φ s).1‖ → s ∈ Icc 0 T →
      HasDerivAt f (2 * (Real.exp (-2 * μ (φ s).1) * ⟪(φ s).1, (φ s).2⟫)) s ∧
      HasDerivAt (fun s => ⟪(φ s).1, (φ s).2⟫)
        (Real.exp (-2 * μ (φ s).1) * ‖(φ s).2‖ ^ 2 * (1 + fderiv ℝ μ (φ s).1 (φ s).1)) s := by
    intro s hs hsT
    have hR' := hball s hsT
    have hv := metricFlow_velocity hG hR hband (t := s) hR'
    have hp := metricFlow_momentum hG hR hband (t := s) hR'
    rw [hGμ _ hs] at hv
    have hHeq : metricHam G =ᶠ[𝓝 (φ s)] metricHam (conformalCometric μ) := by
      have hmem : {q : Phase d | r < ‖q.1‖} ∈ 𝓝 (φ s) :=
        (hopen.preimage continuous_fst).mem_nhds hs
      filter_upwards [hmem] with q hq
      exact metricHam_congr_base (hGμ _ hq)
    have hpg : posGrad (metricHam G) (φ s) = posGrad (metricHam (conformalCometric μ)) (φ s) := by
      simp only [posGrad, hHeq.fderiv_eq]
    rw [hpg, posGrad_conformal hμ] at hp
    simp only [conformalCometric, smul_apply, ContinuousLinearMap.id_apply] at hv
    refine ⟨?_, ?_⟩
    · have := hv.norm_sq
      convert this using 1
      rw [real_inner_smul_right]
    · have := hv.inner ℝ hp
      convert this using 1
      rw [neg_smul, neg_neg, real_inner_smul_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm, inner_gradient]
      ring
  -- `w := ⟨x, ξ⟩` vanishes at `t₀` (interior maximum of `f`)
  have hloc : IsLocalMax f t₀ := by
    filter_upwards [Icc_mem_nhds ht₀i.1 ht₀i.2] with s hs using hmax hs
  have hd₀ := (hderiv t₀ hz₀ (Ioo_subset_Icc_self ht₀i)).1
  have hw₀ : ⟪(φ t₀).1, (φ t₀).2⟫ = 0 := by
    have h0 := hloc.hasDerivAt_eq_zero hd₀
    have he := Real.exp_pos (-2 * μ (φ t₀).1)
    rcases mul_eq_zero.1 h0 with h | h
    · norm_num at h
    · exact (mul_eq_zero.1 h).resolve_left he.ne'
  -- on `[t₀, t₀ + ε/2]`, `w` increases strictly, so `f` increases strictly
  set δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδε : δ < ε := half_lt_self hε
  have hin : ∀ s ∈ Icc t₀ (t₀ + δ), r < ‖(φ s).1‖ ∧ s ∈ Ioo 0 T := fun s hs =>
    hεs (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hξ : ∀ s, (φ s).2 ≠ 0 := fun s h0 => by
    have := metricFlow_ham hG hR (y, θ) s
    rw [hH] at this
    change metricHam G (φ s) = 1 / 2 at this
    simp [metricHam, h0] at this
  have hwmono : StrictMonoOn (fun s => ⟪(φ s).1, (φ s).2⟫) (Icc t₀ (t₀ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => ?_) fun s hs => ?_
    · have h := hin s hs
      exact (hderiv s h.1 (Ioo_subset_Icc_self h.2)).2.continuousAt.continuousWithinAt
    · rw [interior_Icc] at hs
      have h := hin s ⟨hs.1.le, hs.2.le⟩
      rw [(hderiv s h.1 (Ioo_subset_Icc_self h.2)).2.deriv]
      have hR' := hball s (Ioo_subset_Icc_self h.2)
      have := hrad _ h.1 hR'
      have := Real.exp_pos (-2 * μ (φ s).1)
      have := pow_pos (norm_pos_iff.2 (hξ s)) 2
      positivity
  have hfmono : StrictMonoOn f (Icc t₀ (t₀ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => ?_) fun s hs => ?_
    · exact hfc.continuousAt.continuousWithinAt
    · rw [interior_Icc] at hs
      have h := hin s ⟨hs.1.le, hs.2.le⟩
      rw [(hderiv s h.1 (Ioo_subset_Icc_self h.2)).1.deriv]
      have hw : 0 < ⟪(φ s).1, (φ s).2⟫ := by
        have := hwmono ⟨le_rfl, by linarith⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
        simp only at this
        rwa [hw₀] at this
      have := Real.exp_pos (-2 * μ (φ s).1)
      positivity
  have hlt := hfmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : t₀ < t₀ + δ)
  have hmem := (hin (t₀ + δ) ⟨by linarith, le_rfl⟩).2
  have := hmax (Ioo_subset_Icc_self hmem)
  simp only [mem_ofPred_eq] at this
  linarith

end ConvexCrit

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
