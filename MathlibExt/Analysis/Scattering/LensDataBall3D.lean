/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFirstVariationBall3D
public import MathlibExt.Analysis.Scattering.NearHypSimple3D

/-!
# Lens data determine the boundary distances on a simple ball (LENS-RIGID-3D, rung L1)

For a smooth cometric `G = g⁻¹` on `ℝ^d` and the sphere `‖x‖ = ρ`, the **lens data** are the
scattering relation and the travel time: for a unit covector `θ` (`H(a, θ) = 1/2`) at a sphere point
`a` whose geodesic runs through the open ball and first returns to the sphere at time `T`, the
return point, the return covector, and `T` itself. `LensDataLE hG₁ hG₂ hR ρ` says that `G₁`
reproduces the lens data of `G₂`: each such `G₂`-geodesic is matched by the `G₁`-geodesic of the
same datum, which also stays in the open ball on `(0, T)` (so `T` is its travel time too) and
arrives at time `T` at the same point with the same covector. `SameLensData` is the symmetric
version. (On a strictly convex sphere, a geodesic that runs through the open ball starts strictly
inward, so this is the usual lens data on the inward unit sphere bundle. Because the metrics used
below agree on the sphere, covectors and vectors are identified the same way for both.)

## Main results
* `norm_lt_of_touchFree`: on a touch-free ball, a unit geodesic segment that lies in the closed
  ball avoids the sphere at interior times.
* `riemDist_eq_of_lensDataLE` (**rung L1**): if `G` and `G₀` are both simple on an open
  `U ⊇ closedBall 0 ρ`, the closed ball is geodesically convex for both, the sphere is touch-free
  for `G₀`, `G = G₀` on the sphere, and `G` reproduces the lens data of `G₀`, then
  `d_g = d_{g₀}` on the sphere (distances in the closed ball).

Only exit points and travel times of `G₀`-data are used (the return covector and the symmetric
half of `SameLensData` are not needed for this direction).

No novelty is claimed for the mathematics: for simple metrics lens data and boundary distances are
equivalent data (Michel 1981; Croke). This is the ball form used for the lens version of the
BR1-Curved local rigidity theorem (`LensRigidityHypBall3D`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensDataBall3D

open Real Metric Set Filter Function
open scoped _root_.Topology RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.NearHypSimple3D

variable {d : ℕ}

/-! ## Lens data on a sphere -/

section Lens

variable {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d} (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂)
  {R : ℝ} (hR : 0 < R)

/-- **`G₁` reproduces the lens data of `G₂` on the sphere `‖x‖ = ρ`.** For every sphere point
`a` and `G₂`-unit covector `θ` whose `G₂`-geodesic stays in the open ball on `(0, T)` and is back
on the sphere at time `T > 0` (so `T` is its travel time and its value at `T` the scattering
relation), the `G₁`-geodesic of `(a, θ)` also stays in the open ball on `(0, T)` and has the same
point and covector at time `T`. -/
def LensDataLE (ρ : ℝ) : Prop :=
  ∀ a θ : Ed d, ‖a‖ = ρ → metricHam G₂ (a, θ) = 1 / 2 → ∀ T : ℝ, 0 < T →
    (∀ t ∈ Ioo 0 T, ‖(metricFlow hG₂ hR t (a, θ)).1‖ < ρ) →
    ‖(metricFlow hG₂ hR T (a, θ)).1‖ = ρ →
    metricFlow hG₁ hR T (a, θ) = metricFlow hG₂ hR T (a, θ) ∧
      ∀ t ∈ Ioo 0 T, ‖(metricFlow hG₁ hR t (a, θ)).1‖ < ρ

/-- **Same lens data on the sphere `‖x‖ = ρ`**: each metric reproduces the lens data of the
other (same scattering relation and same travel times). -/
def SameLensData (ρ : ℝ) : Prop :=
  LensDataLE hG₁ hG₂ hR ρ ∧ LensDataLE hG₂ hG₁ hR ρ

/-- Every cometric has the lens data of itself. -/
theorem lensDataLE_refl (ρ : ℝ) : LensDataLE hG₁ hG₁ hR ρ :=
  fun _ _ _ _ _ _ hint _ => ⟨rfl, hint⟩

theorem sameLensData_refl (ρ : ℝ) : SameLensData hG₁ hG₁ hR ρ :=
  ⟨lensDataLE_refl hG₁ hR ρ, lensDataLE_refl hG₁ hR ρ⟩

end Lens

/-! ## Interior of a chord of a touch-free ball -/

section TouchFree

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **A chord of a touch-free ball is strictly inside at interior times.** A unit geodesic segment
on `[0, N]` lying in `closedBall 0 ρ` has `‖x(t)‖ < ρ` for `0 < t < N`: at an interior time on the
sphere, the geodesic would stay in the closed ball for all nearby times, which touch-freeness
forbids. -/
theorem norm_lt_of_touchFree {ρ : ℝ} (hρ : 0 < ρ)
    (htf : IsMetricTouchFree hG hR (ball (0 : Ed d) ρ)) {q : Phase d}
    (hq : metricHam G q = 1 / 2) {N : ℝ}
    (hin : ∀ t ∈ Icc 0 N, ‖(metricFlow hG hR t q).1‖ ≤ ρ) :
    ∀ t ∈ Ioo 0 N, ‖(metricFlow hG hR t q).1‖ < ρ := by
  intro t ht
  by_contra hlt
  have heq : ‖(metricFlow hG hR t q).1‖ = ρ :=
    le_antisymm (hin t (Ioo_subset_Icc_self ht)) (not_lt.1 hlt)
  apply htf (metricFlow hG hR t q) (by rw [metricFlow_ham, hq])
  · rw [frontier_ball (0 : Ed d) hρ.ne', mem_sphere_zero_iff_norm]; exact heq
  · rw [closure_ball (0 : Ed d) hρ.ne']
    filter_upwards [Ioo_mem_nhds (show -t < 0 by linarith [ht.1])
      (show 0 < N - t by linarith [ht.2])] with s hs
    rw [← metricFlow_add, mem_closedBall_zero_iff]
    exact hin _ ⟨by linarith [hs.1], by linarith [hs.2]⟩

end TouchFree

/-! ## L1: lens data give the boundary distances -/

section Distance

variable {G G₀ : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (hG₀ : IsCometric G₀)
  {R : ℝ} (hR : 0 < R)

/-- The distance from a point of the closed ball to itself is `0` (constant curve). -/
lemma riemDist_self_closedBall {ρ : ℝ} {p : Ed d} (hp : p ∈ closedBall (0 : Ed d) ρ)
    (g : AnisoMatR d) : riemDist (closedBall (0 : Ed d) ρ) g p p = 0 := by
  have hadm : AdmissibleCurve (closedBall (0 : Ed d) ρ) p p (fun _ => p) :=
    ⟨rfl, rfl, fun _ _ => hp, contDiff_const⟩
  refine le_antisymm ?_ (MetricBoundaryDetermination3D.riemDist_nonneg g ⟨fun _ => p, hadm⟩)
  simpa [riemCurveLen, riemSpeed] using
    riemDist_le_riemCurveLen (Ω := closedBall (0 : Ed d) ρ) (g := g) hadm

/-- **Lens data determine the boundary distances (rung L1).** Let `G` and `G₀` be simple on an
open `U ⊇ closedBall 0 ρ`, with `closedBall 0 ρ` geodesically convex for both and the sphere
touch-free for `G₀`. If `G = G₀` on the sphere and `G` reproduces the lens data of `G₀`, then
`d_g(p, p') = d_{g₀}(p, p')` for all `p, p'` on the sphere (distances in the closed ball).

Route: the `g₀`-chord from `p'` to `p` has length `d_{g₀}(p, p')` (calibration), lies strictly
inside the ball at interior times (touch-free), so by the lens data the `g`-geodesic of the same
datum reaches `p` at the same time through the open ball; it is then the `g`-polar chord, whose
length is `d_g(p, p')` by the same calibration for `g`. -/
theorem riemDist_eq_of_lensDataLE {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    (hU₀ : IsMetricSimpleOn hG₀ hR U) {ρ : ℝ} (hρ : 0 < ρ) (hBU : closedBall (0 : Ed d) ρ ⊆ U)
    (hconv : IsMetricBallConvex hG hR ρ) (hconv₀ : IsMetricBallConvex hG₀ hR ρ)
    (htf₀ : IsMetricTouchFree hG₀ hR (ball (0 : Ed d) ρ))
    (hGs : ∀ z : Ed d, ‖z‖ = ρ → G z = G₀ z) {g g₀ : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hg₀ : ∀ x v, (g₀ x).mulVec (G₀ x v).ofLp = v.ofLp)
    (hlens : LensDataLE hG hG₀ hR ρ) {p p' : Ed d} (hp : ‖p‖ = ρ) (hp' : ‖p'‖ = ρ) :
    riemDist (closedBall (0 : Ed d) ρ) g p p' = riemDist (closedBall (0 : Ed d) ρ) g₀ p p' := by
  have hpB : p ∈ closedBall (0 : Ed d) ρ := mem_closedBall_zero_iff.2 hp.le
  have hp'B : p' ∈ closedBall (0 : Ed d) ρ := mem_closedBall_zero_iff.2 hp'.le
  rcases eq_or_ne p p' with rfl | hne
  · rw [riemDist_self_closedBall hpB, riemDist_self_closedBall hpB]
  -- the `g₀`-chord from `p'` to `p`
  obtain ⟨ζ, hζ, hζe⟩ := (hU₀.bijOn p' (hBU hp'B)).surjOn ⟨hBU hpB, hne⟩
  set N := metricNorm G₀ p' ζ with hNdef
  set θ := metricDir G₀ p' ζ with hθdef
  have hN : 0 < N := metricNorm_pos hG₀ hζ.1
  have hθ₀ : metricHam G₀ (p', θ) = 1 / 2 := metricHam_metricDir hG₀ hζ.1
  have hend₀ : (metricFlow hG₀ hR N (p', θ)).1 = p := hζe
  have hball₀ := metricPolarDomain_ball hG₀ hR hU₀ (hBU hp'B) hζ
  have hin₀ := hconv₀ p' θ hθ₀ N hN.le hball₀ hp'B (by rw [hend₀]; exact hpB)
  have hint₀ : ∀ t ∈ Ioo 0 N, ‖(metricFlow hG₀ hR t (p', θ)).1‖ < ρ :=
    norm_lt_of_touchFree hG₀ hR hρ htf₀ hθ₀ fun t ht => mem_closedBall_zero_iff.1 (hin₀ t ht)
  -- the lens data
  obtain ⟨hflow, hint⟩ := hlens p' θ hp' hθ₀ N hN hint₀ (by rw [hend₀]; exact hp)
  -- the same datum is the `g`-polar chord from `p'` to `p`
  have hθ : metricHam G (p', θ) = 1 / 2 := (metricHam_congr_base (hGs p' hp')).trans hθ₀
  have hθ0 : θ ≠ 0 := by
    intro h; rw [h] at hθ; simp [metricHam] at hθ
  have hNG : metricNorm G p' (N • θ) = N := by
    rw [metricNorm_smul _ _ hN.le, metricNorm_eq_one hθ, mul_one]
  have hDG : metricDir G p' (N • θ) = θ := by
    rw [metricDir_smul hG _ _ hN, metricDir_eq_self hθ]
  have hendG : metricExp hG hR p' (N • θ) = p := by
    rw [metricExp, hNG, hDG, hflow, hend₀]
  have hξ : N • θ ∈ metricPolarDomain hG hR p' U := by
    refine ⟨smul_ne_zero hN.ne' hθ0, fun s hs => ?_⟩
    rw [metricExp_smul hG hR _ _ hs.1, hNG, hDG]
    rcases hs.2.lt_or_eq with hs1 | hs1
    · apply hBU
      rw [mem_closedBall_zero_iff]
      exact (hint _ ⟨mul_pos hs.1 hN, by nlinarith [hs.1]⟩).le
    · rw [hs1, one_mul, hflow, hend₀]; exact hBU hpB
  calc riemDist (closedBall (0 : Ed d) ρ) g p p' = metricPolarCalib hG hR U p' p :=
        riemDist_eq_metricPolarCalib_ball hG hR hU hBU hconv hg hpB hp'B hne
    _ = N := by
        rw [← hendG, metricPolarCalib_metricExp hG hR hU (hBU hp'B) hξ, hNG]
    _ = metricPolarCalib hG₀ hR U p' p := by
        rw [← hζe, metricPolarCalib_metricExp hG₀ hR hU₀ (hBU hp'B) hζ]
    _ = riemDist (closedBall (0 : Ed d) ρ) g₀ p p' :=
        (riemDist_eq_metricPolarCalib_ball hG₀ hR hU₀ hBU hconv₀ hg₀ hpB hp'B hne).symm

/-- **Same lens data give the same boundary distances** (rung L1, symmetric form). -/
theorem riemDist_eq_of_sameLensData {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    (hU₀ : IsMetricSimpleOn hG₀ hR U) {ρ : ℝ} (hρ : 0 < ρ) (hBU : closedBall (0 : Ed d) ρ ⊆ U)
    (hconv : IsMetricBallConvex hG hR ρ) (hconv₀ : IsMetricBallConvex hG₀ hR ρ)
    (htf₀ : IsMetricTouchFree hG₀ hR (ball (0 : Ed d) ρ))
    (hGs : ∀ z : Ed d, ‖z‖ = ρ → G z = G₀ z) {g g₀ : AnisoMatR d}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hg₀ : ∀ x v, (g₀ x).mulVec (G₀ x v).ofLp = v.ofLp)
    (hlens : SameLensData hG hG₀ hR ρ) {p p' : Ed d} (hp : ‖p‖ = ρ) (hp' : ‖p'‖ = ρ) :
    riemDist (closedBall (0 : Ed d) ρ) g p p' = riemDist (closedBall (0 : Ed d) ρ) g₀ p p' :=
  riemDist_eq_of_lensDataLE hG hG₀ hR hU hU₀ hρ hBU hconv hconv₀ htf₀ hGs hg hg₀ hlens.1 hp hp'

end Distance

/-! ## The converse: boundary distances give the lens data (conformal near the sphere) -/

section Converse

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)
  {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)

include hμ in
/-- Derivatives of `‖x‖²` and of `⟨x, ξ⟩` along a unit geodesic, where `G` is conformal
`e^{-2μ} I` near the current point. -/
theorem hasDerivAt_normSq_inner_conformal {r : ℝ}
    (hGμ : ∀ z : Ed d, r < ‖z‖ → G z = conformalCometric μ z) {q : Phase d}
    (hq : metricHam G q = 1 / 2) {s : ℝ} (hs : r < ‖(metricFlow hG hR s q).1‖)
    (hsR : ‖(metricFlow hG hR s q).1‖ ≤ R) :
    HasDerivAt (fun s => ‖(metricFlow hG hR s q).1‖ ^ 2)
      (2 * (Real.exp (-2 * μ (metricFlow hG hR s q).1) *
        ⟪(metricFlow hG hR s q).1, (metricFlow hG hR s q).2⟫)) s ∧
    HasDerivAt (fun s => ⟪(metricFlow hG hR s q).1, (metricFlow hG hR s q).2⟫)
      (Real.exp (-2 * μ (metricFlow hG hR s q).1) * ‖(metricFlow hG hR s q).2‖ ^ 2 *
        (1 + fderiv ℝ μ (metricFlow hG hR s q).1 (metricFlow hG hR s q).1)) s := by
  set φ := fun s => metricFlow hG hR s q with hφ
  have hband : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hq]; norm_num
  have hopen : IsOpen {z : Ed d | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hv := metricFlow_velocity hG hR hband (t := s) hsR
  have hp := metricFlow_momentum hG hR hband (t := s) hsR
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

lemma metricFlow_snd_ne_zero {q : Phase d} (hq : metricHam G q = 1 / 2) (s : ℝ) :
    (metricFlow hG hR s q).2 ≠ 0 := fun h0 => by
  have := metricFlow_ham hG hR q s
  rw [hq] at this
  simp [metricHam, h0] at this

include hμ in
/-- **A geodesic through the open ball leaves strictly outward.** If `G` is conformal
`e^{-2μ} I` on `{‖z‖ > r}` with `1 + Dμ(z) z > 0` there, `r < ρ < R`, and a unit geodesic is
strictly inside `ball 0 ρ` on `(0, T)` and on the sphere at time `T > 0`, then
`⟨x(T), G ξ(T)⟩ > 0`. -/
theorem inner_pos_of_exit {r ρ : ℝ} (hrρ : r < ρ) (hρR : ρ < R)
    (hGμ : ∀ z : Ed d, r < ‖z‖ → G z = conformalCometric μ z)
    (hrad : ∀ z : Ed d, r < ‖z‖ → ‖z‖ ≤ R → 0 < 1 + fderiv ℝ μ z z) {q : Phase d}
    (hq : metricHam G q = 1 / 2) {T : ℝ} (hT : 0 < T)
    (hint : ∀ t ∈ Ioo 0 T, ‖(metricFlow hG hR t q).1‖ < ρ)
    (hend : ‖(metricFlow hG hR T q).1‖ = ρ) :
    0 < ⟪(metricFlow hG hR T q).1,
      G (metricFlow hG hR T q).1 (metricFlow hG hR T q).2⟫ := by
  set φ := fun s => metricFlow hG hR s q with hφ
  set f := fun s => ‖(φ s).1‖ ^ 2 with hf
  set w := fun s => ⟪(φ s).1, (φ s).2⟫ with hw
  have hcontφ : Continuous fun s => (φ s).1 :=
    (contDiff_metricFlow_fst hG hR 0).continuous.comp (continuous_const.prodMk continuous_id)
  have hfc : Continuous f := (continuous_norm.comp hcontφ).pow 2
  have hopen : IsOpen {z : Ed d | r < ‖z‖ ∧ ‖z‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hzT : (φ T).1 ∈ {z : Ed d | r < ‖z‖ ∧ ‖z‖ < R} := ⟨by rw [hend]; exact hrρ, by
    change ‖(metricFlow hG hR T q).1‖ < R; rw [hend]; exact hρR⟩
  have hev : ∀ᶠ s in 𝓝 T, (r < ‖(φ s).1‖ ∧ ‖(φ s).1‖ < R) ∧ s ∈ Ioi 0 :=
    (hcontφ.continuousAt.eventually (hopen.mem_nhds hzT)).and (Ioi_mem_nhds hT)
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min (ε / 2) (T / 2) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hT)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδT : δ < T := (min_le_right _ _).trans_lt (half_lt_self hT)
  have hin : ∀ s ∈ Icc (T - δ) T, r < ‖(φ s).1‖ ∧ ‖(φ s).1‖ < R := fun s hs =>
    (hεs (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])).1
  have hderiv : ∀ s ∈ Icc (T - δ) T, HasDerivAt f (2 * (Real.exp (-2 * μ (φ s).1) * w s)) s ∧
      HasDerivAt w (Real.exp (-2 * μ (φ s).1) * ‖(φ s).2‖ ^ 2 *
        (1 + fderiv ℝ μ (φ s).1 (φ s).1)) s := fun s hs =>
    hasDerivAt_normSq_inner_conformal hG hR hμ hGμ hq (hin s hs).1 (hin s hs).2.le
  have hwmono : StrictMonoOn w (Icc (T - δ) T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => ?_) fun s hs => ?_
    · exact (hderiv s hs).2.continuousAt.continuousWithinAt
    · rw [interior_Icc] at hs
      have hs' : s ∈ Icc (T - δ) T := ⟨hs.1.le, hs.2.le⟩
      rw [(hderiv s hs').2.deriv]
      have := hrad _ (hin s hs').1 (hin s hs').2.le
      have := Real.exp_pos (-2 * μ (φ s).1)
      have := pow_pos (norm_pos_iff.2 (metricFlow_snd_ne_zero hG hR hq s)) 2
      positivity
  have hwT : 0 < w T := by
    by_contra hle
    push Not at hle
    have hfanti : StrictAntiOn f (Icc (T - δ) T) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun s hs => ?_) fun s hs => ?_
      · exact hfc.continuousAt.continuousWithinAt
      · rw [interior_Icc] at hs
        have hs' : s ∈ Icc (T - δ) T := ⟨hs.1.le, hs.2.le⟩
        rw [(hderiv s hs').1.deriv]
        have hws : w s < 0 :=
          (hwmono hs' ⟨by linarith, le_rfl⟩ hs.2).trans_le hle
        have := Real.exp_pos (-2 * μ (φ s).1)
        nlinarith
    have hlt := hfanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : T - δ < T)
    have hfT : f T = ρ ^ 2 := by simp only [hf, hφ]; rw [hend]
    have hfδ : f (T - δ) < ρ ^ 2 := by
      have h := hint (T - δ) ⟨by linarith, by linarith⟩
      have h0 : 0 ≤ ‖(φ (T - δ)).1‖ := norm_nonneg _
      change ‖(φ (T - δ)).1‖ ^ 2 < ρ ^ 2
      nlinarith
    linarith
  rw [hGμ _ (hin T ⟨by linarith, le_rfl⟩).1]
  simp only [conformalCometric, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right]
  exact mul_pos (Real.exp_pos _) hwT

include hμ in
/-- **A geodesic through the open ball starts strictly inward** (same setting): if it is on the
sphere at time `0` and strictly inside on `(0, T)`, then `⟨x(0), G ξ(0)⟩ < 0`. -/
theorem inner_neg_of_entry {r ρ : ℝ} (hrρ : r < ρ) (hρR : ρ < R)
    (hGμ : ∀ z : Ed d, r < ‖z‖ → G z = conformalCometric μ z)
    (hrad : ∀ z : Ed d, r < ‖z‖ → ‖z‖ ≤ R → 0 < 1 + fderiv ℝ μ z z) {q : Phase d}
    (hq : metricHam G q = 1 / 2) (hq1 : ‖q.1‖ = ρ) {T : ℝ} (hT : 0 < T)
    (hint : ∀ t ∈ Ioo 0 T, ‖(metricFlow hG hR t q).1‖ < ρ) :
    ⟪q.1, G q.1 q.2⟫ < 0 := by
  set φ := fun s => metricFlow hG hR s q with hφ
  set f := fun s => ‖(φ s).1‖ ^ 2 with hf
  set w := fun s => ⟪(φ s).1, (φ s).2⟫ with hw
  have h0 : φ 0 = q := metricFlow_zero hG hR q
  have hcontφ : Continuous fun s => (φ s).1 :=
    (contDiff_metricFlow_fst hG hR 0).continuous.comp (continuous_const.prodMk continuous_id)
  have hfc : Continuous f := (continuous_norm.comp hcontφ).pow 2
  have hopen : IsOpen {z : Ed d | r < ‖z‖ ∧ ‖z‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hz0 : (φ 0).1 ∈ {z : Ed d | r < ‖z‖ ∧ ‖z‖ < R} := by
    rw [h0]; exact ⟨by rw [hq1]; exact hrρ, by rw [hq1]; exact hρR⟩
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), r < ‖(φ s).1‖ ∧ ‖(φ s).1‖ < R :=
    hcontφ.continuousAt.eventually (hopen.mem_nhds hz0)
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min (ε / 2) (T / 2) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hT)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδT : δ < T := (min_le_right _ _).trans_lt (half_lt_self hT)
  have hin : ∀ s ∈ Icc 0 δ, r < ‖(φ s).1‖ ∧ ‖(φ s).1‖ < R := fun s hs =>
    hεs (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hderiv : ∀ s ∈ Icc 0 δ, HasDerivAt f (2 * (Real.exp (-2 * μ (φ s).1) * w s)) s ∧
      HasDerivAt w (Real.exp (-2 * μ (φ s).1) * ‖(φ s).2‖ ^ 2 *
        (1 + fderiv ℝ μ (φ s).1 (φ s).1)) s := fun s hs =>
    hasDerivAt_normSq_inner_conformal hG hR hμ hGμ hq (hin s hs).1 (hin s hs).2.le
  have hwmono : StrictMonoOn w (Icc 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => ?_) fun s hs => ?_
    · exact (hderiv s hs).2.continuousAt.continuousWithinAt
    · rw [interior_Icc] at hs
      have hs' : s ∈ Icc 0 δ := ⟨hs.1.le, hs.2.le⟩
      rw [(hderiv s hs').2.deriv]
      have := hrad _ (hin s hs').1 (hin s hs').2.le
      have := Real.exp_pos (-2 * μ (φ s).1)
      have := pow_pos (norm_pos_iff.2 (metricFlow_snd_ne_zero hG hR hq s)) 2
      positivity
  have hw0 : w 0 < 0 := by
    by_contra hle
    push Not at hle
    have hfmono : StrictMonoOn f (Icc 0 δ) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => ?_) fun s hs => ?_
      · exact hfc.continuousAt.continuousWithinAt
      · rw [interior_Icc] at hs
        have hs' : s ∈ Icc 0 δ := ⟨hs.1.le, hs.2.le⟩
        rw [(hderiv s hs').1.deriv]
        have hws : 0 < w s :=
          hle.trans_lt (hwmono ⟨le_rfl, hδ.le⟩ hs' hs.1)
        have := Real.exp_pos (-2 * μ (φ s).1)
        positivity
    have hlt := hfmono ⟨le_rfl, hδ.le⟩ ⟨hδ.le, le_rfl⟩ hδ
    have hf0 : f 0 = ρ ^ 2 := by simp only [hf]; rw [h0, hq1]
    have hfδ : f δ < ρ ^ 2 := by
      have h := hint δ ⟨hδ, hδT⟩
      have h0' : 0 ≤ ‖(φ δ).1‖ := norm_nonneg _
      change ‖(φ δ).1‖ ^ 2 < ρ ^ 2
      nlinarith
    linarith
  have hq0 : r < ‖q.1‖ := by rw [hq1]; exact hrρ
  rw [hGμ _ hq0]
  simp only [conformalCometric, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right]
  have hw0' : ⟪q.1, q.2⟫ < 0 := by simpa [hw, h0] using hw0
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) hw0'

end Converse

section ConverseLens

variable {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d} (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂)
  {R : ℝ} (hR : 0 < R) {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)

include hμ in
/-- **Boundary distances give the lens data (converse of L1).** Let `G₁, G₂` be simple on an
open `U ⊇ closedBall 0 ρ`, the closed ball geodesically convex for both and the sphere touch-free
for `G₁`, both equal to the conformal `e^{-2μ} I` on `{‖z‖ > r}`, `0 ≤ r < ρ`, with
`1 + Dμ(z) z > 0` there. If `d_{g₁} = d_{g₂}` on the sphere, then `G₁` reproduces the lens data
of `G₂`. (Route: a `G₂`-geodesic through the ball enters strictly inward and exits strictly
outward (`inner_neg_of_entry`, `inner_pos_of_exit`), so the sphere lens agreement of rung R5a,
`metricFlow_eq_of_boundaryDist_eq`, applies; the `G₁`-geodesic is then the `G₁`-polar chord, which
is inside the ball by convexity and touch-freeness.) -/
theorem lensDataLE_of_riemDist_eq {U : Set (Ed d)} (hU₁ : IsMetricSimpleOn hG₁ hR U)
    (hU₂ : IsMetricSimpleOn hG₂ hR U) {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ)
    (hBU : closedBall (0 : Ed d) ρ ⊆ U)
    (hconv₁ : IsMetricBallConvex hG₁ hR ρ) (hconv₂ : IsMetricBallConvex hG₂ hR ρ)
    (htf₁ : IsMetricTouchFree hG₁ hR (ball (0 : Ed d) ρ))
    (hG₁μ : ∀ z : Ed d, r < ‖z‖ → G₁ z = conformalCometric μ z)
    (hG₂μ : ∀ z : Ed d, r < ‖z‖ → G₂ z = conformalCometric μ z)
    (hrad : ∀ z : Ed d, r < ‖z‖ → ‖z‖ ≤ R → 0 < 1 + fderiv ℝ μ z z) {g₁ g₂ : AnisoMatR d}
    (hg₁ : ∀ x v, (g₁ x).mulVec (G₁ x v).ofLp = v.ofLp)
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp)
    (hdist : ∀ p : Ed d, ‖p‖ = ρ → ∀ p' : Ed d, ‖p'‖ = ρ →
      riemDist (closedBall (0 : Ed d) ρ) g₁ p p' = riemDist (closedBall (0 : Ed d) ρ) g₂ p p') :
    LensDataLE hG₁ hG₂ hR ρ := by
  intro a θ ha hθ T hT hint hend
  have hρ : 0 < ρ := lt_of_le_of_lt hr hrρ
  have haB : a ∈ closedBall (0 : Ed d) ρ := mem_closedBall_zero_iff.2 ha.le
  have haU : a ∈ U := hBU haB
  have hρR : ρ < R := by
    rw [← ha]; exact norm_lt_of_mem_open_subset hR hU₁.isOpen hU₁.subset_ball haU
  set a' := (metricFlow hG₂ hR T (a, θ)).1 with ha'def
  set θ' := (metricFlow hG₂ hR T (a, θ)).2 with hθ'def
  have ha'B : a' ∈ closedBall (0 : Ed d) ρ := mem_closedBall_zero_iff.2 hend.le
  have hθ0 : θ ≠ 0 := by rintro rfl; simp [metricHam] at hθ
  have hN2 : metricNorm G₂ a (T • θ) = T := by
    rw [metricNorm_smul _ _ hT.le, metricNorm_eq_one hθ, mul_one]
  have hD2 : metricDir G₂ a (T • θ) = θ := by
    rw [metricDir_smul hG₂ _ _ hT, metricDir_eq_self hθ]
  have hin₂ : ∀ t ∈ Ioc 0 T, (metricFlow hG₂ hR t (a, θ)).1 ∈ U := fun t ht => by
    rcases ht.2.lt_or_eq with h | h
    · exact hBU (mem_closedBall_zero_iff.2 (hint t ⟨ht.1, h⟩).le)
    · rw [h]; exact hBU ha'B
  have hζ₂ : T • θ ∈ metricPolarDomain hG₂ hR a U := by
    refine ⟨smul_ne_zero hT.ne' hθ0, fun s hs => ?_⟩
    rw [metricExp_smul hG₂ hR _ _ hs.1, hN2, hD2]
    exact hin₂ _ ⟨mul_pos hs.1 hT, by nlinarith [hs.2]⟩
  have he₂ : metricExp hG₂ hR a (T • θ) = a' := by rw [metricExp, hN2, hD2]
  have hne : a' ≠ a := by
    have h := ((hU₂.bijOn a haU).mapsTo hζ₂).2
    rw [he₂] at h; exact h
  have hstart : ⟪a, G₂ a θ⟫ < 0 :=
    inner_neg_of_entry hG₂ hR hμ hrρ hρR hG₂μ hrad (q := (a, θ)) hθ ha hT hint
  have hout : 0 < ⟪a', G₂ a' θ'⟫ :=
    inner_pos_of_exit hG₂ hR hμ hrρ hρR hG₂μ hrad hθ hT hint hend
  have hGs : ∀ z : Ed d, ‖z‖ = ρ → G₁ z = G₂ z := fun z hz => by
    rw [hG₁μ z (by rw [hz]; exact hrρ), hG₂μ z (by rw [hz]; exact hrρ)]
  have hfv₁ := hasSphereFirstVariation_of_simple hG₁ hR hU₁ hBU hconv₁ hg₁
  have hfv₂ := hasSphereFirstVariation_of_simple hG₂ hR hU₂ hBU hconv₂ hg₂
  have hflow := metricFlow_eq_of_boundaryDist_eq hG₁ hG₂ hR hU₁ hfv₁ hfv₂ hGs hdist ha haU hθ hT
    hin₂ hend hne hstart hout
  refine ⟨hflow, ?_⟩
  -- the `G₁`-geodesic of `(a, θ)` is the `G₁`-polar chord from `a` to `a'`
  obtain ⟨ζ₁, hζ₁, he₁⟩ := (hU₁.bijOn a haU).surjOn ⟨hBU ha'B, hne⟩
  have hout₂ : 0 < ⟪a', G₂ a' (metricEndCovector hG₂ hR a (T • θ))⟫ := by
    rw [metricEndCovector, hN2, hD2]; exact hout
  obtain ⟨hend₁, hN₁⟩ := endCovector_eq_of_boundaryDist_eq hG₁ hG₂ hR hfv₁ hfv₂ hGs hdist hend ha
    hne hζ₁ he₁ hζ₂ he₂ hout₂
  rw [hN2] at hN₁
  set θ₁ := metricDir G₁ a ζ₁ with hθ₁def
  have hθ₁ : metricHam G₁ (a, θ₁) = 1 / 2 := metricHam_metricDir hG₁ hζ₁.1
  have hflow₁ : metricFlow hG₁ hR T (a, θ₁) = metricFlow hG₂ hR T (a, θ) := by
    ext1
    · change (metricFlow hG₁ hR T (a, θ₁)).1 = a'
      rw [← hN₁]; exact he₁
    · change (metricFlow hG₁ hR T (a, θ₁)).2 = θ'
      have h2 : metricEndCovector hG₂ hR a (T • θ) = θ' := by
        rw [metricEndCovector, hN2, hD2]
      rw [← hN₁]; exact hend₁.trans h2
  have hθθ₁ : (a, θ) = (a, θ₁) := by
    have h1 := metricFlow_add hG₁ hR (-T) T (a, θ)
    have h2 := metricFlow_add hG₁ hR (-T) T (a, θ₁)
    rw [neg_add_cancel, metricFlow_zero] at h1 h2
    rw [h1, h2, hflow, hflow₁]
  rw [hθθ₁]
  have hball := metricPolarDomain_ball hG₁ hR hU₁ haU hζ₁
  rw [hN₁] at hball
  have hcl := hconv₁ a θ₁ hθ₁ T hT.le hball haB (by rw [hflow₁]; exact ha'B)
  exact norm_lt_of_touchFree hG₁ hR hρ htf₁ hθ₁ fun t ht =>
    mem_closedBall_zero_iff.1 (hcl t ht)

end ConverseLens

end MathlibExt.Analysis.Scattering.LensDataBall3D
