/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensDataBall3D
public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBallFinal3D

/-!
# Local lens rigidity of a small hyperbolic ball (LENS-RIGID-3D, rung L2)

The lens form of `LocalBoundaryRigidityHypBallFinal3D.local_boundary_rigidity_hyperbolic_ball_final`
(BR1-Curved): "same boundary distances" is replaced by "same lens data" (`SameLensData`: same
scattering relation and same travel times on the sphere `‖x‖ = ρ`).

## The statement, in words
Let `g₀ = e^{2μ} δ` be the hyperbolic metric of `HyperbolicBackground3D` (the upper half-space
model of `H³` shifted by `e₀` near the domain), `0 < r < ρ ≤ 1/4`, and `R ≥ 2` the cut-off radius
of the geodesic flow. There is `δ > 0` such that: if `g` is a smooth Riemannian metric on `ℝ³`
with inverse `G = g⁻¹`, `g = g₀` outside `closedBall 0 r`, `G` is `δ`-close to `G₀ = g₀⁻¹`
together with its derivatives of order `≤ 18`, and `g` and `g₀` have the same lens data on the
sphere `‖x‖ = ρ`, then `Φ^* g = g₀` for a diffeomorphism `Φ` of `ℝ³` that is the identity off
`closedBall 0 r`. The hypotheses are met by metrics `g ≠ g₀`, for every such `δ`
(`local_lens_rigidity_hyperbolic_ball_nonvacuous`).

## Main results
* `riemDist_eq_of_sameLensData_hyp` (L1 applied): near-hyperbolic metrics that are simple on
  `ball 0 ρ'` and have the lens data of `g₀` have its boundary distances.
* `sameLensData_of_riemDist_eq_hyp` (the converse, for the witness).
* `local_lens_rigidity_hyperbolic_ball`: the capstone, no named hypothesis.
* `local_lens_rigidity_hyperbolic_ball_nonvacuous`: some `g ≠ g₀` meets every hypothesis.

On paper: lens data and boundary distances are equivalent for simple metrics (Michel 1981,
Croke), and local boundary rigidity near the hyperbolic metric is Burago–Ivanov (2013) /
Stefanov–Uhlmann (2005). No novelty is claimed for the mathematics.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensRigidityHypBall3D

open Real Metric Set Filter
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D
open MathlibExt.Analysis.Scattering.NearHypSimple3D
open MathlibExt.Analysis.Scattering.LensDataBall3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D (heightCometric isCometric_height
  isMetricSimpleOn_hyp_ball isMetricBallConvex_hyp_of_eqOn)

local notation "E3" => Ed 3

/-- The background cometric `G₀ = g₀⁻¹` and its cometric proof. -/
local notation "G₀" => heightCometric hypProfile
local notation "hG₀" => isCometric_height contDiff_hypProfile

section Hyp

variable {R : ℝ} (hR : 0 < R)

lemma mem_frontier_ball_iff {ρ : ℝ} (hρ : 0 < ρ) {p : E3} :
    p ∈ frontier (ball (0 : E3) ρ) ↔ ‖p‖ = ρ := by
  rw [frontier_ball 0 hρ.ne', mem_sphere_zero_iff_norm]

/-- **L1 on the hyperbolic ball.** Let `0 < r < ρ < ρ' < 1/2`, `ρ' < R`, `G = G₀` off
`closedBall 0 r` and `G` simple on `ball 0 ρ'` (the bundle `SimpleBallHyps`). If `G` has the lens
data of `G₀` on the sphere `‖x‖ = ρ`, then `g` has the boundary distances of `g₀` there, in the
form of the BR1-Curved capstone. -/
theorem riemDist_eq_of_sameLensData_hyp {r ρ ρ' : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρρ' : ρ < ρ')
    (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' < R) {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G)
    (hS : SimpleBallHyps hG hR r ρ') (hGK : ∀ z ∉ closedBall (0 : E3) r, G z = G₀ z)
    {g : AnisoMatR 3} (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hlens : SameLensData hG hG₀ hR ρ) :
    ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      riemDist (closure (ball (0 : E3) ρ)) g p p' =
        riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p' := by
  have hρ : 0 < ρ := hr.trans hrρ
  have hrρ' : r < ρ' := hrρ.trans hρρ'
  have hGK' : ∀ z : E3, r < ‖z‖ → G z = G₀ z := fun z hz =>
    hGK z (by rw [mem_closedBall_zero_iff, not_le]; exact hz)
  have htf₀ : IsMetricTouchFree hG₀ hR (ball (0 : E3) ρ) :=
    (simpleBallHyps_hyp hR hr hrρ' hρ'2 hρ'R).touchFree ρ hrρ hρρ'.le
  intro p hp p' hp'
  rw [closure_ball 0 hρ.ne']
  exact riemDist_eq_of_sameLensData hG hG₀ hR hS.simple
    (isMetricSimpleOn_hyp_ball hR (hρ.trans hρρ') hρ'2 hρ'R.le) hρ (closedBall_subset_ball hρρ')
    (isMetricBallConvex_hyp_of_eqOn hG hR hrρ.le hGK')
    (isMetricBallConvex_hyp_of_eqOn hG₀ hR (r := 0) hρ.le fun _ _ => rfl) htf₀
    (fun z hz => hGK' z (by rw [hz]; exact hrρ)) hg
    (fun x v => CurvedTomographyVolumeRigidity3D.expConformalMetric_mulVec_conformalCometric
      hypMu x v) hlens ((mem_frontier_ball_iff hρ).1 hp) ((mem_frontier_ball_iff hρ).1 hp')

/-- **The converse on the hyperbolic ball** (used for the witness): same setting, equal boundary
distances give the same lens data. -/
theorem sameLensData_of_riemDist_eq_hyp {r ρ ρ' : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρρ' : ρ < ρ')
    (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' < R) {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G)
    (hS : SimpleBallHyps hG hR r ρ') (hGK : ∀ z ∉ closedBall (0 : E3) r, G z = G₀ z)
    {g : AnisoMatR 3} (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hdist : ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      riemDist (closure (ball (0 : E3) ρ)) g p p' =
        riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p') :
    SameLensData hG hG₀ hR ρ := by
  have hρ : 0 < ρ := hr.trans hrρ
  have hrρ' : r < ρ' := hrρ.trans hρρ'
  have hGK' : ∀ z : E3, r < ‖z‖ → G z = conformalCometric hypMu z := fun z hz =>
    hGK z (by rw [mem_closedBall_zero_iff, not_le]; exact hz)
  have hdist' : ∀ p : E3, ‖p‖ = ρ → ∀ p' : E3, ‖p'‖ = ρ →
      riemDist (closedBall (0 : E3) ρ) g p p' =
        riemDist (closedBall (0 : E3) ρ) (expConformalMetric hypMu) p p' := by
    intro p hp p' hp'
    have h := hdist p ((mem_frontier_ball_iff hρ).2 hp) p' ((mem_frontier_ball_iff hρ).2 hp')
    rwa [closure_ball 0 hρ.ne'] at h
  have hU₀ := isMetricSimpleOn_hyp_ball hR (hρ.trans hρρ') hρ'2 hρ'R.le
  have hBU := closedBall_subset_ball (x := (0 : E3)) hρρ'
  have hconv := isMetricBallConvex_hyp_of_eqOn hG hR hrρ.le hGK'
  have hconv₀ := isMetricBallConvex_hyp_of_eqOn hG₀ hR (r := 0) hρ.le fun _ _ => rfl
  have htf₀ : IsMetricTouchFree hG₀ hR (ball (0 : E3) ρ) :=
    (simpleBallHyps_hyp hR hr hrρ' hρ'2 hρ'R).touchFree ρ hrρ hρρ'.le
  have htf := hS.touchFree ρ hrρ hρρ'.le
  have hg₀ : ∀ x v, (expConformalMetric hypMu x).mulVec (G₀ x v).ofLp = v.ofLp :=
    fun x v => CurvedTomographyVolumeRigidity3D.expConformalMetric_mulVec_conformalCometric
      hypMu x v
  have hrad : ∀ z : E3, r < ‖z‖ → ‖z‖ ≤ R → 0 < 1 + fderiv ℝ hypMu z z :=
    fun z _ _ => one_add_fderiv_hypMu_pos z
  exact ⟨lensDataLE_of_riemDist_eq hG hG₀ hR contDiff_hypMu hS.simple hU₀ hr.le hrρ hBU hconv
      hconv₀ htf hGK' (fun _ _ => rfl) hrad hg hg₀ hdist',
    lensDataLE_of_riemDist_eq hG₀ hG hR contDiff_hypMu hU₀ hS.simple hr.le hrρ hBU hconv₀
      hconv htf₀ (fun _ _ => rfl) hGK' hrad hg₀ hg fun p hp p' hp' => (hdist' p hp p' hp').symm⟩

end Hyp

/-- **Local lens rigidity of a small hyperbolic ball** (LENS-RIGID-3D, rung L2), with no named
hypothesis. See the module docstring for the statement in words. -/
theorem local_lens_rigidity_hyperbolic_ball {r ρ R : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR2 : 2 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : E3) r, G z = heightCometric hypProfile z) →
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) →
      SameLensData hG (isCometric_height contDiff_hypProfile) hR ρ →
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ closedBall (0 : E3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x, pullbackMetric Φ g x = expConformalMetric hypMu x := by
  have hρ'R : (3 / 8 : ℝ) < R := by linarith
  have hρρ' : ρ < 3 / 8 := by linarith
  obtain ⟨δf, hδf, hfin⟩ :=
    LocalBoundaryRigidityHypBallFinal3D.local_boundary_rigidity_hyperbolic_ball_final hR hr hrρ
      hρ4 hR2
  obtain ⟨δ₁, hδ₁, hnc⟩ :=
    LocalBoundaryRigidityHypBallFinal3D.noConjugateNearHyp_hyp hR r (ρ' := 3 / 8) (by norm_num)
      hρ'R
  refine ⟨min δf (min δ₁ (1 / 16)), lt_min hδf (lt_min hδ₁ (by norm_num)),
    fun G hG gL g hgG hlink hgs hgsm hGK hGδ hlens => ?_⟩
  have hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp := fun x v => by
    rw [← hlink]
    have := congrArg (fun T : E3 →L[ℝ] E3 => T v) (hgG x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [this]
  have hconj := hnc G hG hGK fun k hk x =>
    (hGδ k (by omega) x).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hS : SimpleBallHyps hG hR r (3 / 8) :=
    simpleBallHyps_of_noConjugatePoints_iter hR hG hr (hrρ.trans hρρ') (by norm_num) hρ'R
      (δ := 1 / 16) le_rfl hGK
      (fun k hk x => (hGδ k (by omega) x).trans ((min_le_right _ _).trans (min_le_right _ _)))
      hconj
  exact hfin G hG gL g hgG hlink hgs hgsm hGK
    (fun k hk x => (hGδ k hk x).trans (min_le_left _ _))
    (riemDist_eq_of_sameLensData_hyp hR hr hrρ hρρ' (by norm_num) hρ'R hG hS hGK hg hlens)

/-- **The lens theorem is not vacuous**: at its own `δ`, a metric `g ≠ g₀` meets all its
hypotheses, the lens data included, and the theorem gives `Φ` with `Φ^* g = g₀`. (The witness is
the shear pullback of `HypBallRigidityWitness3D`; its lens data are those of `g₀` by the converse
`sameLensData_of_riemDist_eq_hyp`.) -/
theorem local_lens_rigidity_hyperbolic_ball_nonvacuous {r ρ R : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR2 : 2 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) ∧
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) ∧ (∀ x, (g x).IsSymm) ∧
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) ∧
      (∀ z ∉ closedBall (0 : E3) r, G z = heightCometric hypProfile z) ∧
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) ∧
      SameLensData hG (isCometric_height contDiff_hypProfile) hR ρ ∧
      (∃ x, g x ≠ expConformalMetric hypMu x) ∧
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ closedBall (0 : E3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x, pullbackMetric Φ g x = expConformalMetric hypMu x := by
  have hρ'R : (3 / 8 : ℝ) < R := by linarith
  have hρρ' : ρ < 3 / 8 := by linarith
  obtain ⟨δ, hδ, hthm⟩ := local_lens_rigidity_hyperbolic_ball hR hr hrρ hρ4 hR2
  obtain ⟨δ₁, hδ₁, hnc⟩ :=
    LocalBoundaryRigidityHypBallFinal3D.noConjugateNearHyp_hyp hR r (ρ' := 3 / 8) (by norm_num)
      hρ'R
  set δ' := min δ (min δ₁ (1 / 16)) with hδ'def
  have hδ' : 0 < δ' := lt_min hδ (lt_min hδ₁ (by norm_num))
  obtain ⟨G, hG, gL, g, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    HypBallRigidityWitness3D.hyp_ball_rigidity_witness (ρ := ρ) hr hrρ hδ'
  have hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp := fun x v => by
    rw [← h2]
    have := congrArg (fun T : E3 →L[ℝ] E3 => T v) (h1 x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [this]
  have hconj := hnc G hG h5 fun k hk x =>
    (h6 k (by omega) x).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hS : SimpleBallHyps hG hR r (3 / 8) :=
    simpleBallHyps_of_noConjugatePoints_iter hR hG hr (hrρ.trans hρρ') (by norm_num) hρ'R
      (δ := 1 / 16) le_rfl h5
      (fun k hk x => (h6 k (by omega) x).trans ((min_le_right _ _).trans (min_le_right _ _)))
      hconj
  have h6' : ∀ k : ℕ, k ≤ 18 → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ :=
    fun k hk x => (h6 k hk x).trans (min_le_left _ _)
  have hlens := sameLensData_of_riemDist_eq_hyp hR hr hrρ hρρ' (by norm_num) hρ'R hG hS h5 hg h7
  exact ⟨δ, hδ, G, hG, gL, g, h1, h2, h3, h4, h5, h6', hlens, h8,
    hthm G hG gL g h1 h2 h3 h4 h5 h6' hlens⟩

end MathlibExt.Analysis.Scattering.LensRigidityHypBall3D
