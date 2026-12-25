/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HypBallRigidityWitness3D
public import MathlibExt.Analysis.Scattering.NearHypNoConjugate3D

/-!
# Local boundary rigidity of a small hyperbolic ball, no named hypothesis (BR1-Curved R7 final)

The last named input of `LocalBoundaryRigidityHypBall3D`, `NoConjugateNearHyp` (rung R6b), is
`NearHypNoConjugate3D.noConjugateNearHyp`. So:

## The final statement, in words
Let `g₀ = e^{2μ} δ` be the hyperbolic metric of `HyperbolicBackground3D` (`μ(x) = m(x₀)`, the upper
half-space model of `H³` shifted by `e₀` near the domain), `0 < r < ρ ≤ 1/4`, and `R ≥ 2` the
cut-off radius of the geodesic flow. There is `δ > 0` such that: if `g` is a smooth Riemannian
metric on `ℝ³` with inverse `G = g⁻¹`, `g = g₀` outside `closedBall 0 r`, `G` is `δ`-close to
`G₀ = g₀⁻¹` together with its derivatives of order `≤ 18`, and the `g`-distances between points
of the sphere `∂(ball 0 ρ)`, measured by curves in the closed ball, equal the `g₀`-distances,
then `Φ^* g = g₀` for a diffeomorphism `Φ` of `ℝ³` that is the identity off `closedBall 0 r`.
The hypotheses are met by metrics `g ≠ g₀`, for every `δ` (`HypBallRigidityWitness3D`).

This is a first Lean formalization of local boundary rigidity for a small hyperbolic ball. On
paper: Stefanov–Uhlmann (2005), Burago–Ivanov (2013).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBallFinal3D

open Real Metric Set Filter
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D (heightCometric)

local notation "E3" => Ed 3

/-- **Named input R6b holds** (`NearHypNoConjugate3D.noConjugateNearHyp`). -/
theorem noConjugateNearHyp_hyp {R : ℝ} (hR : 0 < R) (r : ℝ) {ρ' : ℝ} (hρ'2 : ρ' < 1 / 2)
    (hρ'R : ρ' < R) : NoConjugateNearHyp r ρ' hR :=
  NearHypNoConjugate3D.noConjugateNearHyp hR r hρ'2 hρ'R

/-- **Local boundary rigidity of a small hyperbolic ball** (BR1-Curved), with no named
hypothesis. See the module docstring for the statement in words. -/
theorem local_boundary_rigidity_hyperbolic_ball_final {r ρ R : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR2 : 2 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : E3) r, G z = heightCometric hypProfile z) →
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) →
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        riemDist (closure (ball (0 : E3) ρ)) g p p' =
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p') →
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ closedBall (0 : E3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x, pullbackMetric Φ g x = expConformalMetric hypMu x :=
  local_boundary_rigidity_hyperbolic_ball_of_noConj hR hr hrρ hρ4 hR2
    (noConjugateNearHyp_hyp hR r (by norm_num) (by linarith))

/-- **The final theorem is not vacuous**: at its own `δ`, a metric `g ≠ g₀` meets all its
hypotheses, and the theorem gives `Φ` with `Φ^* g = g₀`. No named hypothesis. -/
theorem local_boundary_rigidity_hyperbolic_ball_final_nonvacuous {r ρ R : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR2 : 2 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) ∧
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) ∧ (∀ x, (g x).IsSymm) ∧
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) ∧
      (∀ z ∉ closedBall (0 : E3) r, G z = heightCometric hypProfile z) ∧
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) ∧
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        riemDist (closure (ball (0 : E3) ρ)) g p p' =
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p') ∧
      (∃ x, g x ≠ expConformalMetric hypMu x) ∧
      ∃ Φ : E3 ≃ₜ E3, (∀ x ∉ closedBall (0 : E3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : E3 → E3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : E3 → E3)) ∧
        ∀ x, pullbackMetric Φ g x = expConformalMetric hypMu x :=
  HypBallRigidityWitness3D.local_boundary_rigidity_hyperbolic_ball_nonvacuous hR hr hrρ hρ4 hR2
    (noConjugateNearHyp_hyp hR r (by norm_num) (by linarith))

end MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBallFinal3D
