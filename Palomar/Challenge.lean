/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Local Boundary Rigidity of a Small 3D Hyperbolic Ball (Curved Background, Zero Named Hypotheses)
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace LocalBoundaryRigidityHypBall3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev AnisoMatR (d : ℕ) := Ed d → Matrix (Fin d) (Fin d) ℝ

structure IsCometric {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G
  symm : ∀ x u w, ⟪G x u, w⟫ = ⟪u, G x w⟫
  pos : ∀ x u, u ≠ 0 → 0 < ⟪u, G x u⟫

noncomputable def conformalCometric {d : ℕ} (μ : Ed d → ℝ) (x : Ed d) : Ed d →L[ℝ] Ed d :=
  Real.exp (-2 * μ x) • ContinuousLinearMap.id ℝ (Ed d)

noncomputable def heightCometric (m : ℝ → ℝ) : Ed 3 → Ed 3 →L[ℝ] Ed 3 :=
  conformalCometric (fun x : Ed 3 => m (x 0))

/-- Smooth cutoff `τ(t) = t * smoothTransition(4t)` supporting the globally defined hyperbolic profile. -/
noncomputable def hypTau (t : ℝ) : ℝ := t * Real.smoothTransition (4 * t)

/-- Smooth height clamp `σ(r) = -3/4 + τ(r + 3/4)`, equal to `r` for `r ≥ -1/2` and `≥ -3/4` everywhere. -/
noncomputable def hypSigma (r : ℝ) : ℝ := -3 / 4 + hypTau (r + 3 / 4)

/-- Hyperbolic metric rate `1 / (1 + σ(r))`, equal to `1 / (1 + r)` on `{r ≥ -1/2}`. -/
noncomputable def hypRate (r : ℝ) : ℝ := (1 + hypSigma r)⁻¹

/-- Hyperbolic conformal profile `m(s) = -∫₀ˢ dr / (1 + σ(r))`, equal to `-log(1 + s)` on `{s ≥ -1/2}`. -/
noncomputable def hypProfile (s : ℝ) : ℝ := -∫ r in (0 : ℝ)..s, hypRate r

/-- Hyperbolic conformal factor `μ(x) = m(x₀)` on `ℝ³` (shifted upper-half-space model of `ℍ³`, `K ≡ -1` on `closedBall 0 (1/2)`). -/
noncomputable def hypMu (x : Ed 3) : ℝ := hypProfile (x 0)

noncomputable def expConformalMetric {d : ℕ} (μ : Ed d → ℝ) : AnisoMatR d :=
  fun x => Real.exp (2 * μ x) • (1 : Matrix (Fin d) (Fin d) ℝ)

noncomputable def clmToMat {d : ℕ} (L : Ed d →L[ℝ] Ed d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (L (EuclideanSpace.single j 1)) i

noncomputable def riemSpeed {d : ℕ} (g : AnisoMatR d) (x v : Ed d) : ℝ :=
  Real.sqrt (dotProduct v.ofLp ((g x).mulVec v.ofLp))

noncomputable def riemCurveLen {d : ℕ} (g : AnisoMatR d) (γ : ℝ → Ed d) (a b : ℝ) : ℝ :=
  ∫ t in a..b, riemSpeed g (γ t) (deriv γ t)

noncomputable def pullbackMetric {d : ℕ} (Φ : Ed d → Ed d) (g : AnisoMatR d) : AnisoMatR d :=
  fun x => let J := clmToMat (fderiv ℝ Φ x); Jᵀ * g (Φ x) * J

def AdmissibleCurve {d : ℕ} (Ω : Set (Ed d)) (p q : Ed d) (γ : ℝ → Ed d) : Prop :=
  γ 0 = p ∧ γ 1 = q ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω) ∧ ContDiff ℝ 1 γ

noncomputable def riemDist {d : ℕ} (Ω : Set (Ed d)) (g : AnisoMatR d) (p q : Ed d) : ℝ :=
  sInf ((fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω p q γ})

/-- **Local Boundary Rigidity of a Small 3D Hyperbolic Ball (No Named Hypotheses):**
Let `g₀ = e^{2μ} δ` (`μ(x) = hypProfile (x 0) = -log(1 + x₀)` on `{x₀ ≥ -1/2}`, shifted upper-half-space
model of 3D hyperbolic space `ℍ³`) with inverse cometric `G₀ = heightCometric hypProfile`, and let
`0 < r < ρ ≤ 1/4`, `2 ≤ R`. There exists `δ > 0` such that any smooth symmetric Riemannian metric `g`
on `ℝ³` with inverse cometric `G` agreeing with `G₀` outside `closedBall 0 r`, `C¹⁸`-within `δ` of `G₀`,
and having the same Riemannian boundary distances as `g₀` on `∂(ball 0 ρ)` (measured by `C¹` curves in
`closure (ball 0 ρ)`) is isometric to `g₀` via a smooth diffeomorphism `Φ : ℝ³ ≃ₜ ℝ³` equal to the
identity outside `closedBall 0 r` (`Φ^* g = g₀`). -/
theorem local_boundary_rigidity_hyperbolic_ball_3d {r ρ R : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR2 : 2 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : Ed 3 → Ed 3 →L[ℝ] Ed 3) (_hG : IsCometric G)
      (gL : Ed 3 → Ed 3 →L[ℝ] Ed 3) (g : AnisoMatR 3),
      (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3)) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : Ed 3) r, G z = heightCometric hypProfile z) →
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) →
      (∀ p ∈ frontier (ball (0 : Ed 3) ρ), ∀ p' ∈ frontier (ball (0 : Ed 3) ρ),
        riemDist (closure (ball (0 : Ed 3) ρ)) g p p' =
          riemDist (closure (ball (0 : Ed 3) ρ)) (expConformalMetric hypMu) p p') →
      ∃ Φ : Ed 3 ≃ₜ Ed 3, (∀ x ∉ closedBall (0 : Ed 3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : Ed 3 → Ed 3)) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ.symm : Ed 3 → Ed 3)) ∧
        ∀ x, pullbackMetric Φ g x = expConformalMetric hypMu x := by
  sorry

/-- **Non-Trivial Shear Witness (`g ≠ g₀`) for Hyperbolic Ball Local Boundary Rigidity:**
At the theorem's own threshold `δ > 0`, there exists a smooth metric `g` genuinely distinct from the
hyperbolic background `g₀` (`∃ x, g x ≠ expConformalMetric hypMu x`, constructed by pulling back `g₀`
along a compactly supported shear inside `ball 0 (r/2)`) meeting every hypothesis of
`local_boundary_rigidity_hyperbolic_ball_3d`, together with the resulting boundary-fixing isometry `Φ`. -/
theorem local_boundary_rigidity_hyperbolic_ball_3d_nonvacuous {r ρ R : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR2 : 2 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (G : Ed 3 → Ed 3 →L[ℝ] Ed 3) (_hG : IsCometric G)
      (gL : Ed 3 → Ed 3 →L[ℝ] Ed 3) (g : AnisoMatR 3),
      (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3)) ∧
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) ∧ (∀ x, (g x).IsSymm) ∧
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) ∧
      (∀ z ∉ closedBall (0 : Ed 3) r, G z = heightCometric hypProfile z) ∧
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) ∧
      (∀ p ∈ frontier (ball (0 : Ed 3) ρ), ∀ p' ∈ frontier (ball (0 : Ed 3) ρ),
        riemDist (closure (ball (0 : Ed 3) ρ)) g p p' =
          riemDist (closure (ball (0 : Ed 3) ρ)) (expConformalMetric hypMu) p p') ∧
      (∃ x, g x ≠ expConformalMetric hypMu x) ∧
      ∃ Φ : Ed 3 ≃ₜ Ed 3, (∀ x ∉ closedBall (0 : Ed 3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : Ed 3 → Ed 3)) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ.symm : Ed 3 → Ed 3)) ∧
        ∀ x, pullbackMetric Φ g x = expConformalMetric hypMu x := by
  sorry

end LocalBoundaryRigidityHypBall3DChallenge
end
