/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Local Boundary & Lens Rigidity of a Small 3D Hyperbolic Ball (Curved Background, Zero Named Hypotheses)
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace LocalBoundaryRigidityHypBall3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Phase (d : ℕ) := Ed d × Ed d
abbrev AnisoMatR (d : ℕ) := Ed d → Matrix (Fin d) (Fin d) ℝ

structure IsCometric {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G
  symm : ∀ x u w, ⟪G x u, w⟫ = ⟪u, G x w⟫
  pos : ∀ x u, u ≠ 0 → 0 < ⟪u, G x u⟫

noncomputable def conformalCometric {d : ℕ} (μ : Ed d → ℝ) (x : Ed d) : Ed d →L[ℝ] Ed d :=
  Real.exp (-2 * μ x) • ContinuousLinearMap.id ℝ (Ed d)
noncomputable def heightCometric (m : ℝ → ℝ) : Ed 3 → Ed 3 →L[ℝ] Ed 3 :=
  conformalCometric (fun x : Ed 3 => m (x 0))
noncomputable def hypTau (t : ℝ) : ℝ := t * Real.smoothTransition (4 * t)
noncomputable def hypSigma (r : ℝ) : ℝ := -3 / 4 + hypTau (r + 3 / 4)
noncomputable def hypRate (r : ℝ) : ℝ := (1 + hypSigma r)⁻¹
noncomputable def hypProfile (s : ℝ) : ℝ := -∫ r in (0 : ℝ)..s, hypRate r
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

noncomputable def metricHam {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (q : Phase d) : ℝ :=
  1 / 2 * ⟪q.2, G q.1 q.2⟫
noncomputable def momGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)))
noncomputable def posGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ (Ed d) (Ed d)))
noncomputable def hamField {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Phase d := (momGrad H q, -posGrad H q)
noncomputable def spaceBump {d : ℕ} {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Ed d) := ⟨R, R + 1, hR, by linarith⟩
noncomputable def hamBump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
noncomputable def hamCutoffField {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : Phase d :=
  (spaceBump hR q.1 * hamBump (H q)) • hamField H q
noncomputable def hamFlowEps {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) : Phase d :=
  Classical.epsilon (fun γ : ℝ → Phase d => γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField H hR (γ s)) s) t

def LensDataLEEps {d : ℕ} (G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R) (ρ : ℝ) : Prop :=
  ∀ a θ : Ed d, ‖a‖ = ρ → metricHam G₂ (a, θ) = 1 / 2 → ∀ T : ℝ, 0 < T →
    (∀ t ∈ Ioo 0 T, ‖(hamFlowEps (metricHam G₂) hR t (a, θ)).1‖ < ρ) →
    ‖(hamFlowEps (metricHam G₂) hR T (a, θ)).1‖ = ρ →
    hamFlowEps (metricHam G₁) hR T (a, θ) = hamFlowEps (metricHam G₂) hR T (a, θ) ∧
      ∀ t ∈ Ioo 0 T, ‖(hamFlowEps (metricHam G₁) hR t (a, θ)).1‖ < ρ

def SameLensDataEps {d : ℕ} (G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R) (ρ : ℝ) : Prop :=
  LensDataLEEps G₁ G₂ hR ρ ∧ LensDataLEEps G₂ G₁ hR ρ

/-- **Local Boundary Rigidity of a Small 3D Hyperbolic Ball (Zero Named Hypotheses):**
for `0 < r < ρ ≤ 1/4`, `2 ≤ R`, there exists `δ > 0` such that any smooth symmetric metric `g` on `ℝ³`
with inverse cometric `G` matching `G₀ = heightCometric hypProfile` outside `closedBall 0 r`, `C¹⁸`-within `δ`
of `G₀`, and matching the Riemannian boundary distances of the hyperbolic metric `g₀ = e^{2 hypMu} δ` on
`∂(ball 0 ρ)` satisfies `Φ^* g = g₀` for a smooth diffeomorphism `Φ : ℝ³ ≃ₜ ℝ³` equal to `id` off `closedBall 0 r`. -/
theorem local_boundary_rigidity_hyperbolic_ball_3d {r ρ R : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR2 : 2 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : Ed 3 → Ed 3 →L[ℝ] Ed 3) (_hG : IsCometric G)
      (gL : Ed 3 → Ed 3 →L[ℝ] Ed 3) (g : AnisoMatR 3),
      (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3)) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : Ed 3) r, G z = heightCometric hypProfile z) →
      (∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) →
      (∀ p ∈ frontier (ball (0 : Ed 3) ρ), ∀ p' ∈ frontier (ball (0 : Ed 3) ρ),
        riemDist (closure (ball (0 : Ed 3) ρ)) g p p' =
          riemDist (closure (ball (0 : Ed 3) ρ)) (expConformalMetric hypMu) p p') →
      ∃ Φ : Ed 3 ≃ₜ Ed 3, (∀ x ∉ closedBall (0 : Ed 3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : Ed 3 → Ed 3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : Ed 3 → Ed 3)) ∧
        ∀ x, pullbackMetric Φ g x = expConformalMetric hypMu x := by
  sorry

/-- **Non-Trivial Shear Witness (`g ≠ g₀`) for Hyperbolic Ball Local Boundary Rigidity.** -/
theorem local_boundary_rigidity_hyperbolic_ball_3d_nonvacuous {r ρ R : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR2 : 2 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (G : Ed 3 → Ed 3 →L[ℝ] Ed 3) (_hG : IsCometric G)
      (gL : Ed 3 → Ed 3 →L[ℝ] Ed 3) (g : AnisoMatR 3),
      (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3)) ∧
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) ∧ (∀ x, (g x).IsSymm) ∧
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) ∧
      (∀ z ∉ closedBall (0 : Ed 3) r, G z = heightCometric hypProfile z) ∧
      (∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) ∧
      (∀ p ∈ frontier (ball (0 : Ed 3) ρ), ∀ p' ∈ frontier (ball (0 : Ed 3) ρ),
        riemDist (closure (ball (0 : Ed 3) ρ)) g p p' =
          riemDist (closure (ball (0 : Ed 3) ρ)) (expConformalMetric hypMu) p p') ∧
      (∃ x, g x ≠ expConformalMetric hypMu x) ∧
      ∃ Φ : Ed 3 ≃ₜ Ed 3, (∀ x ∉ closedBall (0 : Ed 3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : Ed 3 → Ed 3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : Ed 3 → Ed 3)) ∧
        ∀ x, pullbackMetric Φ g x = expConformalMetric hypMu x := by
  sorry

/-- **Local Lens Rigidity of a Small 3D Hyperbolic Ball (Zero Named Hypotheses):**
same setting as `local_boundary_rigidity_hyperbolic_ball_3d`, with equal boundary distances replaced by
equal lens data (`SameLensDataEps G (heightCometric hypProfile) hR ρ`: identical scattering relation and
travel times on the sphere `‖x‖ = ρ`). -/
theorem local_lens_rigidity_hyperbolic_ball_3d {r ρ R : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR2 : 2 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : Ed 3 → Ed 3 →L[ℝ] Ed 3) (_hG : IsCometric G)
      (gL : Ed 3 → Ed 3 →L[ℝ] Ed 3) (g : AnisoMatR 3),
      (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3)) →
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) → (∀ x, (g x).IsSymm) →
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) →
      (∀ z ∉ closedBall (0 : Ed 3) r, G z = heightCometric hypProfile z) →
      (∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) →
      SameLensDataEps G (heightCometric hypProfile) hR ρ →
      ∃ Φ : Ed 3 ≃ₜ Ed 3, (∀ x ∉ closedBall (0 : Ed 3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : Ed 3 → Ed 3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : Ed 3 → Ed 3)) ∧
        ∀ x, pullbackMetric Φ g x = expConformalMetric hypMu x := by
  sorry

/-- **Non-Trivial Shear Witness (`g ≠ g₀`) for Hyperbolic Ball Local Lens Rigidity.** -/
theorem local_lens_rigidity_hyperbolic_ball_3d_nonvacuous {r ρ R : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR2 : 2 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (G : Ed 3 → Ed 3 →L[ℝ] Ed 3) (_hG : IsCometric G)
      (gL : Ed 3 → Ed 3 →L[ℝ] Ed 3) (g : AnisoMatR 3),
      (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ (Ed 3)) ∧
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) ∧ (∀ x, (g x).IsSymm) ∧
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) ∧
      (∀ z ∉ closedBall (0 : Ed 3) r, G z = heightCometric hypProfile z) ∧
      (∀ k : ℕ, k ≤ 18 → ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) ∧
      SameLensDataEps G (heightCometric hypProfile) hR ρ ∧
      (∃ x, g x ≠ expConformalMetric hypMu x) ∧
      ∃ Φ : Ed 3 ≃ₜ Ed 3, (∀ x ∉ closedBall (0 : Ed 3) r, Φ x = x) ∧
        (∀ n : ℕ, ContDiff ℝ n (Φ : Ed 3 → Ed 3)) ∧ (∀ n : ℕ, ContDiff ℝ n (Φ.symm : Ed 3 → Ed 3)) ∧
        ∀ x, pullbackMetric Φ g x = expConformalMetric hypMu x := by
  sorry

end LocalBoundaryRigidityHypBall3DChallenge
end
