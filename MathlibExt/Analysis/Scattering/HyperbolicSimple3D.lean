/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HyperbolicBackground3D
public import MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D
public import MathlibExt.Analysis.Scattering.ConformalCurvedWitness3D

/-!
# Hyperbolic balls are simple (BR1-Curved, rung R2)

For the hyperbolic background `g₀ = e^{2μ} δ`, `μ = m(x₀)` of `HyperbolicBackground3D`, every
Euclidean ball `ball 0 r` with `r < 1/2` is a **simple** domain (`IsSimpleOn`): its boundary is
strictly convex, `g₀` has no conjugate points there (nonpositive curvature), and it is non-trapping.
With this, the ray lower bound `I f ≥ 0` of the quadratic ray rigidity step (rung 2d-1 of the flat
chain) holds on the hyperbolic ball directly, measured on `∂Ω` itself (the flat proof extended
chords to a cube; on the ball no extension is needed).

## Main results
* `fderiv_fderiv_hypMu`: `D²μ(x)(X, Y) = m''(x₀) X₀ Y₀`.
* `gradient_hypMu`: `∇μ(x) = m'(x₀) e₀`.
* `curvForm_conf_hyp_eq`: on the slab `x₀ > -1/2`, the curvature form of
  `ConformalNoConjugateCurvature3D` is `(1 + x₀)⁻² (|X|²|Y|² - ⟨X,Y⟩²)` (sectional curvature `-1`).
* `isSimpleOn_hyp_ball`: `IsSimpleOn` for `g₀` on `ball 0 r`, `0 < r < 1/2`, `r ≤ R`.
* `rayTensor_nonneg_hyp`: `0 ≤ I f` on `Ω = ball 0 ρ` from `d_{g₀} ≤ d_g` on `∂Ω × ∂Ω`.

No novelty is claimed for the mathematics (hyperbolic balls are simple, classical).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HyperbolicSimple3D

open Real Metric Set Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D
  (contDiff_ballDefining ball_eq_ballDefining)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
  (exists_nonTrappingOn_of_strictlyConvexOver)

local notation "E3" => Ed 3

/-! ## First and second derivatives of `μ = m(x₀)` -/

/-- `Dμ = m'(x₀) · proj₀` as a field of covectors. -/
lemma fderiv_hypMu_eq : fderiv ℝ hypMu =
    fun y => deriv hypProfile (y 0) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) := by
  funext y
  refine ContinuousLinearMap.ext fun w => ?_
  rw [fderiv_hypMu, deriv_hypProfile]
  simp

/-- **The Hessian of `μ`**: `D²μ(x)(X, Y) = m''(x₀) X₀ Y₀`. -/
lemma fderiv_fderiv_hypMu (x X Y : E3) :
    fderiv ℝ (fderiv ℝ hypMu) x X Y = deriv (deriv hypProfile) (x 0) * X 0 * Y 0 := by
  have hdiff : Differentiable ℝ (deriv hypProfile) := by
    rw [deriv_hypProfile]; exact (contDiff_hypRate.differentiable (by simp)).neg
  have h1 := (hdiff (x 0)).hasDerivAt.hasFDerivAt.comp x
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have h2 := h1.smul_const (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)
  have h3 : HasFDerivAt (fun y : E3 => deriv hypProfile (y 0) •
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)) _ x := h2
  rw [fderiv_hypMu_eq, h3.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  change X 0 * deriv (deriv hypProfile) (x 0) * Y 0 = _
  ring

/-- **The gradient of `μ`**: `∇μ(x) = -rate(x₀) e₀`. -/
lemma gradient_hypMu (x : E3) :
    gradient hypMu x = (-hypRate (x 0)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient, fderiv_hypMu, inner_smul_left]
  simp [EuclideanSpace.inner_single_left]

lemma norm_gradient_hypMu_sq (x : E3) : ‖gradient hypMu x‖ ^ 2 = hypRate (x 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_gradient, fderiv_hypMu, gradient_hypMu]
  simp
  ring

/-! ## Curvature `-1` in the form used by the no-conjugate-point criterion -/

/-- On the slab `x₀ > -1/2` the curvature form of `ConformalNoConjugateCurvature3D` is
`(1 + x₀)⁻² (|X|²|Y|² - ⟨X,Y⟩²)`: sectional curvature exactly `-1`. -/
theorem curvForm_conf_hyp_eq {x : E3} (hx : -1 / 2 < x 0) (X Y : E3) :
    ConformalNoConjugateSmall3D.curvForm hypMu x X Y =
      ((1 + x 0)⁻¹) ^ 2 * (‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫ ^ 2) := by
  unfold ConformalNoConjugateSmall3D.curvForm
  rw [fderiv_fderiv_hypMu, fderiv_fderiv_hypMu, fderiv_fderiv_hypMu, fderiv_hypMu, fderiv_hypMu,
    norm_gradient_hypMu_sq, deriv_deriv_hypProfile_eq hx, hypRate_eq hx.le, ← inv_pow]
  ring

/-- Nonpositive sectional curvature on the slab, in the no-conjugate-point convention
(`curvForm ≥ 0`). -/
theorem curvForm_conf_hyp_nonneg {x : E3} (hx : -1 / 2 < x 0) (X Y : E3) :
    0 ≤ ConformalNoConjugateSmall3D.curvForm hypMu x X Y := by
  rw [curvForm_conf_hyp_eq hx]
  have hcs : ⟪X, Y⟫ ^ 2 ≤ ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
    have h := abs_real_inner_le_norm X Y
    rw [← mul_pow, ← sq_abs ⟪X, Y⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 hcs)

lemma slab_of_mem_ball {r : ℝ} (hr2 : r < 1 / 2) {x : E3} (hx : x ∈ ball (0 : E3) r) :
    -1 / 2 < x 0 := by
  have h1 := CurvedPestovNoReturn3D.abs_apply_le_norm x
  have h2 : ‖x‖ < r := by simpa using hx
  linarith [neg_abs_le (x 0)]

/-! ## Simplicity -/

variable {R : ℝ} (hR : 0 < R)

/-- **Hyperbolic balls are simple**: `g₀` is `IsSimpleOn` on `ball 0 r` for `0 < r < 1/2`,
`r ≤ R`. -/
theorem isSimpleOn_hyp_ball {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 2) (hrR : r ≤ R) :
    IsSimpleOn contDiff_hypMu hR (ball (0 : E3) r) := by
  have hsub : ball (0 : E3) r ⊆ closedBall 0 R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hrR)
  have hconj : NoConjugatePointsOn contDiff_hypMu hR (ball (0 : E3) r) :=
    ConformalNoConjugateSmall3D.noConjugatePointsOn_of_curvForm_nonneg _ hR
      (ball_subset_ball hrR) fun x hx X Y => curvForm_conf_hyp_nonneg (slab_of_mem_ball hr2 hx) X Y
  have hbdry : IsStrictlyConvexBoundary hypMu R (fun x : E3 => ‖x‖ ^ 2 - r ^ 2) :=
    isStrictlyConvexBoundary_ball R r fun x _ => by linarith [one_add_fderiv_hypMu_pos x]
  have hball : ball (0 : E3) r = {x | ‖x‖ ^ 2 - r ^ 2 < 0} := by
    ext x
    simp only [mem_ball_zero_iff, mem_ofPred_eq]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  have hconv := isPolarConvexOn_of_strictlyConvex contDiff_hypMu hR
    ((contDiff_norm_sq ℝ).sub contDiff_const) hball hsub hbdry
  obtain ⟨T, -, hNT⟩ := exists_nonTrappingOn_of_strictlyConvexOver contDiff_hypMu hR
    (contDiff_ballDefining r) (ball_eq_ballDefining hr) isBounded_ball
    (by rw [closure_ball 0 hr.ne']; exact strictlyConvexOver_hyp hR hr2 hrR)
  have hNT' : IsNonTrappingOn contDiff_hypMu hR (ball (0 : E3) r) T := fun p hp θ hθ => by
    obtain ⟨t, ht, hout⟩ := hNT (p, θ) (subset_closure hp) (by rw [hθ]; constructor <;> norm_num)
    refine ⟨t, ⟨ht.1.lt_of_ne fun h0 => ?_, ht.2⟩, fun hin => hout (subset_closure hin)⟩
    rw [← h0, conformalGeodesicFlow_zero] at hout
    exact hout (subset_closure hp)
  exact isSimpleOn_of_noConjugatePoints_of_convex _ hR isOpen_ball hsub (convex_ball 0 r)
    ⟨0, mem_ball_self hr⟩ hconj hconv hNT'

/-! ## The ray lower bound (rung 2d-1) on the hyperbolic ball -/

open CurvedPestovStability3D (rayTensor)
open BoundaryRigidity3D (riemDist)
open BoundaryLengthComparison3D (perturbedMetric)

/-- **`I f ≥ 0` from boundary distances on the hyperbolic ball.** For `Ω = ball 0 ρ`,
`0 < ρ < ρ' < 1/2`, `ρ' ≤ R`, a continuous `f` supported in `Ω` with `|f| ≤ e^{2μ}/3` and
`d_{g₀} ≤ d_g` on `∂Ω × ∂Ω` (`g = e^{2μ}δ + f`) has nonnegative ray transform at every point of
`Ω` in every unit direction. -/
theorem rayTensor_nonneg_hyp {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ') (hρ'2 : ρ' < 1 / 2)
    (hρ'R : ρ' ≤ R) {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, Continuous (f i j))
    (hfΩ : ∀ i j x, f i j x ≠ 0 → x ∈ ball (0 : E3) ρ)
    (hsmall : ∀ i j x, |f i j x| ≤ Real.exp (2 * hypMu x) / 3)
    (hdist : ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p' ≤
        riemDist (closure (ball (0 : E3) ρ)) (perturbedMetric hypMu f) p p')
    {x : E3} (hx : x ∈ ball (0 : E3) ρ) {s : E3} (hs : ‖s‖ = 1) :
    0 ≤ rayTensor contDiff_hypMu hR f x s :=
  QuadraticRayRigidity3D.rayTensor_nonneg_of_riemDist_le contDiff_hypMu hR
    (contDiff_ballDefining ρ) (convexFoliation_hyp hR ρ) (ball_eq_ballDefining hρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_hyp hR (by linarith) (by linarith))
    (isSimpleOn_hyp_ball hR (by linarith) hρ'2 hρ'R)
    (by rw [closure_ball 0 hρ.ne']; exact closedBall_subset_ball hρρ') hf hfΩ hsmall hdist hx hs

end MathlibExt.Analysis.Scattering.HyperbolicSimple3D
