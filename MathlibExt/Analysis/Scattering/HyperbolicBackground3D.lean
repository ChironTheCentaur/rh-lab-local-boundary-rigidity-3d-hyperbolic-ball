/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadraticRayRigidity3D
public import MathlibExt.Analysis.Scattering.CurvedPestovStability3D
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The hyperbolic background for 3D boundary rigidity (BR1-Curved, rung R1)

The flat local boundary rigidity theorem (`LocalBoundaryRigidityFlatFinal3D`) is to be lifted to a
curved background. This file sets up that background: the hyperbolic metric of constant sectional
curvature `-1`, in the upper half-space model shifted by `e₀`,

  `g₀ = (1 + x₀)⁻² δ`   on the slab `x₀ > -1/2`,

written as `g₀ = e^{2μ} δ` with `μ(x) = m(x₀)`. The profile `m` is smooth and convex on all of `ℝ`
and equals `-log (1 + s)` for `s ≥ -1/2`; outside the slab it is a convex smooth continuation (the
curved rungs need `μ` smooth on `ℝ³` and the curvature sign everywhere).

Construction: `m(s) = -∫₀ˢ dr / (1 + σ(r))`, `σ(r) = -3/4 + τ(r + 3/4)`, `τ(t) = t · S(4t)` with `S`
Mathlib's `Real.smoothTransition`. Then `1 + σ ≥ 1/4`, `σ` is monotone, so `m'' ≥ 0`, and `σ(r) = r`
for `r ≥ -1/2`.

## Main results
* `hypProfile_eq_neg_log`: `m(s) = -log (1 + s)` for `s ≥ -1/2`;
  `exp_two_hypMu`: `e^{2μ(x)} = (1 + x₀)⁻²`.
* `curvForm_hyp_nonpos`: `curvForm ≤ 0` (non-positive sectional curvature) at EVERY point.
* `curvForm_hyp_eq`: on the slab `x₀ > -1/2`, `curvForm μ x ξ Y = -|ξ|²|Y|²` for `ξ ⊥ Y`, i.e. the
  sectional curvature is exactly `-1` (statement fidelity: the background really is hyperbolic).
* `one_add_fderiv_hypMu_pos`, `convexFoliation_hyp`: every sphere `|x| = ρ` is a convex leaf.
* `strictlyConvexOver_hyp`: for `ρ < 1/2`, `|x|² - ρ²` is strictly convex along the geodesic flow
  over `closedBall 0 ρ` (Euclidean balls of radius `< 1/2` are strictly convex hyperbolic balls).
* `exists_tensor_stability_hyp`: rung 1 of AH104 (curved tensor ray transform stability) on the
  hyperbolic ball.
* `exists_gauge_rigidity_of_ray_le_hyp`: rungs 2a-2d-2 (quadratic ray rigidity in the semigeodesic
  gauge `f(e₀, ·) = 0`) on the hyperbolic ball.

No novelty is claimed for the mathematics: local boundary rigidity of hyperbolic balls is known on
paper (Stefanov–Uhlmann 2005, Burago–Ivanov 2013).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HyperbolicBackground3D

open Real Metric Set Filter
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D
  (ConvexFoliation ballDefining contDiff_ballDefining convexFoliation_ball ball_eq_ballDefining)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D (StrictlyConvexOver accel_ball)

local notation "E3" => Ed 3
local notation "P3" => Phase 3

/-! ## The profile -/

/-- `τ(t) = t · S(4t)`: smooth, `0` for `t ≤ 0`, `t` for `t ≥ 1/4`, nonnegative and monotone. -/
def hypTau (t : ℝ) : ℝ := t * Real.smoothTransition (4 * t)

/-- `σ(r) = -3/4 + τ(r + 3/4)`, equal to `r` for `r ≥ -1/2` and `≥ -3/4` everywhere. -/
def hypSigma (r : ℝ) : ℝ := -3 / 4 + hypTau (r + 3 / 4)

/-- The rate `1 / (1 + σ(r))`, equal to `1 / (1 + r)` for `r ≥ -1/2`. -/
def hypRate (r : ℝ) : ℝ := (1 + hypSigma r)⁻¹

/-- **The hyperbolic profile** `m(s) = -∫₀ˢ dr / (1 + σ(r))`. -/
def hypProfile (s : ℝ) : ℝ := -∫ r in (0 : ℝ)..s, hypRate r

/-- **The hyperbolic conformal factor** `μ(x) = m(x₀)`, so `g₀ = e^{2μ} δ`. -/
def hypMu (x : E3) : ℝ := hypProfile (x 0)

lemma hypTau_nonneg (t : ℝ) : 0 ≤ hypTau t := by
  unfold hypTau
  rcases le_or_gt t 0 with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · exact mul_nonneg ht.le (Real.smoothTransition.nonneg _)

lemma hypTau_eq {t : ℝ} (ht : 1 / 4 ≤ t) : hypTau t = t := by
  unfold hypTau
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma monotone_hypTau : Monotone hypTau := by
  intro s t hst
  unfold hypTau
  rcases le_or_gt s 0 with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    exact hypTau_nonneg t
  · exact mul_le_mul hst (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.nonneg _) (by linarith)

lemma contDiff_hypTau : ContDiff ℝ (⊤ : ℕ∞) hypTau :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

lemma one_add_hypSigma_ge (r : ℝ) : 1 / 4 ≤ 1 + hypSigma r := by
  unfold hypSigma; linarith [hypTau_nonneg (r + 3 / 4)]

lemma one_add_hypSigma_pos (r : ℝ) : 0 < 1 + hypSigma r :=
  lt_of_lt_of_le (by norm_num) (one_add_hypSigma_ge r)

lemma hypSigma_eq {r : ℝ} (hr : -1 / 2 ≤ r) : hypSigma r = r := by
  unfold hypSigma; rw [hypTau_eq (by linarith)]; ring

lemma hypRate_eq {r : ℝ} (hr : -1 / 2 ≤ r) : hypRate r = (1 + r)⁻¹ := by
  rw [hypRate, hypSigma_eq hr]

lemma hypRate_pos (r : ℝ) : 0 < hypRate r := inv_pos.2 (one_add_hypSigma_pos r)

lemma contDiff_hypSigma : ContDiff ℝ (⊤ : ℕ∞) hypSigma :=
  contDiff_const.add (contDiff_hypTau.comp (contDiff_id.add contDiff_const))

lemma contDiff_hypRate : ContDiff ℝ (⊤ : ℕ∞) hypRate :=
  (contDiff_const.add contDiff_hypSigma).inv fun r => (one_add_hypSigma_pos r).ne'

lemma antitone_hypRate : Antitone hypRate := by
  intro s t hst
  have hσ : hypSigma s ≤ hypSigma t := by
    unfold hypSigma; linarith [monotone_hypTau (show s + 3 / 4 ≤ t + 3 / 4 by linarith)]
  exact inv_anti₀ (one_add_hypSigma_pos s) (by linarith)

lemma hasDerivAt_hypProfile (s : ℝ) : HasDerivAt hypProfile (-hypRate s) s :=
  ((contDiff_hypRate.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt).neg

lemma deriv_hypProfile : deriv hypProfile = fun s => -hypRate s :=
  funext fun s => (hasDerivAt_hypProfile s).deriv

lemma contDiff_hypProfile : ContDiff ℝ (⊤ : ℕ∞) hypProfile := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hasDerivAt_hypProfile s).differentiableAt, ?_⟩
  rw [deriv_hypProfile]
  exact contDiff_hypRate.neg

/-- `m'' ≥ 0`: the profile is convex. -/
lemma deriv_deriv_hypProfile_nonneg (s : ℝ) : 0 ≤ deriv (deriv hypProfile) s := by
  rw [deriv_hypProfile]
  have : deriv (fun s => -hypRate s) s = -deriv hypRate s := deriv.neg
  rw [this]
  linarith [antitone_hypRate.deriv_nonpos (x := s)]

/-- On the open slab, `m'' = (1 + s)⁻²`. -/
lemma deriv_deriv_hypProfile_eq {s : ℝ} (hs : -1 / 2 < s) :
    deriv (deriv hypProfile) s = ((1 + s) ^ 2)⁻¹ := by
  rw [deriv_hypProfile]
  have hev : (fun r => -hypRate r) =ᶠ[nhds s] fun r => -(1 + r)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    rw [hypRate_eq (le_of_lt hr)]
  rw [hev.deriv_eq]
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have hd : HasDerivAt (fun r : ℝ => 1 + r) 1 s := (hasDerivAt_id s).const_add 1
  have := (hd.inv h1.ne').neg
  calc deriv (fun r : ℝ => -(1 + r)⁻¹) s = -(-1 / (1 + s) ^ 2) := this.deriv
    _ = ((1 + s) ^ 2)⁻¹ := by field_simp

/-- **The profile is the hyperbolic one** on `s ≥ -1/2`: `m(s) = -log (1 + s)`. -/
theorem hypProfile_eq_neg_log {s : ℝ} (hs : -1 / 2 ≤ s) : hypProfile s = -Real.log (1 + s) := by
  unfold hypProfile
  congr 1
  have hsub : ∀ r ∈ uIcc (0 : ℝ) s, -1 / 2 ≤ r := fun r hr => by
    rcases le_total 0 s with h | h
    · rw [uIcc_of_le h] at hr; linarith [hr.1]
    · rw [uIcc_of_ge h] at hr; linarith [hr.1]
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) s, HasDerivAt (fun r => Real.log (1 + r)) (hypRate r) r := by
    intro r hr
    have h1 : (0 : ℝ) < 1 + r := by linarith [hsub r hr]
    have := ((hasDerivAt_id r).const_add 1).log h1.ne'
    rw [hypRate_eq (hsub r hr)]
    simpa [one_div] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (contDiff_hypRate.continuous.intervalIntegrable _ _)]
  simp

/-- On the slab the conformal factor is the hyperbolic one: `e^{2μ(x)} = (1 + x₀)⁻²`. -/
theorem exp_two_hypMu {x : E3} (hx : -1 / 2 ≤ x 0) :
    Real.exp (2 * hypMu x) = ((1 + x 0) ^ 2)⁻¹ := by
  have h1 : (0 : ℝ) < 1 + x 0 := by linarith
  rw [hypMu, hypProfile_eq_neg_log hx, mul_neg, Real.exp_neg, ← Real.log_rpow h1,
    Real.exp_log (by positivity)]
  norm_cast

lemma contDiff_hypMu : ContDiff ℝ (⊤ : ℕ∞) hypMu :=
  contDiff_hypProfile.comp (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff

/-! ## Derivatives of `μ = m(x₀)` -/

lemma hasFDerivAt_hypMu (x : E3) :
    HasFDerivAt hypMu ((ContinuousLinearMap.toSpanSingleton ℝ (-hypRate (x 0))).comp
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)) x :=
  (hasDerivAt_hypProfile (x 0)).hasFDerivAt.comp x
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt

lemma fderiv_hypMu (x w : E3) : fderiv ℝ hypMu x w = -hypRate (x 0) * w 0 := by
  rw [(hasFDerivAt_hypMu x).fderiv]; simp [mul_comm]

lemma dμ_hyp (i : Fin 3) (x : E3) :
    CurvedPestovTensorTomography3D.dμ hypMu i x = if i = 0 then -hypRate (x 0) else 0 := by
  simp only [CurvedPestovTensorTomography3D.dμ, fderiv_hypMu]
  by_cases h : i = 0 <;> simp [h, EuclideanSpace.single]

lemma d2μ_hyp (i j : Fin 3) (x : E3) :
    CurvedPestovTensorTomography3D.d2μ hypMu i j x =
      if i = 0 ∧ j = 0 then deriv (deriv hypProfile) (x 0) else 0 := by
  have hfun : CurvedPestovTensorTomography3D.dμ hypMu j =
      fun y : E3 => if j = 0 then deriv hypProfile (y 0) else 0 := by
    funext y; rw [dμ_hyp, deriv_hypProfile]
  simp only [CurvedPestovTensorTomography3D.d2μ, hfun]
  by_cases hj : j = 0
  · simp only [hj, ite_true]
    have hd : HasDerivAt (deriv hypProfile) (deriv (deriv hypProfile) (x 0)) (x 0) := by
      refine (DifferentiableAt.hasDerivAt ?_)
      rw [deriv_hypProfile]
      exact ((contDiff_hypRate.differentiable (by simp)) _).neg
    have hp := (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)
    have := (hd.hasFDerivAt.comp x hp).fderiv
    rw [show (fun y : E3 => deriv hypProfile (y 0)) =
      deriv hypProfile ∘ (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) from rfl, this]
    by_cases hi : i = 0 <;> simp [hi, EuclideanSpace.single]
  · simp [hj]

/-! ## Curvature -/

/-- The algebra behind both curvature statements: with `a = m''`, `b = m'²`, `e = e^{-2μ}`,
`curvForm = -e (a (|Y|² ξ₀² + |ξ|² Y₀²) + b (|ξ|²|Y|² - |Y|² ξ₀² - |ξ|² Y₀²))`. -/
lemma curvForm_hyp_formula (x ξ : E3) (Y : Fin 3 → ℝ) :
    CurvedPestovTensorTomography3D.curvForm hypMu x ξ Y =
      -(Real.exp (-hypMu x)) ^ 2 *
        (deriv (deriv hypProfile) (x 0) *
            ((∑ i, Y i ^ 2) * ξ 0 ^ 2 + (∑ i, ξ i ^ 2) * Y 0 ^ 2) +
          hypRate (x 0) ^ 2 * ((∑ i, ξ i ^ 2) * (∑ i, Y i ^ 2) - (∑ i, Y i ^ 2) * ξ 0 ^ 2 -
            (∑ i, ξ i ^ 2) * Y 0 ^ 2)) := by
  simp only [CurvedPestovTensorTomography3D.curvForm, CurvedPestovTensorTomography3D.dotμ,
    CurvedPestovTensorTomography3D.nsq, d2μ_hyp, dμ_hyp, Fin.sum_univ_three]
  simp only [Fin.isValue, and_self, ↓reduceIte, Fin.reduceEq, and_false, false_and, mul_zero,
    add_zero]
  ring

/-- **Non-positive curvature everywhere**: `curvForm ≤ 0` on Euclidean-orthogonal pairs, at every
point of `ℝ³` (the global hypothesis `hK` of the curved rungs). -/
theorem curvForm_hyp_nonpos (x ξ : E3) (Y : Fin 3 → ℝ) (hξY : ∑ i, ξ i * Y i = 0) :
    CurvedPestovTensorTomography3D.curvForm hypMu x ξ Y ≤ 0 := by
  rw [curvForm_hyp_formula]
  simp only [Fin.sum_univ_three] at hξY ⊢
  have hb : ξ 0 ^ 2 * Y 0 ^ 2 ≤ (ξ 1 ^ 2 + ξ 2 ^ 2) * (Y 1 ^ 2 + Y 2 ^ 2) := by
    have : ξ 0 * Y 0 = -(ξ 1 * Y 1 + ξ 2 * Y 2) := by linarith
    rw [show ξ 0 ^ 2 * Y 0 ^ 2 = (ξ 0 * Y 0) ^ 2 by ring, this]
    nlinarith [sq_nonneg (ξ 1 * Y 2 - ξ 2 * Y 1)]
  have ha := deriv_deriv_hypProfile_nonneg (x 0)
  have hA : 0 ≤ (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2) * ξ 0 ^ 2 + (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) * Y 0 ^ 2 :=
    by positivity
  have hB : 0 ≤ (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) * (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2) -
      (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2) * ξ 0 ^ 2 - (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) * Y 0 ^ 2 := by
    nlinarith
  have hin : 0 ≤ deriv (deriv hypProfile) (x 0) *
      ((Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2) * ξ 0 ^ 2 + (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) * Y 0 ^ 2) +
      hypRate (x 0) ^ 2 * ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) * (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2) -
        (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2) * ξ 0 ^ 2 - (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) * Y 0 ^ 2) :=
    add_nonneg (mul_nonneg ha hA) (mul_nonneg (sq_nonneg _) hB)
  have he : 0 ≤ Real.exp (-hypMu x) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg he hin]

/-- **Constant curvature `-1` on the slab** (statement fidelity): for `x₀ > -1/2` and `ξ ⊥ Y`,
`curvForm μ x ξ Y = -|ξ|²|Y|²`, i.e. `K(ξ, Y) = -1` for the metric `g₀ = (1 + x₀)⁻²δ`. -/
theorem curvForm_hyp_eq {x : E3} (hx : -1 / 2 < x 0) (ξ : E3) (Y : Fin 3 → ℝ) :
    CurvedPestovTensorTomography3D.curvForm hypMu x ξ Y = -((∑ i, ξ i ^ 2) * (∑ i, Y i ^ 2)) := by
  rw [curvForm_hyp_formula, deriv_deriv_hypProfile_eq hx, hypRate_eq hx.le]
  have h1 : (0 : ℝ) < 1 + x 0 := by linarith
  have he : Real.exp (-hypMu x) ^ 2 = (1 + x 0) ^ 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -hypMu x = -(2 * hypMu x) by push_cast; ring,
      Real.exp_neg, exp_two_hypMu hx.le, inv_inv]
  rw [he]
  field_simp
  ring

/-! ## Convexity of the spheres -/

/-- `1 + Dμ(x) x > 0` at every point: the hypothesis of `convexFoliation_ball`. -/
theorem one_add_fderiv_hypMu_pos (x : E3) : 0 < 1 + fderiv ℝ hypMu x x := by
  rw [fderiv_hypMu]
  rcases le_or_gt (x 0) 0 with h | h
  · have := hypRate_pos (x 0); nlinarith
  · rw [hypRate_eq (by linarith)]
    have h1 : (0 : ℝ) < 1 + x 0 := by linarith
    rw [show 1 + -(1 + x 0)⁻¹ * x 0 = (1 + x 0)⁻¹ by field_simp; ring]
    positivity

variable {R : ℝ} (hR : 0 < R)

/-- **Convex foliation**: the spheres `|x| = ρ` are a convex foliation of the cut-off flow of the
hyperbolic background, for every `ρ`. -/
theorem convexFoliation_hyp (ρ : ℝ) : ConvexFoliation hypMu hR (ballDefining ρ) :=
  convexFoliation_ball contDiff_hypMu hR ρ fun x _ => one_add_fderiv_hypMu_pos x

/-- **Strict convexity of hyperbolic balls**: for `ρ < 1/2`, `ρ ≤ R`, the function `|x|² - ρ²` is
strictly convex along the geodesic flow over `closedBall 0 ρ`. -/
theorem strictlyConvexOver_hyp {ρ : ℝ} (hρ2 : ρ < 1 / 2) (hρR : ρ ≤ R) :
    StrictlyConvexOver hypMu hR (ballDefining ρ) (closedBall 0 ρ) := by
  intro q hq hE
  rw [accel_ball contDiff_hypMu hR hρR q hq hE, fderiv_hypMu, fderiv_hypMu]
  have hx : ‖q.1‖ ≤ ρ := by simpa using hq
  have hx0 : |q.1 0| ≤ ρ := (CurvedPestovNoReturn3D.abs_apply_le_norm q.1).trans hx
  have hx0' := abs_le.mp hx0
  rw [hypRate_eq (by linarith)]
  have h1 : (0 : ℝ) < 1 + q.1 0 := by linarith
  have hv : q.2 ≠ 0 := by
    rintro h0
    have := hE.1
    simp [conformalEnergy, h0] at this
    linarith
  have hvn : 0 < ‖q.2‖ := norm_pos_iff.mpr hv
  have hxv : |inner ℝ q.1 q.2| ≤ ρ * ‖q.2‖ :=
    (abs_real_inner_le_norm q.1 q.2).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hv0 : |q.2 0| ≤ ‖q.2‖ := CurvedPestovNoReturn3D.abs_apply_le_norm q.2
  have hprod : |q.2 0 * inner ℝ q.1 q.2| ≤ ‖q.2‖ * (ρ * ‖q.2‖) := by
    rw [abs_mul]; exact mul_le_mul hv0 hxv (abs_nonneg _) (norm_nonneg _)
  have hkey : 0 < ‖q.2‖ ^ 2 + 2 * (q.2 0 * inner ℝ q.1 q.2) := by
    have h6 := neg_abs_le (q.2 0 * inner ℝ q.1 q.2)
    have h7 : ‖q.2‖ * (ρ * ‖q.2‖) < ‖q.2‖ ^ 2 / 2 := by
      have : ρ * ‖q.2‖ ^ 2 < (1 / 2) * ‖q.2‖ ^ 2 :=
        mul_lt_mul_of_pos_right hρ2 (by positivity)
      nlinarith
    linarith
  have hc : (0 : ℝ) < (1 + q.1 0)⁻¹ := inv_pos.2 h1
  have hexpr : ‖q.2‖ ^ 2 * (1 + -(1 + q.1 0)⁻¹ * q.1 0) -
      2 * (-(1 + q.1 0)⁻¹ * q.2 0) * inner ℝ q.1 q.2 =
      (1 + q.1 0)⁻¹ * (‖q.2‖ ^ 2 + 2 * (q.2 0 * inner ℝ q.1 q.2)) := by
    field_simp; ring
  rw [hexpr]
  positivity

/-! ## The curved rungs on the hyperbolic ball -/

open CurvedPestovStability3D (rayTensor)
open CurvedTensorTomographyGauge3D (symDeriv)
open CurvedPestovTensorTomography3D (sphMeas)

/-- **Rung 1 of AH104 on the hyperbolic ball**: the curved tensor ray transform stability estimate
for `g₀ = e^{2μ}δ` hyperbolic, `Ω = ball 0 ρ`, `0 < ρ < 1/2`, `ρ ≤ R`. -/
theorem exists_tensor_stability_hyp {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2) (hρR : ρ ≤ R)
    {K : Set E3} (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 3 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) →
      ∃ W : Fin 3 → E3 → ℝ, (∀ k, ContDiff ℝ 3 (W k)) ∧
        (∀ k, ∀ x ∈ frontier (ball (0 : E3) ρ), W k x = 0) ∧
        ∫ x in ball (0 : E3) ρ, Real.exp (-hypMu x) *
            ∑ i, ∑ j, (f i j x - symDeriv hypMu W i j x) ^ 2 ≤
          C * ∫ x in ball (0 : E3) ρ, ∫ s, (rayTensor contDiff_hypMu hR f x (s : E3) ^ 2 +
            ‖fderiv ℝ (rayTensor contDiff_hypMu hR f x) (s : E3)‖ ^ 2) ∂sphMeas :=
  CurvedPestovStability3D.exists_tensor_stability contDiff_hypMu hR curvForm_hyp_nonpos
    (contDiff_ballDefining ρ) (convexFoliation_hyp hR ρ) (ball_eq_ballDefining hρ)
    (convex_ball 0 ρ) (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_hyp hR hρ2 hρR) hKc hKρ

/-- `μ = m(x₀)` has no tangential derivative (the hypothesis `hμ1` of the gauge rungs). -/
lemma pd_hypMu_eq_zero (i : Fin 3) (hi : i ≠ 0) (x : E3) :
    CurvedGaugeRigidity3D.pd i hypMu x = 0 := by
  simp only [CurvedGaugeRigidity3D.pd, fderiv_hypMu]
  simp [EuclideanSpace.single, Ne.symm hi]

/-- **Rungs 2a-2d-2 of AH104 on the hyperbolic ball** (quadratic ray rigidity in the semigeodesic
gauge): for every `C₀` there is `ε > 0` such that a symmetric `C¹⁶` tensor `f`, supported in a
compact `K ⊆ ball 0 ρ`, with `f(e₀, ·) = 0`, sixteenth derivatives at most `ε`, and
`0 ≤ I f ≤ C₀ M²` for every `M` bounding its derivatives of order `≤ 2`, vanishes. -/
theorem exists_gauge_rigidity_of_ray_le_hyp {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2)
    (hρR : ρ ≤ R) {K : Set E3} (hKc : IsCompact K) (hKρ : K ⊆ ball 0 ρ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 16 (f i j)) →
      (∀ i j x, f i j x = f j i x) → (∀ i j x, f i j x ≠ 0 → x ∈ K) → (∀ j x, f 0 j x = 0) →
      (∀ i j x, ‖iteratedFDeriv ℝ 16 (f i j) x‖ ≤ ε) →
      (∀ x ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 → 0 ≤ rayTensor contDiff_hypMu hR f x s) →
      (∀ M : ℝ, 0 ≤ M → (∀ i j, ∀ m : ℕ, m ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
        ∀ x ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 → rayTensor contDiff_hypMu hR f x s ≤ C₀ * M ^ 2) →
        ∀ i j x, f i j x = 0 :=
  QuadraticRayRigidity3D.exists_gauge_rigidity_of_ray_le contDiff_hypMu hR pd_hypMu_eq_zero
    curvForm_hyp_nonpos (contDiff_ballDefining ρ) (convexFoliation_hyp hR ρ)
    (ball_eq_ballDefining hρ) (convex_ball 0 ρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_hyp hR hρ2 hρR) hKc hKρ hC₀

end MathlibExt.Analysis.Scattering.HyperbolicBackground3D
