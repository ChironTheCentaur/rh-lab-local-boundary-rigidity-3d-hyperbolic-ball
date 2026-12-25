/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearHypSimple3D
public import MathlibExt.Analysis.Scattering.NearFlatNoConjugate3D

/-!
# No conjugate points near the hyperbolic metric (BR1-Curved, rung R6b)

`G₀ = conformalCometric hypMu` is the hyperbolic metric `(1 + x₀)⁻² δ` on the slab `x₀ > -1/2`.
Main results:

* `metricNoConjugatePointsOn_near_hyp`: for `ρ' < 1/2`, `ρ' < R` there is `δ > 0` such that every
  cometric `G` with `‖D^k (G - G₀)‖ ≤ δ` everywhere (`k ≤ 2`) has no conjugate points on
  `ball 0 ρ'` (`MetricNoConjugatePointsOn`).
* `noConjugateNearHyp`: the same in the shape of the R7 assembly's named input (with the unused
  hypothesis `G = G₀` off `closedBall 0 r`).

Route: compare each `G` Jacobi field with the `G₀` one with the same data.

* C1 `sq_mul_sq_le_of_sqrt_convex`: `f ≥ 0`, `f 0 = f' 0 = 0`, `f'' 0 = 2a²`, `f'' ≥ 0`,
  `(f')² ≤ 2 f f''` give `a² t² ≤ f t` (`√f` is convex with slope `a` at `0`).
* C2 `jacobi_sq_lower_of_curvForm_nonneg`: for `e^{2μ} I` with `curvForm ≥ 0` (`K ≤ 0`),
  `|J(t)|_g ≥ t |D_t J(0)|_g`.
* C3 `metricJacobi_conformal_fst`, `metricJacobi_conformal_sq_lower`, `metricJacobi_hyp_lower`:
  the metric-form Jacobi field of `G₀` from `(0, c)` has `t ‖c‖ ≤ 4 ‖J_x(t)‖` on the slab.
* A `dist_metricFlow_le`: Gronwall gap between the `G`- and `G₀`-trajectories.
* B `norm_metricJacobi_sub_le`: Gronwall gap between the two Jacobi fields, linear in `t`.
* D1 `norm_fderiv_hamField_sub_le`, D2 `exists_fderiv_hamField_bounds`, `norm_sub_metricDir_le`,
  D3 `eq_zero_of_metricJacobi_near_hyp`, then the polar reduction of `NearFlatNoConjugate3D`.

The constant `δ` is not explicit (it comes from compactness bounds for the `G₀` field).
No novelty is claimed for the mathematics; this is the first formalization of it.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NearHypNoConjugate3D

open Real Metric Set Filter Function
open scoped _root_.Topology

/-! ## C1: a quadratic lower bound from convexity of `√f` -/

section SqrtConvex

/-- Slope step: if `f₁` has derivative `2 a²` at `0` with `f₁ 0 = 0`, `f 0 = 0` and `b < a`,
then `b² s² ≤ f s` for all small `s > 0`. -/
lemma exists_sq_mul_sq_le {f f₁ f₂ : ℝ → ℝ} {N a b : ℝ} (hN : 0 < N)
    (hf : ∀ s ∈ Icc 0 N, HasDerivAt f (f₁ s) s) (hf₁ : HasDerivAt f₁ (f₂ 0) 0)
    (hf0 : f 0 = 0) (hf₁0 : f₁ 0 = 0) (hf₂0 : f₂ 0 = 2 * a ^ 2) (hb : 0 ≤ b) (hba : b < a) :
    ∃ s₀ ∈ Ioc 0 N, ∀ s ∈ Icc 0 s₀, b ^ 2 * s ^ 2 ≤ f s := by
  have hlim := hf₁.tendsto_slope_zero_right
  simp only [zero_add, hf₁0, sub_zero, smul_eq_mul] at hlim
  have hlt : 2 * b ^ 2 < f₂ 0 := by rw [hf₂0]; nlinarith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hlim (Ioi_mem_nhds hlt))
  set s₀ := min (ε / 2) N
  have hs₀ : 0 < s₀ := lt_min (by linarith) hN
  have hs₀N : s₀ ≤ N := min_le_right _ _
  have hs₀ε : s₀ < ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨s₀, ⟨hs₀, hs₀N⟩, ?_⟩
  have hmono : MonotoneOn (fun s => f s - b ^ 2 * s ^ 2) (Icc 0 s₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s₀)
      (f' := fun s => f₁ s - 2 * b ^ 2 * s)
      ?_ (fun s hs => ?_) (fun s hs => ?_)
    · intro s hs
      exact ((hf s ⟨hs.1, hs.2.trans hs₀N⟩).sub
        ((hasDerivAt_pow 2 s).const_mul (b ^ 2))).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hs
      have h := (hf s ⟨hs.1.le, hs.2.le.trans hs₀N⟩).sub ((hasDerivAt_pow 2 s).const_mul (b ^ 2))
      convert h.hasDerivWithinAt using 1
      push_cast; ring
    · rw [interior_Icc] at hs
      have hsε : s ∈ ball (0 : ℝ) ε ∩ Ioi 0 := by
        refine ⟨?_, hs.1⟩
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs.1]
        exact hs.2.trans hs₀ε
      have h := hball hsε
      simp only [mem_preimage, mem_Ioi] at h
      have h' : 2 * b ^ 2 * s < f₁ s :=
        calc 2 * b ^ 2 * s < (s⁻¹ * f₁ s) * s := mul_lt_mul_of_pos_right h hs.1
          _ = f₁ s := by field_simp [hs.1.ne']
      change 0 ≤ f₁ s - 2 * b ^ 2 * s
      linarith
  intro s hs
  have h := hmono ⟨le_rfl, hs₀.le⟩ hs hs.1
  simp only [hf0] at h
  linarith

/-- **C1.** If `f` has derivatives `f₁`, `f₂` on `[0, N]` with `f 0 = f₁ 0 = 0`,
`f₂ 0 = 2 a²`, `f₂ ≥ 0` and `f₁² ≤ 2 f f₂`, then `a² t² ≤ f t` on `[0, N]`. -/
theorem sq_mul_sq_le_of_sqrt_convex {f f₁ f₂ : ℝ → ℝ} {N a : ℝ} (hN : 0 < N)
    (hf : ∀ s ∈ Icc 0 N, HasDerivAt f (f₁ s) s) (hf₁ : ∀ s ∈ Icc 0 N, HasDerivAt f₁ (f₂ s) s)
    (hf₂ : ∀ s ∈ Icc 0 N, 0 ≤ f₂ s) (hcs : ∀ s ∈ Icc 0 N, f₁ s ^ 2 ≤ 2 * f s * f₂ s)
    (hf0 : f 0 = 0) (hf₁0 : f₁ 0 = 0) (hf₂0 : f₂ 0 = 2 * a ^ 2) :
    ∀ t ∈ Icc 0 N, a ^ 2 * t ^ 2 ≤ f t := by
  have h0N : (0 : ℝ) ∈ Icc 0 N := ⟨le_rfl, hN.le⟩
  -- `f₁ ≥ 0` and `f` is monotone
  have hmono₁ : MonotoneOn f₁ (Icc 0 N) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 N)
      (fun s hs => (hf₁ s hs).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs; exact (hf₁ s (Ioo_subset_Icc_self hs)).hasDerivWithinAt)
      (fun s hs => by rw [interior_Icc] at hs; exact hf₂ s (Ioo_subset_Icc_self hs))
  have hmono : MonotoneOn f (Icc 0 N) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 N)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs; exact (hf s (Ioo_subset_Icc_self hs)).hasDerivWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        have := hmono₁ h0N (Ioo_subset_Icc_self hs) hs.1.le
        rwa [hf₁0] at this)
  have hfnn : ∀ s ∈ Icc 0 N, 0 ≤ f s := fun s hs => by
    have := hmono h0N hs hs.1; rwa [hf0] at this
  -- reduce to `a ≥ 0`
  wlog ha : 0 ≤ a generalizing a
  · intro t ht
    have := this (a := -a) (by rw [hf₂0]; ring) (by linarith)
    simpa using this t ht
  rcases ha.eq_or_lt with ha0 | ha0
  · intro t ht; rw [← ha0]; simpa using hfnn t ht
  -- positivity of `f` on `(0, N]`
  obtain ⟨s₁, hs₁, hs₁f⟩ := exists_sq_mul_sq_le hN hf (hf₁ 0 h0N) hf0 hf₁0 hf₂0
    (b := a / 2) (by positivity) (by linarith)
  have hpos : ∀ s ∈ Ioc 0 N, 0 < f s := by
    intro s hs
    rcases le_total s s₁ with h | h
    · have := hs₁f s ⟨hs.1.le, h⟩
      have : 0 < (a / 2) ^ 2 * s ^ 2 := by have := hs.1; positivity
      linarith
    · have h1 := hs₁f s₁ ⟨hs₁.1.le, le_rfl⟩
      have h2 := hmono ⟨hs₁.1.le, hs₁.2⟩ ⟨hs.1.le, hs.2⟩ h
      have : 0 < (a / 2) ^ 2 * s₁ ^ 2 := by have := hs₁.1; positivity
      linarith
  -- `√f` is convex on `[0, N]`
  have hconv : ConvexOn ℝ (Icc 0 N) fun s => √(f s) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 N)
      (fun s hs => (hf s hs).continuousAt.sqrt.continuousWithinAt)
      (f' := fun s => f₁ s / (2 * √(f s)))
      (f'' := fun s => (f₂ s * (2 * √(f s)) - f₁ s * (2 * (f₁ s / (2 * √(f s))))) /
        (2 * √(f s)) ^ 2) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs ⊢
      exact ((hf s (Ioo_subset_Icc_self hs)).sqrt (hpos s ⟨hs.1, hs.2.le⟩).ne').hasDerivWithinAt
    · rw [interior_Icc] at hs ⊢
      have hs' := Ioo_subset_Icc_self hs
      have hfs := hpos s ⟨hs.1, hs.2.le⟩
      have hr : HasDerivAt (fun s => 2 * √(f s)) (2 * (f₁ s / (2 * √(f s)))) s :=
        ((hf s hs').sqrt hfs.ne').const_mul 2
      exact ((hf₁ s hs').div hr (by positivity)).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hs' := Ioo_subset_Icc_self hs
      have hfs := hpos s ⟨hs.1, hs.2.le⟩
      have hr : 0 < √(f s) := Real.sqrt_pos.2 hfs
      have hrr : √(f s) ^ 2 = f s := Real.sq_sqrt hfs.le
      apply div_nonneg _ (sq_nonneg _)
      have hnum : f₂ s * (2 * √(f s)) - f₁ s * (2 * (f₁ s / (2 * √(f s)))) =
          (2 * f s * f₂ s - f₁ s ^ 2) / √(f s) := by
        field_simp
        rw [hrr]
      rw [hnum]
      exact div_nonneg (by linarith [hcs s hs']) hr.le
  -- slopes of `√f` from `0` increase, and are eventually `≥ b` for each `b < a`
  intro t ht
  rcases ht.1.eq_or_lt with ht0 | ht0
  · rw [← ht0, hf0]; simp
  have hkey : a * t ≤ √(f t) := by
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    rcases lt_or_ge c 0 with hc0 | hc0
    · exact hc0.le.trans (Real.sqrt_nonneg _)
    set b := c / t
    have hb0 : 0 ≤ b := div_nonneg hc0 ht0.le
    have hba : b < a := (div_lt_iff₀ ht0).2 hc
    obtain ⟨s₀, hs₀, hs₀f⟩ := exists_sq_mul_sq_le hN hf (hf₁ 0 h0N) hf0 hf₁0 hf₂0 hb0 hba
    set s := min s₀ t
    have hs : 0 < s := lt_min hs₀.1 ht0
    have hst : s ≤ t := min_le_right _ _
    have hbs : b * s ≤ √(f s) := by
      have h := hs₀f s ⟨hs.le, min_le_left _ _⟩
      rw [← mul_pow] at h
      calc b * s = √((b * s) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √(f s) := Real.sqrt_le_sqrt h
    have hsN : s ∈ Icc 0 N := ⟨hs.le, hst.trans ht.2⟩
    have hsec : (√(f s) - √(f 0)) / (s - 0) ≤ (√(f t) - √(f 0)) / (t - 0) := by
      rcases hst.eq_or_lt with h | h
      · rw [h]
      exact hconv.secant_mono h0N hsN ht hs.ne' ht0.ne' hst
    simp only [hf0, Real.sqrt_zero, sub_zero] at hsec
    have h1 : b ≤ √(f s) / s := (le_div_iff₀ hs).2 hbs
    have h2 : b ≤ √(f t) / t := h1.trans hsec
    have := (le_div_iff₀ ht0).1 h2
    calc c = b * t := by simp only [b]; field_simp
      _ ≤ √(f t) := this
  have hsq := pow_le_pow_left₀ (by positivity) hkey 2
  rw [Real.sq_sqrt (hfnn t ht), mul_pow] at hsq
  exact hsq

end SqrtConvex

/-! ## C2: Jacobi fields of a conformal metric with `K ≤ 0` grow at least linearly -/

section ConformalLower

open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D
open scoped RealInnerProductSpace

variable {d : ℕ} {μ : Ed d → ℝ}

/-- `‖J‖²_g' = 2 e^{2μ} ⟪J, D_t J⟫`. -/
lemma jacobiNormDeriv_eq (x v j w : Ed d) :
    jacobiNormDeriv μ x v j w = 2 * Real.exp (2 * μ x) *
      ⟪j, w + fderiv ℝ μ x v • j + fderiv ℝ μ x j • v - ⟪v, j⟫ • gradient μ x⟫ := by
  have hG : ⟪j, gradient μ x⟫ = fderiv ℝ μ x j := by
    rw [real_inner_comm]; exact inner_gradient μ x j
  unfold jacobiNormDeriv
  simp only [inner_add_right, inner_sub_right, inner_smul_right, hG, real_inner_self_eq_norm_sq]
  rw [real_inner_comm v j]
  ring

/-- **C2.** Along a geodesic of `e^{2μ} I` with `curvForm ≥ 0`, a Jacobi field with `J 0 = 0`
has `e^{2μ(X 0)} ‖W 0‖² t² ≤ e^{2μ(X t)} ‖J t‖²` on `[0, N]`: `|J(t)|_g ≥ t |D_t J(0)|_g`. -/
theorem jacobi_sq_lower_of_curvForm_nonneg (hμ : ContDiff ℝ 3 μ) {X V J W : ℝ → Ed d} {N : ℝ}
    (hN : 0 < N) (hX : ∀ s ∈ Icc 0 N, HasDerivAt X (V s) s)
    (hV : ∀ s ∈ Icc 0 N, HasDerivAt V (conformalSpray μ (X s, V s)).2 s)
    (hJ : ∀ s ∈ Icc 0 N, HasDerivAt J (W s) s)
    (hW : ∀ s ∈ Icc 0 N, HasDerivAt W (fderiv ℝ (conformalSpray μ) (X s, V s) (J s, W s)).2 s)
    (hK : ∀ s ∈ Icc 0 N, 0 ≤ curvForm μ (X s) (J s) (V s)) (hJ0 : J 0 = 0) :
    ∀ t ∈ Icc 0 N, Real.exp (2 * μ (X 0)) * ‖W 0‖ ^ 2 * t ^ 2 ≤
      Real.exp (2 * μ (X t)) * ‖J t‖ ^ 2 := by
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (by norm_num)
  set D : ℝ → Ed d := fun s => W s + fderiv ℝ μ (X s) (V s) • J s +
    fderiv ℝ μ (X s) (J s) • V s - ⟪V s, J s⟫ • gradient μ (X s)
  have key := sq_mul_sq_le_of_sqrt_convex hN
    (f := fun s => Real.exp (2 * μ (X s)) * ‖J s‖ ^ 2)
    (f₁ := fun s => jacobiNormDeriv μ (X s) (V s) (J s) (W s))
    (f₂ := fun s => 2 * Real.exp (2 * μ (X s)) * (‖D s‖ ^ 2 + curvForm μ (X s) (J s) (V s)))
    (a := Real.exp (μ (X 0)) * ‖W 0‖)
    (fun s hs => hasDerivAt_jacobiNorm hμ2 (hX s hs) (hJ s hs))
    (fun s hs => hasDerivAt_jacobiNormDeriv hμ (hX s hs) (hV s hs) (hJ s hs) (hW s hs))
    (fun s hs => by have := hK s hs; positivity)
    (fun s hs => by
      have hcs := abs_real_inner_le_norm (J s) (D s)
      have hK' := hK s hs
      have he := Real.exp_pos (2 * μ (X s))
      rw [jacobiNormDeriv_eq]
      have h1 : ⟪J s, D s⟫ ^ 2 ≤ ‖J s‖ ^ 2 * ‖D s‖ ^ 2 := by
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      have h2 : 0 ≤ ‖J s‖ ^ 2 * curvForm μ (X s) (J s) (V s) := by positivity
      have h3 : (2 * Real.exp (2 * μ (X s)) * ⟪J s, D s⟫) ^ 2 =
          4 * Real.exp (2 * μ (X s)) ^ 2 * ⟪J s, D s⟫ ^ 2 := by ring
      change (2 * Real.exp (2 * μ (X s)) * ⟪J s, D s⟫) ^ 2 ≤ _
      rw [h3]
      have he2 : 0 ≤ Real.exp (2 * μ (X s)) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 he2, mul_nonneg he2 h2])
    (by simp [hJ0]) (by simp [jacobiNormDeriv, hJ0])
    (by
      simp only [D, hJ0, curvForm, map_zero, smul_zero, add_zero, inner_zero_right, zero_smul,
        sub_zero, norm_zero, inner_zero_left, zero_apply]
      rw [mul_pow, ← Real.exp_nat_mul]
      push_cast; ring_nf)
  intro t ht
  have h := key t ht
  rw [mul_pow, ← Real.exp_nat_mul] at h
  push_cast at h
  convert h using 2

end ConformalLower

/-! ## C3: the bridge to the metric-form Jacobi field of `conformalCometric μ` -/

section Bridge

open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open scoped RealInnerProductSpace

variable {d : ℕ} {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

include hμ in
/-- The position part of the metric Jacobi field of `conformalCometric μ` from `(p, θ)` with
data `(0, c)` is the position part of the conformal Jacobi field from `(p, e^{-2μ p} θ)` with
data `(0, e^{-2μ p} c)`. -/
lemma metricJacobi_conformal_fst (p θ c : Ed d) (t : ℝ) :
    (metricJacobi (isCometric_conformal hμ) hR p θ c t).1 =
      (fderiv ℝ (φ t) (p, Real.exp (-2 * μ p) • θ) (0, Real.exp (-2 * μ p) • c)).1 := by
  set e := Real.exp (-2 * μ p)
  set q0 : Phase d := (p, e • θ)
  have hL : HasDerivAt (fun u : ℝ => ((p, θ + u • c) : Phase d)) ((0 : Ed d), c) 0 :=
    (hasDerivAt_const 0 p).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const c |>.const_add θ
      |>.congr_deriv (by simp))
  have hL' : HasDerivAt (fun u : ℝ => q0 + u • ((0 : Ed d), e • c)) ((0 : Ed d), e • c) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : Ed d), e • c)).const_add q0 |>.congr_deriv
      (by simp)
  have h1 := ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp _
    (differentiableAt_metricFlow (isCometric_conformal hμ) hR t (p, θ)).hasFDerivAt
    ).comp_hasDerivAt_of_eq 0 hL (by simp)
  have h2 := ((ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp _
    ((differentiable_conformalGeodesicFlow hμ hR t) q0).hasFDerivAt).comp_hasDerivAt_of_eq 0 hL'
    (by simp)
  have hfun : (fun u : ℝ => (metricFlow (isCometric_conformal hμ) hR t (p, θ + u • c)).1) =
      fun u : ℝ => (φ t (q0 + u • ((0 : Ed d), e • c))).1 := by
    funext u
    have hm : toMomentum μ (q0 + u • ((0 : Ed d), e • c)) = (p, θ + u • c) := by
      simp only [toMomentum, q0, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero, add_zero, smul_add, smul_smul]
      have : Real.exp (2 * μ p) * e = 1 := by
        rw [← Real.exp_add]; simp
      rw [mul_comm u, ← mul_assoc, this, one_mul, one_smul]
    rw [← hm, ← toMomentum_conformalGeodesicFlow hμ hR]
    rfl
  have h1' : HasDerivAt (fun u : ℝ => (metricFlow (isCometric_conformal hμ) hR t (p, θ + u • c)).1)
      (metricJacobi (isCometric_conformal hμ) hR p θ c t).1 0 := by
    rw [metricJacobi_eq_fderiv]; exact h1
  rw [hfun] at h1'
  exact h1'.unique h2

include hμ in
/-- **C3.** For `G₀ = conformalCometric μ` along a unit trajectory from `(p, θ)` that stays in
`ball 0 R` on `[0, N]` where `curvForm μ ≥ 0`, the metric Jacobi field with data `(0, c)` has
`e^{-2μ p} ‖c‖² t² ≤ e^{2μ(x t)} ‖J_x(t)‖²` on `[0, N]`. -/
theorem metricJacobi_conformal_sq_lower {p θ c : Ed d}
    (hθ : metricHam (conformalCometric μ) (p, θ) = 1 / 2) {N : ℝ} (hN : 0 < N)
    (hlt : ∀ s ∈ Icc 0 N, ‖(metricFlow (isCometric_conformal hμ) hR s (p, θ)).1‖ < R)
    (hK : ∀ s ∈ Icc 0 N, ∀ X Y : Ed d,
      0 ≤ curvForm μ (metricFlow (isCometric_conformal hμ) hR s (p, θ)).1 X Y) :
    ∀ t ∈ Icc 0 N, Real.exp (-2 * μ p) * ‖c‖ ^ 2 * t ^ 2 ≤
      Real.exp (2 * μ (metricFlow (isCometric_conformal hμ) hR t (p, θ)).1) *
        ‖(metricJacobi (isCometric_conformal hμ) hR p θ c t).1‖ ^ 2 := by
  have hμ3 : ContDiff ℝ 3 μ := hμ.of_le (WithTop.coe_le_coe.2 le_top)
  have hμ2 : ContDiff ℝ 2 μ := hμ.of_le (WithTop.coe_le_coe.2 le_top)
  set e := Real.exp (-2 * μ p)
  set q0 : Phase d := (p, e • θ)
  have hq : toMomentum μ q0 = (p, θ) := by
    simp only [toMomentum, q0, smul_smul, e]
    rw [← Real.exp_add, show 2 * μ p + -2 * μ p = 0 by ring, Real.exp_zero, one_smul]
  have hE : conformalEnergy μ q0 = 1 := by
    have h' := metricHam_toMomentum (μ := μ) q0
    rw [hq, hθ] at h'
    linarith
  have hEs : ∀ s, conformalEnergy μ (φ s q0) = 1 := fun s => by
    rw [conformalGeodesicFlow_energy, hE]
  have hpos : ∀ s, (metricFlow (isCometric_conformal hμ) hR s (p, θ)).1 = (φ s q0).1 := by
    intro s
    rw [← hq, ← toMomentum_conformalGeodesicFlow hμ hR]
    rfl
  have hlt' : ∀ s ∈ Icc 0 N, ‖(φ s q0).1‖ < R := fun s hs => by rw [← hpos]; exact hlt s hs
  have hband : ∀ s ∈ Icc 0 N, fderiv ℝ (cutoffField μ hR) (φ s q0) =
      fderiv ℝ (conformalSpray μ) (φ s q0) := fun s hs =>
    fderiv_cutoffField_eq_spray hμ hR (hlt' s hs) (by rw [hEs]; norm_num)
  set Y : ℝ → Phase d := fun s => fderiv ℝ (φ s) q0 (0, e • c) with hYdef
  have hYd : ∀ s ∈ Icc 0 N, HasDerivAt Y
      (fderiv ℝ (conformalSpray μ) (φ s q0) (Y s)) s := fun s hs => by
    rw [← hband s hs]; exact hasDerivAt_jacobi hμ hR q0 (0, e • c) s
  have hY0 : Y 0 = (0, e • c) := fderiv_flow_zero_apply hμ hR q0 (0, e • c)
  have hgeo : ∀ s ∈ Icc 0 N, HasDerivAt (fun s => (φ s q0).1) (φ s q0).2 s ∧
      HasDerivAt (fun s => (φ s q0).2) (conformalSpray μ ((φ s q0).1, (φ s q0).2)).2 s :=
    fun s hs => by
      obtain ⟨-, h1, h2, -⟩ := conformalGeodesicFlow_isGeodesic hμ hR hE (hlt' s hs).le
      exact ⟨h1, h2⟩
  have hJd : ∀ s ∈ Icc 0 N, HasDerivAt (fun s => (Y s).1) (Y s).2 s := fun s hs => by
    have := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt s (hYd s hs)
    convert this using 1
    · rfl
    · rw [fderiv_conformalSpray_apply hμ2]; rfl
  have hWd : ∀ s ∈ Icc 0 N, HasDerivAt (fun s => (Y s).2)
      (fderiv ℝ (conformalSpray μ) ((φ s q0).1, (φ s q0).2) ((Y s).1, (Y s).2)).2 s :=
    fun s hs => (ContinuousLinearMap.snd ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt s (hYd s hs)
  have key := jacobi_sq_lower_of_curvForm_nonneg hμ3 hN (fun s hs => (hgeo s hs).1)
    (fun s hs => (hgeo s hs).2) hJd hWd
    (fun s hs => by rw [← hpos]; exact hK s hs _ _) (by simp [hY0])
  intro t ht
  have h := key t ht
  rw [hpos, metricJacobi_conformal_fst hμ hR]
  simp only [hY0, conformalGeodesicFlow_zero, q0] at h
  refine le_of_eq_of_le ?_ h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
  rw [show ((2 : ℕ) : ℝ) * (-2 * μ p) = -4 * μ p by push_cast; ring]
  have : Real.exp (2 * μ p) * Real.exp (-4 * μ p) = Real.exp (-2 * μ p) := by
    rw [← Real.exp_add]; ring_nf
  rw [show e = Real.exp (-2 * μ p) from rfl, ← this]; ring

end Bridge

/-! ## C3 for the hyperbolic background: `‖J_x(t)‖ ≥ t ‖c‖ / 4` on the slab -/

section HypLower

open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.HyperbolicSimple3D
open MathlibExt.Analysis.Scattering.NearHypSimple3D

local notation "E3" => Ed 3
local notation "G₀" => conformalCometric hypMu

variable {R : ℝ} (hR : 0 < R)

/-- **The `G₀` Jacobi field grows linearly.** Along a `G₀`-unit trajectory from `(p, θ)` that stays
in `ball 0 R` and in the slab `x₀ > -1/2` on `[0, N]`, the Jacobi field with data `(0, c)` has
`t ‖c‖ ≤ 4 ‖J_x(t)‖` on `[0, N]`. -/
theorem metricJacobi_hyp_lower {p θ c : E3} (hθ : metricHam G₀ (p, θ) = 1 / 2) {N : ℝ}
    (hN : 0 < N)
    (hlt : ∀ s ∈ Icc 0 N, ‖(metricFlow (isCometric_conformal contDiff_hypMu) hR s (p, θ)).1‖ < R)
    (hslab : ∀ s ∈ Icc 0 N,
      -1 / 2 < (metricFlow (isCometric_conformal contDiff_hypMu) hR s (p, θ)).1 0) :
    ∀ t ∈ Icc 0 N, t * ‖c‖ ≤
      4 * ‖(metricJacobi (isCometric_conformal contDiff_hypMu) hR p θ c t).1‖ := by
  intro t ht
  have h := metricJacobi_conformal_sq_lower contDiff_hypMu hR (c := c) hθ hN hlt
    (fun s hs X Y => curvForm_conf_hyp_nonneg (hslab s hs) X Y) t ht
  set x := (metricFlow (isCometric_conformal contDiff_hypMu) hR t (p, θ)).1
  set J := (metricJacobi (isCometric_conformal contDiff_hypMu) hR p θ c t).1
  have hx : -1 / 2 < x 0 := hslab t ht
  have hp : -1 / 2 < p 0 := by
    have := hslab 0 ⟨le_rfl, hN.le⟩
    rwa [metricFlow_zero] at this
  rw [exp_neg_two_hypMu hp.le, show 2 * hypMu x = -(-2 * hypMu x) by ring, Real.exp_neg,
    exp_neg_two_hypMu hx.le] at h
  have hx1 : 0 < 1 + x 0 := by linarith
  have hp1 : 1 / 2 < 1 + p 0 := by linarith
  have h2 : (1 + x 0) ^ 2 * ((1 + p 0) ^ 2 * ‖c‖ ^ 2 * t ^ 2) ≤ ‖J‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h (sq_nonneg (1 + x 0))
    have hne : (1 + x 0) ^ 2 ≠ 0 := by positivity
    rw [← mul_assoc ((1 + x 0) ^ 2) ((1 + x 0) ^ 2)⁻¹, mul_inv_cancel₀ hne, one_mul] at this
    linarith
  have h3 : (t * ‖c‖ / 4) ^ 2 ≤ ‖J‖ ^ 2 := by
    have hxp : 1 / 4 ≤ (1 + x 0) * (1 + p 0) := by nlinarith
    have hq : (t * ‖c‖ / 4) ^ 2 ≤ ((1 + x 0) * (1 + p 0)) ^ 2 * (t * ‖c‖) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hxp 2
      have h0 : 0 ≤ (t * ‖c‖) ^ 2 := sq_nonneg _
      nlinarith
    nlinarith
  have := pow_le_pow_iff_left₀ (by have := ht.1; positivity) (norm_nonneg J) two_ne_zero |>.1 h3
  linarith

end HypLower

/-! ## A: the flow gap between two cometrics -/

section FlowGap

open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open scoped RealInnerProductSpace NNReal

/-- `gronwallBound δ K ε t ≤ (δ + ε t) e^{K t}` for `K, ε ≥ 0`. -/
lemma gronwallBound_le_exp {δ K ε t : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε t ≤ (δ + ε * t) * Real.exp (K * t) := by
  rcases hK.eq_or_lt with h0 | hpos
  · rw [← h0, gronwallBound_K0]; simp
  rw [gronwallBound_of_K_ne_0 hpos.ne']
  have he : Real.exp (K * t) - 1 ≤ K * t * Real.exp (K * t) := by
    have h1 := Real.add_one_le_exp (-(K * t))
    have h2 : Real.exp (-(K * t)) * Real.exp (K * t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (K * t)]
  have : ε / K * (Real.exp (K * t) - 1) ≤ ε * t * Real.exp (K * t) := by
    calc ε / K * (Real.exp (K * t) - 1) ≤ ε / K * (K * t * Real.exp (K * t)) := by
          gcongr
      _ = ε * t * Real.exp (K * t) := by field_simp
  simp only; nlinarith

variable {d : ℕ} {G G' : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (hG' : IsCometric G')

include hG hG' in
/-- `‖X_{H_G}(q) - X_{H_{G'}}(q)‖ ≤ δ ‖ξ‖ + δ ‖ξ‖²` when `G - G'` and its derivative are
`δ`-small at `x`. -/
lemma norm_hamField_sub_le (q : Phase d) {δ : ℝ} (h0 : ‖G q.1 - G' q.1‖ ≤ δ)
    (h1 : ‖fderiv ℝ (fun y => G y - G' y) q.1‖ ≤ δ) :
    ‖hamField (metricHam G) q - hamField (metricHam G') q‖ ≤ δ * ‖q.2‖ + δ * ‖q.2‖ ^ 2 := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h0
  have hξ := norm_nonneg q.2
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · simp only [Prod.fst_sub, hamField, momGrad_metricHam hG, momGrad_metricHam hG']
    have : G q.1 q.2 - G' q.1 q.2 = (G q.1 - G' q.1) q.2 := by simp
    rw [this]
    refine ((G q.1 - G' q.1).le_opNorm q.2).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right h0 hξ]
  · simp only [Prod.snd_sub, hamField, neg_sub_neg]
    set P := posGrad (metricHam G') q - posGrad (metricHam G) q
    have hP : ∀ a, ⟪P, a⟫ = -(1 / 2 * ⟪q.2, fderiv ℝ (fun y => G y - G' y) q.1 a q.2⟫) := by
      intro a
      simp only [P, inner_sub_left]
      rw [NearHypSimple3D.inner_posGrad_eq_add hG hG' q a]; ring
    have hsq : ‖P‖ ^ 2 ≤ ‖P‖ * (1 / 2 * δ * ‖q.2‖ ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, hP]
      have hA := abs_real_inner_le_norm q.2 (fderiv ℝ (fun y => G y - G' y) q.1 P q.2)
      have hB : ‖fderiv ℝ (fun y => G y - G' y) q.1 P q.2‖ ≤ δ * ‖P‖ * ‖q.2‖ := by
        refine ((fderiv ℝ (fun y => G y - G' y) q.1).le_opNorm₂ P q.2).trans ?_
        gcongr
      have := neg_abs_le ⟪q.2, fderiv ℝ (fun y => G y - G' y) q.1 P q.2⟫
      nlinarith [mul_le_mul_of_nonneg_left hB hξ]
    have hB0 : 0 ≤ 1 / 2 * δ * ‖q.2‖ ^ 2 := by positivity
    have hPb : ‖P‖ ≤ 1 / 2 * δ * ‖q.2‖ ^ 2 := by
      rcases (norm_nonneg P).eq_or_lt with h | h
      · rw [← h]; exact hB0
      · nlinarith
    nlinarith [mul_nonneg hδ hξ]

variable {R : ℝ} (hR : 0 < R)

include hG hG' in
/-- **A.** If the `G`-trajectory from `q` stays in `closedBall 0 R` on the `G'`-band up to `N` and
`‖X_{H_G} - X_{H_{G'}}‖ ≤ ε` along it, it stays `gronwallBound`-close to the `G'`-trajectory from
any `q'`, `K` a Lipschitz constant of the cut-off `G'` field. -/
theorem dist_metricFlow_le {K : ℝ≥0}
    (hK : LipschitzWith K (hamCutoffField (metricHam G') hR)) {q q' : Phase d}
    (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {N ε : ℝ}
    (hball : ∀ t ∈ Icc 0 N, ‖(metricFlow hG hR t q).1‖ ≤ R)
    (hband : ∀ t ∈ Icc 0 N, metricHam G' (metricFlow hG hR t q) ∈ Icc (3 / 8 : ℝ) (5 / 8))
    (hε : ∀ t ∈ Icc 0 N, ‖hamField (metricHam G) (metricFlow hG hR t q) -
      hamField (metricHam G') (metricFlow hG hR t q)‖ ≤ ε) :
    ∀ t ∈ Icc 0 N, dist (metricFlow hG hR t q) (metricFlow hG' hR t q') ≤
      gronwallBound (dist q q') K ε t := by
  have hf : ∀ t ∈ Icc 0 N, HasDerivAt (fun s => metricFlow hG hR s q)
      (hamField (metricHam G) (metricFlow hG hR t q)) t := fun t ht =>
    hamFlow_hasDerivAt_field _ hR (isCoerciveOn_metricHam hG R) hq (hball t ht)
  have hg : ∀ t, HasDerivAt (fun s => metricFlow hG' hR s q')
      (hamCutoffField (metricHam G') hR (metricFlow hG' hR t q')) t := fun t =>
    hamFlow_hasDerivAt _ hR (isCoerciveOn_metricHam hG' R) q' t
  have h := dist_le_of_approx_trajectories_ODE (v := fun _ => hamCutoffField (metricHam G') hR)
    (a := 0) (b := N) (εf := ε) (εg := 0) (δ := dist q q') (fun _ => hK)
    (f := fun s => metricFlow hG hR s q) (g := fun s => metricFlow hG' hR s q')
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      rw [hamCutoffField_eq_field _ hR (hball t ht') (hband t ht'), dist_eq_norm]
      exact hε t ht')
    (fun t _ => (hg t).continuousAt.continuousWithinAt)
    (fun t _ => (hg t).hasDerivWithinAt)
    (fun t _ => by simp)
    (by simp [metricFlow_zero])
  intro t ht
  simpa using h t ht

end FlowGap

/-! ## B: the Jacobi gap -/

section JacobiGap

open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

variable {d : ℕ} {G G' : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (hG' : IsCometric G')
  {R : ℝ} (hR : 0 < R)

include hG hG' in
/-- **B.** Jacobi fields with the same data `(0, c)` along a `G`-trajectory from `(p, θ)` and a
`G'`-trajectory from `(p, θ')`, both in `closedBall 0 R` on their bands up to `N`, with
`‖DX_{H_{G'}}‖ ≤ K₁` along the second and the two linearisations `η`-close, differ by at most
`η ‖c‖ t e^{(2K₁ + η) N}` at `t ∈ [0, N]`. -/
theorem norm_metricJacobi_sub_le {p θ θ' c : Ed d}
    (hq : metricHam G (p, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8))
    (hq' : metricHam G' (p, θ') ∈ Icc (3 / 8 : ℝ) (5 / 8)) {N K₁ η : ℝ} (hK₁ : 0 ≤ K₁)
    (hη : 0 ≤ η)
    (hball : ∀ t ∈ Icc 0 N, ‖(metricFlow hG hR t (p, θ)).1‖ ≤ R)
    (hball' : ∀ t ∈ Icc 0 N, ‖(metricFlow hG' hR t (p, θ')).1‖ ≤ R)
    (hA₀ : ∀ t ∈ Icc 0 N,
      ‖fderiv ℝ (hamField (metricHam G')) (metricFlow hG' hR t (p, θ'))‖ ≤ K₁)
    (hAd : ∀ t ∈ Icc 0 N, ‖fderiv ℝ (hamField (metricHam G)) (metricFlow hG hR t (p, θ)) -
      fderiv ℝ (hamField (metricHam G')) (metricFlow hG' hR t (p, θ'))‖ ≤ η) :
    ∀ t ∈ Icc 0 N, ‖metricJacobi hG hR p θ c t - metricJacobi hG' hR p θ' c t‖ ≤
      η * ‖c‖ * t * Real.exp ((2 * K₁ + η) * N) := by
  set J := metricJacobi hG hR p θ c
  set J' := metricJacobi hG' hR p θ' c
  set A : ℝ → Phase d →L[ℝ] Phase d := fun t =>
    fderiv ℝ (hamField (metricHam G)) (metricFlow hG hR t (p, θ))
  set A₀ : ℝ → Phase d →L[ℝ] Phase d := fun t =>
    fderiv ℝ (hamField (metricHam G')) (metricFlow hG' hR t (p, θ'))
  have hJ : ∀ t ∈ Icc 0 N, HasDerivAt J (A t (J t)) t := fun t ht =>
    hasDerivAt_metricJacobi hG hR hq (hball t ht)
  have hJ' : ∀ t ∈ Icc 0 N, HasDerivAt J' (A₀ t (J' t)) t := fun t ht =>
    hasDerivAt_metricJacobi hG' hR hq' (hball' t ht)
  have hc : ‖((0 : Ed d), c)‖ = ‖c‖ := by simp [Prod.norm_def]
  -- `‖J'‖ ≤ ‖c‖ e^{K₁ t}`
  have hJ'b : ∀ t ∈ Icc 0 N, ‖J' t‖ ≤ ‖c‖ * Real.exp (K₁ * N) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := N) (K := K₁) (ε := 0)
      (δ := ‖c‖) (f := J') (f' := fun t => A₀ t (J' t))
      (fun t ht => (hJ' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hJ' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp only [J', metricJacobi_zero, hc, le_refl])
      (fun t ht => by
        rw [add_zero]
        exact ((A₀ t).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hA₀ t (Ico_subset_Icc_self ht)) (norm_nonneg _)))
    intro t ht
    have h1 := h t ht
    rw [sub_zero, gronwallBound_ε0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left ht.2 hK₁
  -- the gap
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := N) (K := K₁ + η)
    (ε := η * (‖c‖ * Real.exp (K₁ * N))) (δ := 0) (f := fun t => J t - J' t)
    (f' := fun t => A t (J t) - A₀ t (J' t))
    (fun t ht => ((hJ t ht).sub (hJ' t ht)).continuousAt.continuousWithinAt)
    (fun t ht => ((hJ t (Ico_subset_Icc_self ht)).sub
      (hJ' t (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (by simp [J, J', metricJacobi_zero])
    (fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      have hsplit : A t (J t) - A₀ t (J' t) = A₀ t (J t - J' t) + (A t - A₀ t) (J t) := by
        simp only [map_sub, sub_apply]; abel
      rw [hsplit]
      have e1 : ‖A₀ t (J t - J' t)‖ ≤ K₁ * ‖J t - J' t‖ :=
        ((A₀ t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA₀ t ht') (norm_nonneg _))
      have e2 : ‖(A t - A₀ t) (J t)‖ ≤ η * ‖J t‖ :=
        ((A t - A₀ t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hAd t ht') (norm_nonneg _))
      have e3 : ‖J t‖ ≤ ‖J t - J' t‖ + ‖c‖ * Real.exp (K₁ * N) := by
        have := hJ'b t ht'
        have h3 : ‖J t‖ ≤ ‖J t - J' t‖ + ‖J' t‖ := by
          calc ‖J t‖ = ‖(J t - J' t) + J' t‖ := by rw [sub_add_cancel]
            _ ≤ _ := norm_add_le _ _
        linarith
      have := mul_le_mul_of_nonneg_left e3 hη
      calc ‖A₀ t (J t - J' t) + (A t - A₀ t) (J t)‖ ≤ K₁ * ‖J t - J' t‖ + η * ‖J t‖ :=
            (norm_add_le _ _).trans (add_le_add e1 e2)
        _ ≤ (K₁ + η) * ‖J t - J' t‖ + η * (‖c‖ * Real.exp (K₁ * N)) := by nlinarith)
  intro t ht
  have h1 := h t ht
  rw [sub_zero] at h1
  have h2 := gronwallBound_le_exp (δ := 0) (t := t) (by linarith : 0 ≤ K₁ + η)
    (by positivity : 0 ≤ η * (‖c‖ * Real.exp (K₁ * N)))
  refine h1.trans (h2.trans ?_)
  rw [zero_add]
  have hexp : Real.exp (K₁ * N) * Real.exp ((K₁ + η) * t) ≤ Real.exp ((2 * K₁ + η) * N) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := ht.2; have := ht.1
    nlinarith
  have h0 : 0 ≤ η * ‖c‖ * t := by have := ht.1; positivity
  calc η * (‖c‖ * Real.exp (K₁ * N)) * t * Real.exp ((K₁ + η) * t) =
      η * ‖c‖ * t * (Real.exp (K₁ * N) * Real.exp ((K₁ + η) * t)) := by ring
    _ ≤ η * ‖c‖ * t * Real.exp ((2 * K₁ + η) * N) := mul_le_mul_of_nonneg_left hexp h0

end JacobiGap

/-! ## D1: the linearised fields of two nearby cometrics -/

section FieldGap

open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open scoped RealInnerProductSpace

variable {d : ℕ} {G G' : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (hG' : IsCometric G')

include hG hG' in
lemma fderiv_fderiv_sub_apply (x a b : Ed d) :
    fderiv ℝ (fderiv ℝ G) x a b =
      fderiv ℝ (fderiv ℝ G') x a b + fderiv ℝ (fderiv ℝ (fun y => G y - G' y)) x a b := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ G) := hG.smooth.fderiv_right (by simp)
  have h1' : ContDiff ℝ 1 (fderiv ℝ G') := hG'.smooth.fderiv_right (by simp)
  have hE : fderiv ℝ (fun y => G y - G' y) = fun y => fderiv ℝ G y - fderiv ℝ G' y := by
    funext y
    exact fderiv_sub (hG.smooth.differentiable (by simp) y) (hG'.smooth.differentiable (by simp) y)
  have hs := ((h1.differentiable one_ne_zero) x).hasFDerivAt.fun_sub
    ((h1'.differentiable one_ne_zero) x).hasFDerivAt
  rw [hE, hs.fderiv]
  change _ = _ + ((fderiv ℝ (fderiv ℝ G) x a - fderiv ℝ (fderiv ℝ G') x a) b)
  rw [sub_apply]; abel

include hG hG' in
/-- **D1.** `‖DX_{H_G}(q) - DX_{H_{G'}}(q)‖ ≤ δ (1 + ‖ξ‖)²` when `G - G'` is `C²`-small at `x`. -/
theorem norm_fderiv_hamField_sub_le (q : Phase d) {δ : ℝ}
    (h0 : ‖G q.1 - G' q.1‖ ≤ δ) (h1 : ‖fderiv ℝ (fun y => G y - G' y) q.1‖ ≤ δ)
    (h2 : ∀ a e w, ‖fderiv ℝ (fderiv ℝ (fun y => G y - G' y)) q.1 a e w‖ ≤ δ * ‖a‖ * ‖e‖ * ‖w‖) :
    ‖fderiv ℝ (hamField (metricHam G)) q - fderiv ℝ (hamField (metricHam G')) q‖ ≤
      δ * (1 + ‖q.2‖) ^ 2 := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h0
  have hξ := norm_nonneg q.2
  have hD1 : fderiv ℝ G q.1 - fderiv ℝ G' q.1 = fderiv ℝ (fun y => G y - G' y) q.1 :=
    (fderiv_sub (hG.smooth.differentiable (by simp) q.1)
      (hG'.smooth.differentiable (by simp) q.1)).symm
  set E1 := fderiv ℝ (fun y => G y - G' y) q.1
  set E2 := fderiv ℝ (fderiv ℝ (fun y => G y - G' y)) q.1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hv2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  have hv := norm_nonneg v
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · -- position part: `E1[a] ξ + (G - G') w`
    have he : ((fderiv ℝ (hamField (metricHam G)) q - fderiv ℝ (hamField (metricHam G')) q) v).1 =
        E1 v.1 q.2 + (G q.1 - G' q.1) v.2 := by
      simp only [sub_apply, Prod.fst_sub]
      rw [NearFlatNoConjugate3D.fderiv_hamField_fst hG,
        NearFlatNoConjugate3D.fderiv_hamField_fst hG',
        ← hD1]
      simp only [sub_apply]; abel
    rw [he]
    have t1 : ‖E1 v.1 q.2‖ ≤ δ * ‖v.1‖ * ‖q.2‖ :=
      (E1.le_opNorm₂ v.1 q.2).trans (by gcongr)
    have t2 : ‖(G q.1 - G' q.1) v.2‖ ≤ δ * ‖v.2‖ :=
      ((G q.1 - G' q.1).le_opNorm v.2).trans (by gcongr)
    have : δ * ‖v.1‖ * ‖q.2‖ + δ * ‖v.2‖ ≤ δ * (1 + ‖q.2‖) ^ 2 * ‖v‖ := by
      have a1 : δ * ‖v.1‖ * ‖q.2‖ ≤ δ * ‖v‖ * ‖q.2‖ := by gcongr
      have a2 : δ * ‖v.2‖ ≤ δ * ‖v‖ := by gcongr
      nlinarith [mul_nonneg (mul_nonneg hδ hv) hξ, mul_nonneg (mul_nonneg hδ hv) (sq_nonneg ‖q.2‖)]
    exact (norm_add_le _ _).trans ((add_le_add t1 t2).trans this)
  · -- momentum part, through its pairing
    set P := ((fderiv ℝ (hamField (metricHam G)) q - fderiv ℝ (hamField (metricHam G')) q) v).2
    have hPe : ∀ e : Ed d,
        ⟪P, e⟫ = -(1 / 2 * (⟪v.2, E1 e q.2⟫ + ⟪q.2, E2 v.1 e q.2 + E1 e v.2⟫)) := by
      intro e
      simp only [P, sub_apply, Prod.snd_sub, inner_sub_left]
      rw [NearFlatNoConjugate3D.inner_fderiv_hamField_snd hG,
        NearFlatNoConjugate3D.inner_fderiv_hamField_snd hG']
      have e1 : fderiv ℝ G q.1 e = fderiv ℝ G' q.1 e + E1 e := by
        rw [← hD1]; simp
      have e2 := fderiv_fderiv_sub_apply hG hG' q.1 v.1 e
      rw [e1, e2]
      simp only [add_apply, inner_add_right]
      ring
    have hP := hPe P
    set B := δ * (1 + ‖q.2‖) ^ 2 * ‖v‖
    have hsq : ‖P‖ ^ 2 ≤ ‖P‖ * B := by
      rw [← real_inner_self_eq_norm_sq, hP]
      have t1 : |⟪v.2, E1 P q.2⟫| ≤ ‖v.2‖ * (δ * ‖P‖ * ‖q.2‖) :=
        (abs_real_inner_le_norm _ _).trans
          (by gcongr; exact (E1.le_opNorm₂ P q.2).trans (by gcongr))
      have t2 : |⟪q.2, E2 v.1 P q.2⟫| ≤ ‖q.2‖ * (δ * ‖v.1‖ * ‖P‖ * ‖q.2‖) :=
        (abs_real_inner_le_norm _ _).trans (by gcongr; exact h2 _ _ _)
      have t3 : |⟪q.2, E1 P v.2⟫| ≤ ‖q.2‖ * (δ * ‖P‖ * ‖v.2‖) :=
        (abs_real_inner_le_norm _ _).trans
          (by gcongr; exact (E1.le_opNorm₂ P v.2).trans (by gcongr))
      rw [inner_add_right]
      have := neg_abs_le ⟪v.2, E1 P q.2⟫
      have := neg_abs_le ⟪q.2, E2 v.1 P q.2⟫
      have := neg_abs_le ⟪q.2, E1 P v.2⟫
      have hPn := norm_nonneg P
      have k1 : ‖v.2‖ * (δ * ‖P‖ * ‖q.2‖) ≤ ‖v‖ * (δ * ‖P‖ * ‖q.2‖) := by gcongr
      have k2 : ‖q.2‖ * (δ * ‖v.1‖ * ‖P‖ * ‖q.2‖) ≤ ‖q.2‖ * (δ * ‖v‖ * ‖P‖ * ‖q.2‖) := by gcongr
      have k3 : ‖q.2‖ * (δ * ‖P‖ * ‖v.2‖) ≤ ‖q.2‖ * (δ * ‖P‖ * ‖v‖) := by gcongr
      have k4 : 0 ≤ δ * ‖P‖ * ‖v‖ := by positivity
      have k5 : 0 ≤ δ * ‖P‖ * ‖v‖ * ‖q.2‖ := by positivity
      have k6 : 0 ≤ δ * ‖P‖ * ‖v‖ * ‖q.2‖ ^ 2 := by positivity
      have hB : ‖P‖ * B = δ * ‖P‖ * ‖v‖ + 2 * (δ * ‖P‖ * ‖v‖ * ‖q.2‖) +
          δ * ‖P‖ * ‖v‖ * ‖q.2‖ ^ 2 := by simp only [B]; ring
      rw [hB]
      nlinarith
    have hB0 : 0 ≤ B := by positivity
    rcases (norm_nonneg P).eq_or_lt with h | h
    · rw [← h]; exact hB0
    · nlinarith

include hG' in
/-- **D2.** On a closed ball of phase space the linearised field of a cometric is bounded and
Lipschitz. -/
theorem exists_fderiv_hamField_bounds (R₀ : ℝ) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      (∀ q : Phase d, ‖q‖ ≤ R₀ → ‖fderiv ℝ (hamField (metricHam G')) q‖ ≤ K₁) ∧
      ∀ q q' : Phase d, ‖q‖ ≤ R₀ → ‖q'‖ ≤ R₀ →
        ‖fderiv ℝ (hamField (metricHam G')) q - fderiv ℝ (hamField (metricHam G')) q'‖ ≤
          K₂ * ‖q - q'‖ := by
  have hH' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) (metricHam G') := by
    simpa using contDiff_metricHam hG'.smooth
  have hF : ContDiff ℝ (⊤ : ℕ∞) (hamField (metricHam G')) := contDiff_hamField hH'
  have hF1 : ContDiff ℝ 1 (fderiv ℝ (hamField (metricHam G'))) :=
    hF.fderiv_right (by simp)
  have hc := isCompact_closedBall (0 : Phase d) R₀
  obtain ⟨C₁, hC₁⟩ := hc.exists_bound_of_continuousOn hF1.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := hc.exists_bound_of_continuousOn
    (hF1.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max C₁ 0, max C₂ 0, le_max_right _ _, le_max_right _ _, fun q hq => ?_,
    fun q q' hq hq' => ?_⟩
  · exact (hC₁ q (by simpa using hq)).trans (le_max_left _ _)
  · exact (convex_closedBall (0 : Phase d) R₀).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hF1.differentiable one_ne_zero) x)
      (fun x hx => (hC₂ x hx).trans (le_max_left _ _)) (by simpa using hq') (by simpa using hq)

/-- The `G'`-unit direction of a `G`-unit covector `θ` is `54 δ`-close to it. -/
lemma norm_sub_metricDir_le {p θ : Ed d} (hθ : ⟪θ, G p θ⟫ = 1) (hθ3 : ‖θ‖ ≤ 3) {δ : ℝ}
    (h0 : ‖G p - G' p‖ ≤ δ) (hδ : δ ≤ 1 / 36) :
    ‖θ - metricDir G' p θ‖ ≤ 54 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h0
  set a := ⟪θ, G' p θ⟫
  have ha : |a - 1| ≤ 9 * δ := by
    have he : a - 1 = -⟪θ, (G p - G' p) θ⟫ := by
      simp only [a, sub_apply, inner_sub_right, hθ]; ring
    rw [he, abs_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 := (G p - G' p).le_opNorm θ
    have hθn := norm_nonneg θ
    calc ‖θ‖ * ‖(G p - G' p) θ‖ ≤ ‖θ‖ * (δ * ‖θ‖) := by gcongr; exact h1.trans (by gcongr)
      _ = δ * ‖θ‖ ^ 2 := by ring
      _ ≤ δ * 3 ^ 2 := by gcongr
      _ = 9 * δ := by ring
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  set n := Real.sqrt a
  have ha0 : 0 ≤ a := by linarith
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have hnn : n ^ 2 = a := Real.sq_sqrt ha0
  have hn1 : n - 1 ≤ 9 * δ := by nlinarith
  have hn2 : -(9 * δ) ≤ n - 1 := by nlinarith
  have hn34 : 3 / 4 ≤ n := by linarith
  have hdir : metricDir G' p θ = n⁻¹ • θ := rfl
  rw [hdir, show θ - n⁻¹ • θ = (1 - n⁻¹) • θ by rw [sub_smul, one_smul], norm_smul,
    Real.norm_eq_abs]
  have hfr : 1 - n⁻¹ = (n - 1) / n := by field_simp
  have hb : |1 - n⁻¹| ≤ 12 * δ := by
    rw [hfr, abs_div, abs_of_pos (by linarith : 0 < n), div_le_iff₀ (by linarith)]
    have : |n - 1| ≤ 9 * δ := abs_le.2 ⟨hn2, hn1⟩
    nlinarith
  calc |1 - n⁻¹| * ‖θ‖ ≤ 12 * δ * 3 := by
        gcongr
    _ ≤ 54 * δ := by linarith

end FieldGap

/-! ## D3: assembly near the hyperbolic background -/

section Assembly

open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.HyperbolicSimple3D
open MathlibExt.Analysis.Scattering.NearHypSimple3D
open scoped RealInnerProductSpace NNReal

local notation "E3" => Ed 3
local notation "G₀" => conformalCometric hypMu
local notation "hG₀" => isCometric_conformal contDiff_hypMu

variable {R : ℝ} (hR : 0 < R)

include hR in
/-- **D3, pointwise.** With the constants `K₀, K₁, K₂` of the `G₀` field and `δ` small for them,
a Jacobi field of `G` along a unit trajectory in `ball 0 ρ'` up to `N ≤ 10` with data `(0, c)`
and `J_x(N) = 0` has `c = 0`. -/
theorem eq_zero_of_metricJacobi_near_hyp {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G)
    {δ K₁ K₂ g ρ' : ℝ} {K₀ : ℝ≥0} (hK₀ : LipschitzWith K₀ (hamCutoffField (metricHam G₀) hR))
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hB1 : ∀ q : Phase 3, ‖q‖ ≤ R + 4 → ‖fderiv ℝ (hamField (metricHam G₀)) q‖ ≤ K₁)
    (hB2 : ∀ q q' : Phase 3, ‖q‖ ≤ R + 4 → ‖q'‖ ≤ R + 4 →
      ‖fderiv ℝ (hamField (metricHam G₀)) q - fderiv ℝ (hamField (metricHam G₀)) q'‖ ≤
        K₂ * ‖q - q'‖)
    (hδ : δ ≤ 1 / 36) (hg1 : g ≤ 1 / 2) (hgR : ρ' + g < R) (hg2 : ρ' + g < 1 / 2)
    (hgap : 174 * δ * Real.exp (10 * K₀) ≤ g)
    (hsmall : 8 * ((16 + K₂ * (174 * Real.exp (10 * K₀))) * δ) *
      Real.exp ((2 * K₁ + 1) * 10) ≤ 1)
    (h0 : ∀ x, ‖G x - G₀ x‖ ≤ δ) (h1 : ∀ x, ‖fderiv ℝ (fun y => G y - G₀ y) x‖ ≤ δ)
    (h2 : ∀ x a e w, ‖fderiv ℝ (fderiv ℝ (fun y => G y - G₀ y)) x a e w‖ ≤
      δ * ‖a‖ * ‖e‖ * ‖w‖)
    {p θ c : E3} (hθ : metricHam G (p, θ) = 1 / 2) {N : ℝ} (hN : 0 < N) (hN10 : N ≤ 10)
    (htraj : ∀ t ∈ Icc 0 N, ‖(metricFlow hG hR t (p, θ)).1‖ < ρ')
    (hJ : (metricJacobi hG hR p θ c N).1 = 0) : c = 0 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (h0 0)
  have hK₀0 : (0 : ℝ) ≤ K₀ := K₀.2
  have he0 : 1 ≤ Real.exp (10 * K₀) := Real.one_le_exp (by positivity)
  have hg0 : 0 ≤ g := le_trans (by positivity) hgap
  set q : ℝ → Phase 3 := fun t => metricFlow hG hR t (p, θ)
  have hunit : ∀ t, ⟪(q t).2, G (q t).1 (q t).2⟫ = 1 := fun t => by
    rw [real_inner_comm]; exact metricFlow_unitSpeed hG hR hθ t
  have hx : ∀ t ∈ Icc 0 N, ‖(q t).1‖ < 1 / 2 := fun t ht => by
    have := htraj t ht; linarith
  have hξ3 : ∀ t ∈ Icc 0 N, ‖(q t).2‖ ≤ 3 := fun t ht =>
    (unit_bounds_near_hyp hG (by linarith) (hx t ht) (h0 _) (h1 _) (hunit t)).1
  have hquad : ∀ x ξ : E3, ‖ξ‖ ≤ 3 → |⟪ξ, (G x - G₀ x) ξ⟫| ≤ 9 * δ := by
    intro x ξ hξ
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h := (G x - G₀ x).le_opNorm ξ
    have hn := norm_nonneg ξ
    calc ‖ξ‖ * ‖(G x - G₀ x) ξ‖ ≤ ‖ξ‖ * (δ * ‖ξ‖) := by
          gcongr; exact h.trans (by gcongr; exact h0 x)
      _ = δ * ‖ξ‖ ^ 2 := by ring
      _ ≤ δ * 3 ^ 2 := by gcongr
      _ = 9 * δ := by ring
  have hband0 : ∀ t ∈ Icc 0 N, metricHam G₀ (q t) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    intro t ht
    have h := hquad (q t).1 (q t).2 (hξ3 t ht)
    have he : ⟪(q t).2, G₀ (q t).1 (q t).2⟫ =
        1 - ⟪(q t).2, (G (q t).1 - G₀ (q t).1) (q t).2⟫ := by
      rw [sub_apply, inner_sub_right, hunit]; ring
    obtain ⟨ha, hb⟩ := abs_le.1 h
    simp only [metricHam]
    rw [he]
    constructor <;> nlinarith
  have hbandG : metricHam G (p, θ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hθ]; norm_num
  have hε : ∀ t ∈ Icc 0 N, ‖hamField (metricHam G) (q t) - hamField (metricHam G₀) (q t)‖ ≤
      12 * δ := by
    intro t ht
    refine (norm_hamField_sub_le hG hG₀ (q t) (h0 _) (h1 _)).trans ?_
    have h3 := hξ3 t ht
    have hn := norm_nonneg (q t).2
    have a1 : δ * ‖(q t).2‖ ≤ δ * 3 := mul_le_mul_of_nonneg_left h3 hδ0
    have a2 : ‖(q t).2‖ ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ hn h3 2
    have a3 : δ * ‖(q t).2‖ ^ 2 ≤ δ * 3 ^ 2 := mul_le_mul_of_nonneg_left a2 hδ0
    linarith
  have hθne : θ ≠ 0 := by
    rintro rfl; simp [metricHam] at hθ
  set θ₀ := metricDir G₀ p θ
  have hθ₀ : metricHam G₀ (p, θ₀) = 1 / 2 := metricHam_metricDir hG₀ hθne
  have hθθ₀ : ‖θ - θ₀‖ ≤ 54 * δ := by
    have h1' : ⟪θ, G p θ⟫ = 1 := by simp only [metricHam] at hθ; linarith
    have h3 := hξ3 0 ⟨le_rfl, hN.le⟩
    simp only [q, metricFlow_zero] at h3
    exact norm_sub_metricDir_le h1' h3 (h0 p) hδ
  set q₀ : ℝ → Phase 3 := fun t => metricFlow hG₀ hR t (p, θ₀)
  have hρ'R : ρ' < R := by linarith
  have hball : ∀ t ∈ Icc 0 N, ‖(q t).1‖ ≤ R := fun t ht => ((htraj t ht).trans hρ'R).le
  have hA := dist_metricFlow_le hG hG₀ hR hK₀ (q' := (p, θ₀)) hbandG hball hband0 hε
  have hgapt : ∀ t ∈ Icc 0 N, ‖q t - q₀ t‖ ≤ 174 * δ * Real.exp (10 * K₀) := by
    intro t ht
    rw [← dist_eq_norm]
    refine (hA t ht).trans ((gronwallBound_le_exp hK₀0 (by positivity)).trans ?_)
    have hd : dist ((p, θ) : Phase 3) (p, θ₀) = ‖θ - θ₀‖ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
    rw [hd]
    have hexp : Real.exp (K₀ * t) ≤ Real.exp (10 * K₀) :=
      Real.exp_le_exp.2 (by nlinarith [ht.2, ht.1])
    have hlin : ‖θ - θ₀‖ + 12 * δ * t ≤ 174 * δ := by nlinarith [ht.2, ht.1]
    exact mul_le_mul hlin hexp (Real.exp_pos _).le (by positivity)
  have hfst : ∀ t ∈ Icc 0 N, ‖(q t).1 - (q₀ t).1‖ ≤ g := fun t ht =>
    (norm_fst_le (q t - q₀ t)).trans ((hgapt t ht).trans hgap)
  have hsnd : ∀ t ∈ Icc 0 N, ‖(q t).2 - (q₀ t).2‖ ≤ g := fun t ht =>
    (norm_snd_le (q t - q₀ t)).trans ((hgapt t ht).trans hgap)
  have hx₀ : ∀ t ∈ Icc 0 N, ‖(q₀ t).1‖ < ρ' + g := fun t ht => by
    have h := norm_sub_norm_le (q₀ t).1 (q t).1
    rw [norm_sub_rev] at h
    linarith [hfst t ht, htraj t ht]
  have hξ₀ : ∀ t ∈ Icc 0 N, ‖(q₀ t).2‖ ≤ 4 := fun t ht => by
    have h := norm_sub_norm_le (q₀ t).2 (q t).2
    rw [norm_sub_rev] at h
    linarith [hsnd t ht, hξ3 t ht]
  have hq₀S : ∀ t ∈ Icc 0 N, ‖q₀ t‖ ≤ R + 4 := fun t ht =>
    norm_prod_le_iff.2 ⟨by linarith [hx₀ t ht], by linarith [hξ₀ t ht]⟩
  have hqS : ∀ t ∈ Icc 0 N, ‖q t‖ ≤ R + 4 := fun t ht =>
    norm_prod_le_iff.2 ⟨by linarith [hball t ht], by linarith [hξ3 t ht]⟩
  set ηc := (16 + K₂ * (174 * Real.exp (10 * K₀))) * δ
  have hηc0 : 0 ≤ ηc := by positivity
  have hAd : ∀ t ∈ Icc 0 N, ‖fderiv ℝ (hamField (metricHam G)) (q t) -
      fderiv ℝ (hamField (metricHam G₀)) (q₀ t)‖ ≤ ηc := by
    intro t ht
    have e1 := norm_fderiv_hamField_sub_le hG hG₀ (q t) (h0 _) (h1 _) (h2 _)
    have e2 := hB2 (q t) (q₀ t) (hqS t ht) (hq₀S t ht)
    have e3 : δ * (1 + ‖(q t).2‖) ^ 2 ≤ 16 * δ := by
      have := hξ3 t ht; have := norm_nonneg (q t).2
      have : (1 + ‖(q t).2‖) ^ 2 ≤ 16 := by nlinarith
      nlinarith
    have e4 : K₂ * ‖q t - q₀ t‖ ≤ K₂ * (174 * δ * Real.exp (10 * K₀)) :=
      mul_le_mul_of_nonneg_left (hgapt t ht) hK₂
    calc _ = ‖(fderiv ℝ (hamField (metricHam G)) (q t) -
            fderiv ℝ (hamField (metricHam G₀)) (q t)) +
          (fderiv ℝ (hamField (metricHam G₀)) (q t) -
            fderiv ℝ (hamField (metricHam G₀)) (q₀ t))‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ ηc := by simp only [ηc]; nlinarith
  have hball₀ : ∀ t ∈ Icc 0 N, ‖(q₀ t).1‖ ≤ R := fun t ht => by linarith [hx₀ t ht]
  have hB := norm_metricJacobi_sub_le hG hG₀ hR (c := c) hbandG (by rw [hθ₀]; norm_num) hK₁ hηc0
    hball hball₀ (fun t ht => hB1 _ (hq₀S t ht)) hAd N ⟨hN.le, le_rfl⟩
  have hC := metricJacobi_hyp_lower hR (c := c) hθ₀ hN (fun s hs => by linarith [hx₀ s hs])
    (fun s hs => by
      have h1 := CurvedPestovNoReturn3D.abs_apply_le_norm (q₀ s).1
      have h2 := hx₀ s hs
      linarith [neg_abs_le ((q₀ s).1 0)]) N ⟨hN.le, le_rfl⟩
  have hfst0 : (metricJacobi hG₀ hR p θ₀ c N).1 =
      (metricJacobi hG₀ hR p θ₀ c N - metricJacobi hG hR p θ c N).1 := by
    rw [Prod.fst_sub, hJ, sub_zero]
  rw [hfst0] at hC
  have hC2 := hC.trans (mul_le_mul_of_nonneg_left
    ((norm_fst_le _).trans (by rw [norm_sub_rev])) (by norm_num : (0 : ℝ) ≤ 4))
  have hexp : Real.exp ((2 * K₁ + ηc) * N) ≤ Real.exp ((2 * K₁ + 1) * 10) := by
    apply Real.exp_le_exp.2
    have hηc1 : ηc ≤ 1 := by
      have : 1 ≤ Real.exp ((2 * K₁ + 1) * 10) := Real.one_le_exp (by positivity)
      nlinarith
    nlinarith
  have hcn := norm_nonneg c
  have hfin : N * ‖c‖ ≤ 1 / 2 * (N * ‖c‖) := by
    have h := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 4 * (ηc * ‖c‖ * N))
    have : 4 * (ηc * ‖c‖ * N) * Real.exp ((2 * K₁ + 1) * 10) ≤ 1 / 2 * (N * ‖c‖) := by
      have hNc : 0 ≤ N * ‖c‖ := by positivity
      calc 4 * (ηc * ‖c‖ * N) * Real.exp ((2 * K₁ + 1) * 10) =
          (8 * ηc * Real.exp ((2 * K₁ + 1) * 10)) * (1 / 2 * (N * ‖c‖)) := by ring
        _ ≤ 1 * (1 / 2 * (N * ‖c‖)) := by gcongr
        _ = _ := one_mul _
    nlinarith
  have : N * ‖c‖ ≤ 0 := by linarith
  have : ‖c‖ ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith
  exact norm_eq_zero.1 (le_antisymm this hcn)

include hR in
/-- **R6b: no conjugate points near the hyperbolic background.** For `ρ' < 1/2`, `ρ' < R` there is
`δ > 0` such that every cometric `G` with `‖D^k (G - G₀)‖ ≤ δ` (`k ≤ 2`, everywhere) has no
conjugate points on `ball 0 ρ'`. -/
theorem metricNoConjugatePointsOn_near_hyp {ρ' : ℝ} (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' < R) :
    ∃ δ > 0, ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G),
      (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ) →
      MetricNoConjugatePointsOn hG hR (ball (0 : E3) ρ') := by
  obtain ⟨-, K₀, -, hK₀⟩ := hamCutoffField_bounds (contDiff_metricHam (hG₀).smooth) hR
    (isCoerciveOn_metricHam (hG₀) R)
  obtain ⟨K₁, K₂, hK₁, hK₂, hB1, hB2⟩ := exists_fderiv_hamField_bounds (hG₀) (R + 4)
  set g := min (1 / 4) ((min R (1 / 2) - ρ') / 2)
  have hlt : ρ' < min R (1 / 2) := lt_min hρ'R hρ'2
  have hg : 0 < g := lt_min (by norm_num) (by linarith)
  have hg' : g ≤ (min R (1 / 2) - ρ') / 2 := min_le_right _ _
  have hgR : ρ' + g < R := by have := min_le_left R (1 / 2); linarith
  have hg2 : ρ' + g < 1 / 2 := by have := min_le_right R (1 / 2); linarith
  have hg1 : g ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  set E₀ := Real.exp (10 * (K₀ : ℝ))
  set E₁ := Real.exp ((2 * K₁ + 1) * 10)
  set C₃ := 16 + K₂ * (174 * E₀)
  have hE₀ : 0 < E₀ := Real.exp_pos _
  have hE₁ : 0 < E₁ := Real.exp_pos _
  have hC₃ : 0 < C₃ := by positivity
  set δ := min (1 / 36) (min (g / (174 * E₀)) (1 / (8 * C₃ * E₁)))
  have hδpos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ36 : δ ≤ 1 / 36 := min_le_left _ _
  have hδg : δ ≤ g / (174 * E₀) := (min_le_right _ _).trans (min_le_left _ _)
  have hδs : δ ≤ 1 / (8 * C₃ * E₁) := (min_le_right _ _).trans (min_le_right _ _)
  have hgap : 174 * δ * E₀ ≤ g := by
    have := mul_le_mul_of_nonneg_left hδg (by positivity : (0 : ℝ) ≤ 174 * E₀)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have hsmall : 8 * (C₃ * δ) * E₁ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hδs (by positivity : (0 : ℝ) ≤ 8 * C₃ * E₁)
    rw [mul_one_div_cancel (by positivity)] at this
    linarith
  refine ⟨δ, hδpos, fun G hG hk => ?_⟩
  have h0 : ∀ x, ‖G x - G₀ x‖ ≤ δ := fun x => by
    simpa [norm_iteratedFDeriv_zero] using hk 0 (by norm_num) x
  have h1 : ∀ x, ‖fderiv ℝ (fun y => G y - G₀ y) x‖ ≤ δ := fun x => by
    simpa [norm_iteratedFDeriv_one] using hk 1 (by norm_num) x
  have h2 : ∀ x a e w, ‖fderiv ℝ (fderiv ℝ (fun y => G y - G₀ y)) x a e w‖ ≤
      δ * ‖a‖ * ‖e‖ * ‖w‖ := by
    intro x a e w
    set F : E3 → E3 →L[ℝ] E3 := fun y => G y - G₀ y
    have hF2 : fderiv ℝ (fderiv ℝ F) x a e = iteratedFDeriv ℝ 2 F x ![a, e] := by
      rw [iteratedFDeriv_two_apply]; rfl
    have hm := (iteratedFDeriv ℝ 2 F x).le_opNorm ![a, e]
    rw [Fin.prod_univ_two] at hm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    have hδ' := hk 2 (by norm_num) x
    calc ‖fderiv ℝ (fderiv ℝ F) x a e w‖ ≤ ‖fderiv ℝ (fderiv ℝ F) x a e‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 F x ![a, e]‖ * ‖w‖ := by rw [hF2]
      _ ≤ (‖iteratedFDeriv ℝ 2 F x‖ * (‖a‖ * ‖e‖)) * ‖w‖ := by gcongr
      _ ≤ (δ * (‖a‖ * ‖e‖)) * ‖w‖ := by gcongr
      _ = δ * ‖a‖ * ‖e‖ * ‖w‖ := by ring
  have hNT := isMetricNonTrappingOn_near_hyp hR hG (by linarith : δ ≤ 1 / 16) hρ'2 hρ'R.le
    (fun z _ => h0 z) (fun z _ => h1 z)
  intro p hp ξ hξ
  suffices hinj : Injective (fderiv ℝ (metricExp hG hR p) ξ) from
    LinearMap.injective_iff_surjective.1 (by exact hinj)
  have hξ0 : ξ ≠ 0 := hξ.1
  set N := metricNorm G p ξ with hNdef
  set θ := metricDir G p ξ with hθdef
  have hN : 0 < N := metricNorm_pos hG hξ0
  have hN10 : N ≤ 10 := (metricNorm_lt_of_nonTrapping hG hR hNT hp hξ).le
  have hθu : metricHam G (p, θ) = 1 / 2 := metricHam_metricDir hG hξ0
  have hin : ∀ t ∈ Icc 0 N, (metricFlow hG hR t (p, θ)).1 ∈ ball (0 : E3) ρ' := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, metricFlow_zero]; exact hp
    · have hs : t / N ∈ Ioc (0 : ℝ) 1 := ⟨div_pos h hN, (div_le_one hN).2 ht.2⟩
      have := hξ.2 _ hs
      rwa [metricExp_smul hG hR p ξ hs.1, div_mul_cancel₀ _ hN.ne'] at this
  have htraj : ∀ t ∈ Icc 0 N, ‖(metricFlow hG hR t (p, θ)).1‖ < ρ' := fun t ht =>
    mem_ball_zero_iff.1 (hin t ht)
  have hball : ∀ t ∈ Icc 0 N, ‖(metricFlow hG hR t (p, θ)).1‖ ≤ R := fun t ht =>
    ((htraj t ht).trans hρ'R).le
  refine (injective_iff_map_eq_zero (fderiv ℝ (metricExp hG hR p) ξ)).2 fun b hb => ?_
  have hgauss := inner_fderiv_metricExp hG hR hξ0 hball b
  rw [hb, inner_zero_right] at hgauss
  have hD := NearFlatNoConjugate3D.fderiv_metricExp_apply hG hR hξ0 hball b
  rw [hb, ← hgauss, zero_smul, add_zero] at hD
  have hc := eq_zero_of_metricJacobi_near_hyp hR hG hK₀ hK₁ hK₂ hB1 hB2 hδ36 hg1 hgR hg2 hgap
    hsmall h0 h1 h2 hθu hN hN10 htraj hD.symm
  have hpol := NearFlatNoConjugate3D.polar_fderiv_identity hG (p := p) hξ0 b
  rw [hc, ← hgauss, smul_zero, zero_smul, add_zero] at hpol
  exact hpol.symm

include hR in
/-- **R6b in the shape of the R7 assembly's named input** `NoConjugateNearHyp r ρ'`: the extra
hypothesis `G = G₀` off `closedBall 0 r` is not needed. -/
theorem noConjugateNearHyp (r : ℝ) {ρ' : ℝ} (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' < R) :
    ∃ δ > 0, ∀ (G : E3 → E3 →L[ℝ] E3) (hG : IsCometric G),
      (∀ z ∉ closedBall (0 : E3) r, G z = G₀ z) →
      (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ) →
      MetricNoConjugatePointsOn hG hR (ball (0 : E3) ρ') := by
  obtain ⟨δ, hδ, h⟩ := metricNoConjugatePointsOn_near_hyp hR hρ'2 hρ'R
  exact ⟨δ, hδ, fun G hG _ hk => h G hG hk⟩

end Assembly

end MathlibExt.Analysis.Scattering.NearHypNoConjugate3D
