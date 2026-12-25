/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFirstVariationBall3D
public import MathlibExt.Analysis.Scattering.VerticalLensFromDistance3D
public import MathlibExt.Analysis.Scattering.HyperbolicSimple3D
public import MathlibExt.Analysis.Scattering.CurvedTomographyVolumeRigidity3D

/-!
# The vertical lens condition on a ball from equal boundary distances (BR1-Curved, rung R5b)

Ball analogue of `VerticalLensFromDistance3D` (the cube version, rung 2d-5 of the flat chain).
Let `g₀ = e^{2m(x₀)} δ`, `g = G⁻¹` a metric with `G = g₀⁻¹` off `closedBall 0 r`, `r < ρ`, both
simple on an open `U ⊇ closedBall 0 ρ` with `closedBall 0 ρ` geodesically convex, and with equal
boundary distances `d_g = d_{g₀}` on the sphere `‖x‖ = ρ`. Then:

* `verticalLensAgree_ball`: for start and top heights `c ≤ -ρ`, `ρ ≤ b`, the `g`-geodesic shot
  upward from the foot of every `x` reaches height `b` at the point and with the covector of the
  `g₀`-line (`VerticalLensAgree`). Off the ball the line is a `g`-geodesic (`g = g₀` there); across
  the ball it enters strictly inward and leaves strictly outward, so the sphere lens agreement
  `metricFlow_eq_of_boundaryDist_eq` of rung R5a applies.
* `gaugeMap_eq_self_ball`: with `gaugeMap_eq_self`, the semigeodesic gauge is the identity at every
  `x ∉ closedBall 0 r` with `c ≤ x₀ ≤ b`.
* `gaugeMap_eq_self_hyp_ball`: the instance for the hyperbolic background `m = hypProfile` of
  `HyperbolicBackground3D`, `Ω = ball 0 ρ`, `U = ball 0 ρ'`, `ρ < ρ' < 1/2`: the only hypotheses
  left on `g` are that it is simple on `U` and equal to `g₀` off `closedBall 0 r`; ball convexity
  of both metrics and simplicity of `g₀` are proved (`isMetricBallConvex_hyp_of_eqOn`,
  `isMetricSimpleOn_hyp_ball`). The boundary distance hypothesis is in the form of the target
  (`riemDist (closure Ω)` on `frontier Ω`).

No novelty is claimed for the mathematics (lens data from boundary distances on a strictly convex
boundary; Stefanov-Uhlmann 2005, Burago-Ivanov 2013). Rung R5b of the BR1-Curved plan.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.SemigeodesicGauge3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D

local notation "E3" => Ed 3
local notation "P3" => Phase 3

/-! ## Geometry of the vertical lines -/

lemma linePoint_eq (c : ℝ) (x : E3) (s : ℝ) : linePoint c x s = x + (s - x 0) • e0 := by
  simp only [linePoint, gaugeBase]
  module

lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]

/-- `‖x(s)‖² = σ² + s²` along the vertical line, `σ² = ‖x‖² - x₀²` its horizontal part. -/
lemma norm_linePoint_sq (c : ℝ) (x : E3) (s : ℝ) :
    ‖linePoint c x s‖ ^ 2 = (‖x‖ ^ 2 - x 0 ^ 2) + s ^ 2 := by
  rw [linePoint_eq, norm_add_sq_real, norm_smul, norm_e0, real_inner_smul_right,
    real_inner_comm, inner_e0, Real.norm_eq_abs, mul_one, sq_abs]
  ring

lemma sq_apply_le_norm_sq (x : E3) : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := PiLp.norm_apply_le x 0
  rw [Real.norm_eq_abs] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2


lemma linePoint_ne_of_ne (c : ℝ) (x : E3) {s s' : ℝ} (h : s ≠ s') :
    linePoint c x s ≠ linePoint c x s' := fun he => h (by
  have := congrArg (fun z : E3 => z 0) he
  simpa using this)

lemma inner_heightCometric_lineDatum (m : ℝ → ℝ) (c : ℝ) (x : E3) (s : ℝ) :
    ⟪linePoint c x s, heightCometric m (linePoint c x s) (Real.exp (m s) • e0)⟫ =
      Real.exp (-2 * m s) * Real.exp (m s) * s := by
  rw [heightCometric_apply, linePoint_zero, smul_smul, real_inner_smul_right, real_inner_comm,
    inner_e0, linePoint_zero]

lemma gaugeTime_self (m : ℝ → ℝ) (c : ℝ) : gaugeTime m c c = 0 := by simp [gaugeTime]

lemma gaugeTime_strictMono {m : ℝ → ℝ} (hm : Continuous m) (c : ℝ) :
    StrictMono (gaugeTime m c) :=
  strictMono_of_hasDerivAt_pos (fun s => (hasStrictDerivAt_gaugeTime hm c s).hasDerivAt)
    fun _ => Real.exp_pos _

lemma continuous_gaugeTime {m : ℝ → ℝ} (hm : Continuous m) (c : ℝ) :
    Continuous (gaugeTime m c) :=
  continuous_iff_continuousAt.2 fun s => (hasStrictDerivAt_gaugeTime hm c s).hasDerivAt.continuousAt

/-! ## The vertical lens condition on a ball -/

variable {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **The vertical lens condition from equal boundary distances on a sphere** (rung R5b). Let
`g = G⁻¹` and `g₀ = e^{2m(x₀)}δ` both be simple on an open `U ⊇ closedBall 0 ρ`, with
`closedBall 0 ρ` convex for both, `G = g₀⁻¹` off `closedBall 0 r` (`0 ≤ r < ρ`), and
`d_g = d_{g₀}` on the sphere `‖p‖ = ρ`. Then for `c ≤ -ρ`, `ρ ≤ b` and every `x` whose line stays in
`closedBall 0 R` for heights in `[c, b]`, the `g`-geodesic shot upward from the foot of `x` reaches
height `b` at time `τ(b)` at the point and with the covector of the `g₀`-line. -/
theorem verticalLensAgree_ball {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) {r ρ c b : ℝ}
    (hr : 0 ≤ r) (hrρ : r < ρ) (hc : c ≤ -ρ) (hb : ρ ≤ b) {g g₀ : AnisoMatR 3}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hg₀ : ∀ x v, (g₀ x).mulVec (heightCometric m x v).ofLp = v.ofLp)
    {U : Set E3} (hU : IsMetricSimpleOn hG hR U)
    (hU₀ : IsMetricSimpleOn (isCometric_height hm) hR U) (hBU : closedBall (0 : E3) ρ ⊆ U)
    (hconv : IsMetricBallConvex hG hR ρ) (hconv₀ : IsMetricBallConvex (isCometric_height hm) hR ρ)
    (hGK : ∀ z : E3, r < ‖z‖ → G z = heightCometric m z)
    (hdist : ∀ p : E3, ‖p‖ = ρ → ∀ p' : E3, ‖p'‖ = ρ →
      riemDist (closedBall (0 : E3) ρ) g p p' = riemDist (closedBall (0 : E3) ρ) g₀ p p')
    {x : E3} (hball : ∀ s ∈ Icc c b, ‖linePoint c x s‖ ≤ R) :
    VerticalLensAgree hG hR m c b x := by
  have hG₀ := isCometric_height hm
  have hρ : 0 < ρ := lt_of_le_of_lt hr hrρ
  have hcb : c ≤ b := by linarith
  set σ := ‖x‖ ^ 2 - x 0 ^ 2 with hσ
  have hσ0 : 0 ≤ σ := sub_nonneg.2 (sq_apply_le_norm_sq x)
  have hopen : IsOpen {z : E3 | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hloc_of : ∀ s, r < ‖linePoint c x s‖ → G =ᶠ[𝓝 (linePoint c x s)] heightCometric m :=
    fun s hs => by
      filter_upwards [hopen.mem_nhds hs] with z hz using hGK z hz
  have hr_of : ∀ s, ρ ^ 2 ≤ σ + s ^ 2 → r < ‖linePoint c x s‖ := fun s hs => by
    have h2 : r ^ 2 < ‖linePoint c x s‖ ^ 2 := by
      rw [norm_linePoint_sq]
      have := pow_lt_pow_left₀ hrρ hr two_ne_zero
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2
  have hτc := gaugeTime_self m c
  rw [VerticalLensAgree, ← lineDatum_start]
  by_cases hmiss : ρ ^ 2 ≤ σ
  · -- the line misses the open ball: it is a `g`-geodesic throughout
    have h := metricFlow_lineDatum hG hR hm hcb
      (fun s _ => hloc_of s (hr_of s (by nlinarith [sq_nonneg s]))) hball
    rwa [hτc, sub_zero] at h
  push Not at hmiss
  -- entry and exit heights `∓h`, `h = √(ρ² - σ²)`
  set h := Real.sqrt (ρ ^ 2 - σ) with hh
  have hpos : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hh2 : h ^ 2 = ρ ^ 2 - σ := Real.sq_sqrt (by linarith)
  have hhρ : h ≤ ρ := by nlinarith
  have hcs : c ≤ -h := by linarith
  have hsb : h ≤ b := by linarith
  have hout_seg : ∀ s, (s ≤ -h ∨ h ≤ s) → ρ ^ 2 ≤ σ + s ^ 2 := fun s hs => by
    rcases hs with hs | hs <;> nlinarith
  have hin_seg : ∀ s ∈ Icc (-h) h, linePoint c x s ∈ closedBall (0 : E3) ρ := fun s hs => by
    rw [mem_closedBall_zero_iff]
    have h2 : ‖linePoint c x s‖ ^ 2 ≤ ρ ^ 2 := by
      rw [norm_linePoint_sq]; nlinarith [hs.1, hs.2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1 h2
  have hsph : ∀ s, s ^ 2 = h ^ 2 → ‖linePoint c x s‖ = ρ := fun s hs => by
    have h2 : ‖linePoint c x s‖ ^ 2 = ρ ^ 2 := by rw [norm_linePoint_sq, hs]; linarith
    exact (pow_left_inj₀ (norm_nonneg _) hρ.le two_ne_zero).1 h2
  -- piece 1: from the foot to the entry point
  have hP1 := metricFlow_lineDatum hG hR hm hcs
    (fun s hs => hloc_of s (hr_of s (hout_seg s (Or.inl hs.2))))
    (fun s hs => hball s ⟨hs.1, hs.2.trans (by linarith)⟩)
  rw [hτc, sub_zero] at hP1
  -- piece 3: from the exit point to the top
  have hP3 := metricFlow_lineDatum hG hR hm hsb
    (fun s hs => hloc_of s (hr_of s (hout_seg s (Or.inr hs.1))))
    (fun s hs => hball s ⟨by linarith [hs.1], hs.2⟩)
  -- piece 2: across the ball, by lens agreement on the sphere
  set T := gaugeTime m c h - gaugeTime m c (-h) with hTdef
  have hmono := gaugeTime_strictMono hm.continuous c
  have hT : 0 < T := sub_pos.2 (hmono (by linarith))
  have hline₀ : ∀ s ∈ Icc (-h) h, metricFlow hG₀ hR (gaugeTime m c s - gaugeTime m c (-h))
      (lineDatum m c x (-h)) = lineDatum m c x s := fun s hs =>
    metricFlow_lineDatum hG₀ hR hm hs.1 (fun _ _ => EventuallyEq.rfl)
      (fun t ht => hball t ⟨by linarith [ht.1], ht.2.trans (hs.2.trans hsb)⟩)
  have hcont := continuous_gaugeTime hm.continuous c
  have hpar : ∀ t ∈ Icc 0 T, ∃ s ∈ Icc (-h) h,
      t = gaugeTime m c s - gaugeTime m c (-h) := fun t ht => by
    have hivt := intermediate_value_Icc (by linarith : -h ≤ h) hcont.continuousOn
      (show t + gaugeTime m c (-h) ∈ Icc (gaugeTime m c (-h)) (gaugeTime m c h) from
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    obtain ⟨s, hs, hst⟩ := hivt
    exact ⟨s, hs, by linarith⟩
  have hθ : metricHam (heightCometric m) (lineDatum m c x (-h)) = 1 / 2 := metricHam_lineDatum rfl
  have hin : ∀ t ∈ Ioc 0 T, (metricFlow hG₀ hR t (lineDatum m c x (-h))).1 ∈ U := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := hpar t ⟨ht.1.le, ht.2⟩
    rw [hline₀ s hs]
    exact hBU (hin_seg s hs)
  have hendT : metricFlow hG₀ hR T (lineDatum m c x (-h)) = lineDatum m c x h :=
    hline₀ h ⟨by linarith, le_rfl⟩
  have hendT' : metricFlow hG₀ hR T (linePoint c x (-h), Real.exp (m (-h)) • e0) =
      (linePoint c x h, Real.exp (m h) • e0) := hendT
  have hfv := hasSphereFirstVariation_of_simple hG hR hU hBU hconv hg
  have hfv₀ := hasSphereFirstVariation_of_simple hG₀ hR hU₀ hBU hconv₀ hg₀
  have hGs : ∀ z : E3, ‖z‖ = ρ → G z = heightCometric m z := fun z hz =>
    hGK z (by rw [hz]; exact hrρ)
  have hP2 : metricFlow hG hR T (lineDatum m c x (-h)) = lineDatum m c x h := by
    rw [← hendT]
    refine metricFlow_eq_of_boundaryDist_eq hG hG₀ hR hU hfv hfv₀ hGs hdist
      (a := linePoint c x (-h)) (θ := Real.exp (m (-h)) • e0)
      (hsph _ (by ring)) (hBU (hin_seg _ ⟨le_rfl, by linarith⟩)) hθ hT hin ?_ ?_ ?_ ?_
    · rw [hendT']; exact hsph _ rfl
    · rw [hendT']; exact linePoint_ne_of_ne c x (by linarith)
    · rw [inner_heightCometric_lineDatum]
      have := Real.exp_pos (-2 * m (-h)); have := Real.exp_pos (m (-h))
      have := mul_pos (mul_pos ‹0 < Real.exp (-2 * m (-h))› ‹0 < Real.exp (m (-h))›) hpos
      linarith
    · rw [hendT']
      change 0 < ⟪linePoint c x h, heightCometric m (linePoint c x h) (Real.exp (m h) • e0)⟫
      rw [inner_heightCometric_lineDatum]
      have := Real.exp_pos (-2 * m h); have := Real.exp_pos (m h)
      positivity
  -- assemble
  have hsum : gaugeTime m c b = (gaugeTime m c b - gaugeTime m c h) +
      (T + gaugeTime m c (-h)) := by rw [hTdef]; ring
  rw [hsum, metricFlow_add, metricFlow_add, hP1, hP2, hP3]

/-- **The semigeodesic gauge is the identity off the perturbation, from equal boundary distances
on a sphere** (rungs 2d-4 + R5b). Under the hypotheses of `verticalLensAgree_ball`, `ψ(x) = x` at
every `x ∉ closedBall 0 r` with `c ≤ x₀ ≤ b` whose line stays in `closedBall 0 R`. -/
theorem gaugeMap_eq_self_ball {m : ℝ → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m) {r ρ c b : ℝ}
    (hr : 0 ≤ r) (hrρ : r < ρ) (hc : c ≤ -ρ) (hb : ρ ≤ b) {g g₀ : AnisoMatR 3}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hg₀ : ∀ x v, (g₀ x).mulVec (heightCometric m x v).ofLp = v.ofLp)
    {U : Set E3} (hU : IsMetricSimpleOn hG hR U)
    (hU₀ : IsMetricSimpleOn (isCometric_height hm) hR U) (hBU : closedBall (0 : E3) ρ ⊆ U)
    (hconv : IsMetricBallConvex hG hR ρ) (hconv₀ : IsMetricBallConvex (isCometric_height hm) hR ρ)
    (hGK : ∀ z : E3, r < ‖z‖ → G z = heightCometric m z)
    (hdist : ∀ p : E3, ‖p‖ = ρ → ∀ p' : E3, ‖p'‖ = ρ →
      riemDist (closedBall (0 : E3) ρ) g p p' = riemDist (closedBall (0 : E3) ρ) g₀ p p')
    {x : E3} (hxK : r < ‖x‖) (hcx : c ≤ x 0) (hxb : x 0 ≤ b)
    (hball : ∀ s ∈ Icc c b, ‖linePoint c x s‖ ≤ R) :
    gaugeMap hG hR m c x = x := by
  have hlens := verticalLensAgree_ball hG hR hm hr hrρ hc hb hg hg₀ hU hU₀ hBU hconv hconv₀ hGK
    hdist hball
  refine gaugeMap_eq_self hG hR hm (K₀ := closedBall 0 r) isClosed_closedBall
    (fun z hz => hGK z (by rw [mem_closedBall_zero_iff, not_le] at hz; exact hz)) ?_
    (by rw [mem_closedBall_zero_iff, not_le]; exact hxK) hcx hxb hball hlens
  intro y s₁ s₂ s h1 h2 hy1 hy2
  rw [mem_closedBall_zero_iff] at hy1 hy2 ⊢
  have e1 := pow_le_pow_left₀ (norm_nonneg _) hy1 2
  have e2 := pow_le_pow_left₀ (norm_nonneg _) hy2 2
  rw [norm_linePoint_sq] at e1 e2
  have h3 : ‖linePoint c y s‖ ^ 2 ≤ r ^ 2 := by
    rw [norm_linePoint_sq]
    rcases le_total 0 s with hs | hs <;> nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero).1 h3


/-! ## The hyperbolic instance -/

section Hyperbolic

open HyperbolicBackground3D HyperbolicSimple3D
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D
  (contDiff_ballDefining ball_eq_ballDefining)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
  (exists_nonTrappingOn_of_strictlyConvexOver)

/-- **The hyperbolic ball is simple in the general-metric sense**: `g₀ = e^{2 hypMu} δ` is
`IsMetricSimpleOn` on `ball 0 ρ'`, `0 < ρ' < 1/2`, `ρ' ≤ R`. -/
theorem isMetricSimpleOn_hyp_ball {ρ' : ℝ} (hρ' : 0 < ρ') (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' ≤ R) :
    IsMetricSimpleOn (isCometric_height contDiff_hypProfile) hR (ball (0 : E3) ρ') := by
  have hsub : ball (0 : E3) ρ' ⊆ closedBall 0 R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hρ'R)
  have hconj : NoConjugatePointsOn contDiff_hypMu hR (ball (0 : E3) ρ') :=
    ConformalNoConjugateSmall3D.noConjugatePointsOn_of_curvForm_nonneg _ hR
      (ball_subset_ball hρ'R) fun x hx X Y =>
        curvForm_conf_hyp_nonneg (slab_of_mem_ball hρ'2 hx) X Y
  have hbdry : IsStrictlyConvexBoundary hypMu R (fun x : E3 => ‖x‖ ^ 2 - ρ' ^ 2) :=
    isStrictlyConvexBoundary_ball R ρ' fun x _ => by linarith [one_add_fderiv_hypMu_pos x]
  have hballeq : ball (0 : E3) ρ' = {x | ‖x‖ ^ 2 - ρ' ^ 2 < 0} := by
    ext x
    simp only [mem_ball_zero_iff, mem_ofPred_eq]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  have hconv := isPolarConvexOn_of_strictlyConvex contDiff_hypMu hR
    ((contDiff_norm_sq ℝ).sub contDiff_const) hballeq hsub hbdry
  obtain ⟨T, -, hNT⟩ := exists_nonTrappingOn_of_strictlyConvexOver contDiff_hypMu hR
    (contDiff_ballDefining ρ') (ball_eq_ballDefining hρ') isBounded_ball
    (by rw [closure_ball 0 hρ'.ne']; exact strictlyConvexOver_hyp hR hρ'2 hρ'R)
  have hNT' : IsNonTrappingOn contDiff_hypMu hR (ball (0 : E3) ρ') T := fun p hp θ hθ => by
    obtain ⟨t, ht, hout⟩ := hNT (p, θ) (subset_closure hp) (by rw [hθ]; constructor <;> norm_num)
    refine ⟨t, ⟨ht.1.lt_of_ne fun h0 => ?_, ht.2⟩, fun hin => hout (subset_closure hin)⟩
    rw [← h0, conformalGeodesicFlow_zero] at hout
    exact hout (subset_closure hp)
  exact CurvedTomographyVolumeRigidity3D.isMetricSimpleOn_conformal_ball contDiff_hypMu hR hρ'
    hρ'R hconj hconv hNT'

/-- **Ball convexity on the hyperbolic background**: for every cometric `G` equal to `g₀⁻¹` off
`closedBall 0 r` (including `G = g₀⁻¹` itself, `r = 0`), every `closedBall 0 ρ`, `r ≤ ρ`, is
geodesically convex for `G` (`1 + Dμ(x) x > 0` everywhere, `one_add_fderiv_hypMu_pos`). -/
theorem isMetricBallConvex_hyp_of_eqOn {r ρ : ℝ} (hrρ : r ≤ ρ)
    (hGK : ∀ z : E3, r < ‖z‖ → G z = heightCometric hypProfile z) :
    IsMetricBallConvex hG hR ρ :=
  isMetricBallConvex_of_eqOn hG hR contDiff_hypMu hrρ (fun z hz => hGK z hz)
    (fun z _ _ => one_add_fderiv_hypMu_pos z)

/-- **The semigeodesic gauge is the identity off the perturbation, hyperbolic ball** (rung R5b,
instance). Background `g₀ = e^{2 hypMu} δ` (sectional curvature `-1` on the slab `x₀ > -1/2`),
`Ω = ball 0 ρ`, `0 ≤ r < ρ < ρ' < 1/2`, `ρ' ≤ R`. If `g = G⁻¹` is simple on `ball 0 ρ'`, equal to
`g₀` off `closedBall 0 r`, and has the boundary distances of `g₀` on `∂Ω`
(`riemDist (closure Ω)`), then for `c ≤ -ρ`, `ρ ≤ b` the gauge `ψ` with start height `c` fixes
every `x ∉ closedBall 0 r` with `c ≤ x₀ ≤ b` whose vertical line stays in `closedBall 0 R`. -/
theorem gaugeMap_eq_self_hyp_ball {r ρ ρ' c b : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hρρ' : ρ < ρ')
    (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' ≤ R) (hc : c ≤ -ρ) (hb : ρ ≤ b) {g : AnisoMatR 3}
    (hg : ∀ x v, (g x).mulVec (G x v).ofLp = v.ofLp)
    (hU : IsMetricSimpleOn hG hR (ball (0 : E3) ρ'))
    (hGK : ∀ z ∉ closedBall (0 : E3) r, G z = heightCometric hypProfile z)
    (hdist : ∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
      riemDist (closure (ball (0 : E3) ρ)) g p p' =
        riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p')
    {x : E3} (hxK : x ∉ closedBall (0 : E3) r) (hcx : c ≤ x 0) (hxb : x 0 ≤ b)
    (hball : ∀ s ∈ Icc c b, ‖linePoint c x s‖ ≤ R) :
    gaugeMap hG hR hypProfile c x = x := by
  have hρ : 0 < ρ := lt_of_le_of_lt hr hrρ
  have hGK' : ∀ z : E3, r < ‖z‖ → G z = heightCometric hypProfile z := fun z hz =>
    hGK z (by rw [mem_closedBall_zero_iff, not_le]; exact hz)
  have hdist' : ∀ p : E3, ‖p‖ = ρ → ∀ p' : E3, ‖p'‖ = ρ →
      riemDist (closedBall (0 : E3) ρ) g p p' =
        riemDist (closedBall (0 : E3) ρ) (expConformalMetric hypMu) p p' := by
    intro p hp p' hp'
    have h := hdist p (by rw [frontier_ball 0 hρ.ne', mem_sphere_zero_iff_norm]; exact hp)
      p' (by rw [frontier_ball 0 hρ.ne', mem_sphere_zero_iff_norm]; exact hp')
    rwa [closure_ball 0 hρ.ne'] at h
  exact gaugeMap_eq_self_ball hG hR contDiff_hypProfile hr hrρ hc hb hg
    (fun x v => CurvedTomographyVolumeRigidity3D.expConformalMetric_mulVec_conformalCometric
      hypMu x v)
    hU (isMetricSimpleOn_hyp_ball hR (by linarith) hρ'2 hρ'R) (closedBall_subset_ball hρρ')
    (isMetricBallConvex_hyp_of_eqOn hG hR hrρ.le hGK')
    (isMetricBallConvex_hyp_of_eqOn (isCometric_height contDiff_hypProfile) hR (r := 0)
      (by linarith) fun _ _ => rfl)
    hGK' hdist' (by rw [mem_closedBall_zero_iff, not_le] at hxK; exact hxK) hcx hxb hball

end Hyperbolic

end MathlibExt.Analysis.Scattering.SemigeodesicGauge3D
