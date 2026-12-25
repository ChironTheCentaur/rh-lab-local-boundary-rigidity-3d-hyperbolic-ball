/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HyperbolicSimple3D
public import MathlibExt.Analysis.Scattering.NearFlatSimple3D
public import MathlibExt.Analysis.Scattering.CurvedTomographyVolumeRigidity3D

/-!
# Metrics near the hyperbolic background: convex spheres and non-trapping (BR1-Curved, rung R6)

STATUS: PARTIAL (session 1 of rung R6: convexity and non-trapping; no conjugate points is a
named hypothesis of the bundle, `simpleBallHyps_of_noConjugatePoints`).

Background: `G₀ = conformalCometric hypMu` (`= heightCometric hypProfile`), the cometric of the
hyperbolic metric `g₀ = (1 + x₀)⁻² δ` on the slab `x₀ > -1/2` (`HyperbolicBackground3D`). Domain:
Euclidean balls `ball 0 ρ`, `ρ < 1/2`.

* `metricFlow_eventuallyEq_of_eqOn`: two cometrics that agree on an open set `V` have the same
  geodesic flow near time `0` from every datum over `V` (ODE uniqueness).
* `IsMetricTouchFree U`: no unit geodesic through a boundary point of `U` stays in `closure U` for
  all times near `0` (the boundary is not touched from inside).
  `isMetricPolarConvexOn_of_touchFree`: this gives the geodesic convexity
  `IsMetricPolarConvexOn U` of `MetricExpDiffeo3D`.
  `isMetricTouchFree_of_eqOn`: touch-freeness only depends on `G` near `∂U`.
* `isMetricTouchFree_hyp_ball`: spheres `‖x‖ = r < 1/2` are touch-free for `g₀`
  (strict convexity, `isStrictlyConvexBoundary_ball`, through the conformal bridge).
* `isMetricTouchFree_near_hyp`, `isMetricPolarConvexOn_near_hyp`: if `G = G₀` off a closed
  `K ⊆ ball 0 r`, then `ball 0 r` is touch-free and geodesically convex for `G`, with **no
  smallness** (exact, as in the near-flat case).
* `time_le_of_rate`: a unit trajectory along which `d/dt ⟨x, ξ⟩ ≥ c > 0` stays in a set of radius
  `M` (with `|ξ| ≤ B`) for time at most `2 M B / c`.
* `isMetricNonTrappingOn_near_hyp`: if `‖G - G₀‖ ≤ δ` and `‖D(G - G₀)‖ ≤ δ` on `ball 0 ρ'`
  (`δ ≤ 1/16`, `ρ' < 1/2`), every unit `G`-geodesic leaves `ball 0 ρ'` by time `10`: along it
  `d/dt ⟨x, ξ⟩ = 1 - ⟨∂ₓH_G, x⟩ ≥ 1/3` (`unit_bounds_near_hyp`; for `G₀` the rate is
  `1 - ⟨ξ, G₀ ξ⟩ x₀ / (1 + x₀) ≥ 2/3`).
* `SimpleBallHyps`, `simpleBallHyps_of_noConjugatePoints`: the simplicity bundle on the ball from
  `MetricNoConjugatePointsOn` (session 2 of R6), and `simpleBallHyps_hyp`: the bundle for `g₀`
  itself, unconditional (non-vacuity).

No novelty is claimed for the mathematics (small perturbations of a simple metric are simple).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NearHypSimple3D

open Real Metric Set Filter Function
open scoped _root_.Topology RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D

variable {d : ℕ}

/-! ## Cometrics that agree on an open set have locally the same flow -/

section Agree

variable {G G' : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (hG' : IsCometric G')
  {R : ℝ} (hR : 0 < R)

include hR in
lemma hamCutoffField_eq_of_eqOn {V : Set (Ed d)} (hV : IsOpen V)
    (hGV : ∀ z ∈ V, G z = G' z) {q : Phase d} (hq : q.1 ∈ V) :
    hamCutoffField (metricHam G) hR q = hamCutoffField (metricHam G') hR q := by
  have hH : metricHam G =ᶠ[𝓝 q] metricHam G' := by
    filter_upwards [(hV.preimage continuous_fst).mem_nhds hq] with p hp
    simp only [metricHam, hGV p.1 hp]
  simp only [hamCutoffField, hamField, momGrad, posGrad, hH.fderiv_eq, hH.eq_of_nhds]

include hG hG' in
/-- **Local agreement of the flows.** If `G = G'` on an open `V ∋ q.1`, the two geodesic flows
from `q` agree for all times near `0`. -/
theorem metricFlow_eventuallyEq_of_eqOn {V : Set (Ed d)} (hV : IsOpen V)
    (hGV : ∀ z ∈ V, G z = G' z) {q : Phase d} (hq : q.1 ∈ V) :
    (fun t => metricFlow hG hR t q) =ᶠ[𝓝 (0 : ℝ)] fun t => metricFlow hG' hR t q := by
  obtain ⟨-, K, -, hK⟩ := hamCutoffField_bounds (contDiff_metricHam hG'.smooth) hR
    (isCoerciveOn_metricHam hG' R)
  have hc : Continuous fun t => metricFlow hG hR t q :=
    (metricFlow_contDiff hG hR 0).continuous.comp (continuous_const.prodMk continuous_id)
  have hW : ∀ᶠ t in 𝓝 (0 : ℝ), (metricFlow hG hR t q).1 ∈ V :=
    (continuous_fst.comp hc).continuousAt.preimage_mem_nhds
      (hV.mem_nhds (by simpa [metricFlow_zero] using hq))
  refine ODE_solution_unique_of_eventually (v := fun _ => hamCutoffField (metricHam G') hR)
    (s := fun _ => univ) (K := K) (Eventually.of_forall fun _ => hK.lipschitzOnWith) ?_ ?_
    (by rw [metricFlow_zero, metricFlow_zero])
  · filter_upwards [hW] with t ht
    refine ⟨?_, mem_univ _⟩
    rw [← hamCutoffField_eq_of_eqOn hR hV hGV ht]
    exact hamFlow_hasDerivAt _ hR _ q t
  · exact Eventually.of_forall fun t => ⟨hamFlow_hasDerivAt _ hR _ q t, mem_univ _⟩

end Agree

/-! ## Touch-free boundaries and geodesic convexity -/

section TouchFree

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- **Touch-free boundary** (geometric strict convexity): no unit-speed geodesic through a
boundary point of `U` stays in `closure U` for all times near `0`. -/
def IsMetricTouchFree (U : Set (Ed d)) : Prop :=
  ∀ q : Phase d, metricHam G q = 1 / 2 → q.1 ∈ frontier U →
    ¬ ∀ᶠ t in 𝓝 (0 : ℝ), (metricFlow hG hR t q).1 ∈ closure U

/-- **A touch-free boundary makes an open set geodesically convex**: a geodesic segment from a
point of `U`, lying in `closure U` and ending in `U`, lies in `U`. -/
theorem isMetricPolarConvexOn_of_touchFree {U : Set (Ed d)} (hUo : IsOpen U)
    (hT : IsMetricTouchFree hG hR U) : IsMetricPolarConvexOn hG hR U := by
  intro p hp ξ hξ hseg hend s hs
  by_contra hns
  set N := metricNorm G p ξ with hNdef
  set θ := metricDir G p ξ with hθdef
  have hN : 0 < N := metricNorm_pos hG hξ
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h => hns (by rw [h, one_smul]; exact hend)
  have hθ : metricHam G (p, θ) = 1 / 2 := metricHam_metricDir hG hξ
  have hx : ∀ t ∈ Ioc 0 N, (metricFlow hG hR t (p, θ)).1 ∈ closure U := fun t ht => by
    have hs' : t / N ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht.1 hN, (div_le_one hN).2 ht.2⟩
    have := hseg _ hs'
    rwa [metricExp_smul hG hR p ξ hs'.1, div_mul_cancel₀ _ hN.ne'] at this
  set t₀ := s * N with ht₀def
  have ht₀ : 0 < t₀ := mul_pos hs.1 hN
  have ht₀N : t₀ < N := by
    have := mul_lt_mul_of_pos_right hs1 hN; simpa [t₀] using this
  set q' := metricFlow hG hR t₀ (p, θ) with hq'def
  have hq'U : q'.1 ∉ U := by
    rw [metricExp_smul hG hR p ξ hs.1] at hns; exact hns
  have hq'f : q'.1 ∈ frontier U := by
    rw [hUo.frontier_eq]; exact ⟨hx t₀ ⟨ht₀, ht₀N.le⟩, hq'U⟩
  have hq'H : metricHam G q' = 1 / 2 := by rw [metricFlow_ham, hθ]
  apply hT q' hq'H hq'f
  filter_upwards [Ioo_mem_nhds (show -t₀ < 0 by linarith) (show 0 < N - t₀ by linarith)]
    with t ht
  rw [hq'def, ← metricFlow_add]
  exact hx _ ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **Touch-freeness only depends on `G` near `∂U`.** -/
theorem isMetricTouchFree_of_eqOn {G' : Ed d → Ed d →L[ℝ] Ed d} (hG' : IsCometric G')
    {U V : Set (Ed d)} (hV : IsOpen V) (hfV : frontier U ⊆ V) (hGV : ∀ z ∈ V, G z = G' z)
    (h' : IsMetricTouchFree hG' hR U) : IsMetricTouchFree hG hR U := by
  intro q hq hqf hev
  have hq' : metricHam G' q = 1 / 2 := by
    simp only [metricHam, ← hGV q.1 (hfV hqf)] at hq ⊢; exact hq
  apply h' q hq' hqf
  filter_upwards [hev, metricFlow_eventuallyEq_of_eqOn hG hG' hR hV hGV (hfV hqf)] with t h1 h2
  rwa [← h2]

end TouchFree

/-! ## Conformal metrics: strict convexity gives touch-free boundaries -/

section Conformal

variable {μ : Ed d → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

include hμ hR in
/-- A unit conformal geodesic through a point of `{ρ = 0}` (strictly convex boundary) cannot keep
`ρ ≤ 0` for all times near `0`. -/
theorem not_eventually_nonpos_of_strictlyConvex {ρ : Ed d → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hcvx : IsStrictlyConvexBoundary μ R ρ) {q : Phase d} (hq : conformalEnergy μ q = 1)
    (hqR : ‖q.1‖ < R) (hρ0 : ρ q.1 = 0) :
    ¬ ∀ᶠ t in 𝓝 (0 : ℝ), ρ (φ t q).1 ≤ 0 := by
  intro hev
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hρ1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (m := 1) (by norm_num)
  have hρ1d : Differentiable ℝ (fderiv ℝ ρ) := hρ1.differentiable (by norm_num)
  set x : ℝ → Ed d := fun t => (φ t q).1 with hxdef
  set vel : ℝ → Ed d := fun t => (φ t q).2 with hveldef
  have hxc : Continuous x := continuous_fst.comp
    ((conformalGeodesicFlow_contDiff hμ hR 0).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hx0 : x 0 = q.1 := by simp [x, conformalGeodesicFlow_zero]
  have hball : ∀ᶠ t in 𝓝 (0 : ℝ), ‖x t‖ < R :=
    (continuous_norm.comp hxc).continuousAt.eventually_lt continuousAt_const
      (by simpa [hx0] using hqR)
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 (hball.and hev)
  have hgeo : ∀ t, |t| < ε → HasDerivAt x (vel t) t ∧
      HasDerivAt vel ((conformalSpray μ (φ t q)).2) t := fun t ht => by
    have hd : dist t 0 < ε := by simpa [Real.dist_eq] using ht
    obtain ⟨-, h1, h2, -⟩ := conformalGeodesicFlow_isGeodesic hμ hR hq (hεs hd).1.le
    exact ⟨h1, h2⟩
  set G₁ : ℝ → ℝ := fun t => fderiv ℝ ρ (x t) (vel t) with hG₁def
  have hg' : ∀ t, |t| < ε → HasDerivAt (fun t => ρ (x t)) (G₁ t) t := fun t ht =>
    (hρd (x t)).hasFDerivAt.comp_hasDerivAt t (hgeo t ht).1
  have h0ε : |(0 : ℝ)| < ε := by simpa using hε
  have hG₁' : HasDerivAt G₁ (fderiv ℝ (fderiv ℝ ρ) (x 0) (vel 0) (vel 0) +
      fderiv ℝ ρ (x 0) (conformalSpray μ (φ 0 q)).2) 0 := by
    have hc := (hρ1d (x 0)).hasFDerivAt.comp_hasDerivAt 0 (hgeo 0 h0ε).1
    exact hc.clm_apply (hgeo 0 h0ε).2
  have hg0 : ρ (x 0) = 0 := by rw [hx0, hρ0]
  have hmax : IsLocalMax (fun t => ρ (x t)) 0 := by
    filter_upwards [hev] with t ht
    simp only [hg0]; exact ht
  have hG₁0 : G₁ 0 = 0 := hmax.hasDerivAt_eq_zero (hg' 0 h0ε)
  have hpos : 0 < fderiv ℝ (fderiv ℝ ρ) (x 0) (vel 0) (vel 0) +
      fderiv ℝ ρ (x 0) (conformalSpray μ (φ 0 q)).2 := by
    have hE : conformalEnergy μ (φ 0 q) = 1 := by rw [conformalGeodesicFlow_energy, hq]
    exact hcvx (φ 0 q) hE (hεs (by simpa using hε)).1.le hg0 hG₁0
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hG₁').eventually (lt_mem_nhds hpos)
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G₁ t := by
    filter_upwards [nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht) hslope,
      self_mem_nhdsWithin] with t ht htt
    rw [slope_def_field, hG₁0, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right htt).1 ht
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hright
  set t₁ := min (u / 2) (ε / 2) with ht₁def
  have ht₁ : 0 < t₁ := lt_min (by linarith [hu.out]) (by linarith)
  have ht₁u : t₁ < u := (min_le_left _ _).trans_lt (by linarith [hu.out])
  have ht₁ε : t₁ < ε := (min_le_right _ _).trans_lt (by linarith)
  have habs : ∀ t ∈ Icc 0 t₁, |t| < ε := fun t ht => by
    rw [abs_of_nonneg ht.1]; linarith [ht.2]
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t => ρ (x t)) G₁ ht₁
    (fun t ht => (hg' t (habs t ht)).continuousAt.continuousWithinAt)
    (fun t ht => hg' t (habs t (Ioo_subset_Icc_self ht)))
  have hξpos : 0 < G₁ ξ := hsub ⟨hξ.1, hξ.2.trans ht₁u⟩
  rw [hξeq, hg0, sub_zero, sub_zero] at hξpos
  have h1 : ρ (x t₁) ≤ 0 := (hεs (by rw [Real.dist_eq, sub_zero]; exact habs t₁ ⟨ht₁.le, le_rfl⟩)).2
  have := (div_pos_iff_of_pos_right ht₁).1 hξpos
  linarith

include hμ in
/-- **Strictly convex spheres are touch-free** for the conformal cometric (via the momentum map
`toMomentum`). -/
theorem isMetricTouchFree_conformal_ball {r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hbdry : IsStrictlyConvexBoundary μ R (fun x : Ed d => ‖x‖ ^ 2 - r ^ 2)) :
    IsMetricTouchFree (isCometric_conformal hμ) hR (ball (0 : Ed d) r) := by
  intro q hq hqf hev
  rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at hqf
  rw [closure_ball 0 hr.ne'] at hev
  set p : Phase d := (q.1, Real.exp (-2 * μ q.1) • q.2) with hpdef
  have hpq : toMomentum μ p = q := by
    simp only [toMomentum, p, smul_smul]
    rw [← Real.exp_add, show 2 * μ q.1 + -2 * μ q.1 = 0 by ring, Real.exp_zero, one_smul]
  have hE : conformalEnergy μ p = 1 := by
    have h' := metricHam_toMomentum (μ := μ) p
    rw [hpq] at h'
    linarith
  refine not_eventually_nonpos_of_strictlyConvex hμ hR ((contDiff_norm_sq ℝ).sub contDiff_const)
    hbdry hE (by simpa [p, hqf] using hrR) (by simp [p, hqf]) ?_
  filter_upwards [hev] with t ht
  have h2 := toMomentum_conformalGeodesicFlow hμ hR t p
  rw [hpq] at h2
  have hpos : (metricFlow (isCometric_conformal hμ) hR t q).1 =
      (conformalGeodesicFlow hμ hR t p).1 := by rw [← h2]; rfl
  rw [hpos, mem_closedBall_zero_iff] at ht
  have : ‖(conformalGeodesicFlow hμ hR t p).1‖ ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ht 2
  linarith

end Conformal

/-! ## Non-trapping from a rate bound -/

section Rate

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

include hG hR in
/-- **Time bound from a rate.** If on `S` (radius `M ≤ R`) every unit covector has `|ξ| ≤ B` and
`d/dt ⟨x, ξ⟩ = 1 - ⟨∂ₓH, x⟩ ≥ c > 0`, a unit trajectory staying in `S` on `[0, T]` has
`c T ≤ 2 M B`. -/
theorem time_le_of_rate {S : Set (Ed d)} {M B c : ℝ}
    (hM : ∀ z ∈ S, ‖z‖ ≤ M) (hMR : M ≤ R)
    (hB : ∀ z ∈ S, ∀ ξ : Ed d, ⟪ξ, G z ξ⟫ = 1 → ‖ξ‖ ≤ B)
    (hrate : ∀ z ∈ S, ∀ ξ : Ed d, ⟪ξ, G z ξ⟫ = 1 → c ≤ 1 - ⟪posGrad (metricHam G) (z, ξ), z⟫)
    {q : Phase d} (hq : metricHam G q = 1 / 2) {T : ℝ} (hT : 0 ≤ T)
    (hin : ∀ t ∈ Icc 0 T, (metricFlow hG hR t q).1 ∈ S) : c * T ≤ 2 * (M * B) := by
  have hqb : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by rw [hq]; norm_num
  have hu : ∀ t, ⟪(metricFlow hG hR t q).2, G (metricFlow hG hR t q).1
      (metricFlow hG hR t q).2⟫ = 1 := fun t => by
    have h := metricFlow_unitSpeed hG hR hq t; rw [real_inner_comm] at h; exact h
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hin 0 ⟨le_rfl, hT⟩))
  set f := fun t => ⟪(metricFlow hG hR t q).1, (metricFlow hG hR t q).2⟫ with hf
  have hderiv : ∀ t ∈ Icc 0 T, ∃ f', HasDerivAt f f' t ∧ c ≤ f' := by
    intro t ht
    have hx := hM _ (hin t ht)
    have hvel := metricFlow_velocity hG hR hqb (hx.trans hMR)
    have hmom := metricFlow_momentum hG hR hqb (hx.trans hMR)
    refine ⟨_, hvel.inner ℝ hmom, ?_⟩
    have hr := hrate _ (hin t ht) _ (hu t)
    rw [Prod.mk.eta] at hr
    have hu' := metricFlow_unitSpeed hG hR hq t
    rw [inner_neg_right, real_inner_comm (posGrad _ _), hu']
    linarith
  set g := fun t => f t - c * t with hg
  have hgd : ∀ t ∈ Icc 0 T, ∃ g', HasDerivAt g g' t ∧ 0 ≤ g' := by
    intro t ht
    obtain ⟨f', hf', hf'1⟩ := hderiv t ht
    exact ⟨f' - c, hf'.sub ((hasDerivAt_id t).const_mul c |>.congr_deriv (by simp)),
      by linarith⟩
  have hmono : MonotoneOn g (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
    · intro t ht
      obtain ⟨g', hg', -⟩ := hgd t ht
      exact hg'.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨g', hg', -⟩ := hgd t (Ioo_subset_Icc_self ht)
      exact hg'.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨g', hg', hg'0⟩ := hgd t (Ioo_subset_Icc_self ht)
      rw [hg'.deriv]; exact hg'0
  have h0T := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hfb : ∀ t ∈ Icc 0 T, |f t| ≤ M * B := by
    intro t ht
    calc |f t| ≤ ‖(metricFlow hG hR t q).1‖ * ‖(metricFlow hG hR t q).2‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ M * B := mul_le_mul (hM _ (hin t ht)) (hB _ (hin t ht) _ (hu t)) (norm_nonneg _) hM0
  have hf0 := abs_le.1 (hfb 0 ⟨le_rfl, hT⟩)
  have hfT := abs_le.1 (hfb T ⟨hT, le_rfl⟩)
  simp only [hg] at h0T
  linarith

include hG in
/-- `⟨∂ₓH_G, a⟩ = ⟨∂ₓH_{G'}, a⟩ + ½ ⟨ξ, D(G - G')(x)[a] ξ⟩`. -/
lemma inner_posGrad_eq_add {G' : Ed d → Ed d →L[ℝ] Ed d} (hG' : IsCometric G') (q : Phase d)
    (a : Ed d) : ⟪posGrad (metricHam G) q, a⟫ = ⟪posGrad (metricHam G') q, a⟫ +
      1 / 2 * ⟪q.2, fderiv ℝ (fun y => G y - G' y) q.1 a q.2⟫ := by
  rw [NearFlatSimple3D.inner_posGrad_metricHam hG, NearFlatSimple3D.inner_posGrad_metricHam hG',
    show (fun y => G y - G' y) = G - G' from rfl,
    fderiv_sub (hG.smooth.differentiable (by simp) q.1)
      (hG'.smooth.differentiable (by simp) q.1)]
  simp only [sub_apply, inner_sub_right]
  ring

end Rate

/-! ## The hyperbolic background -/

section Hyp

local notation "E3" => Ed 3
local notation "G₀" => conformalCometric hypMu

variable {R : ℝ} (hR : 0 < R)

/-- The background cometric is the height cometric of `SemigeodesicGauge3D` at `m = hypProfile`
(definitionally). -/
lemma hypCometric_eq (x : E3) : G₀ x = Real.exp (-2 * hypProfile (x 0)) •
    ContinuousLinearMap.id ℝ E3 := rfl

/-- **Spheres of radius `< 1/2` are touch-free for `g₀`.** -/
theorem isMetricTouchFree_hyp_ball {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    IsMetricTouchFree (isCometric_conformal contDiff_hypMu) hR (ball (0 : E3) r) :=
  isMetricTouchFree_conformal_ball contDiff_hypMu hR hr hrR
    (isStrictlyConvexBoundary_ball R r fun x _ => by linarith [one_add_fderiv_hypMu_pos x])

/-- **Exact convexity of spheres for `G`.** If `G = G₀` off a closed `K ⊆ ball 0 r`, the sphere
`‖x‖ = r` is touch-free for `G`. No smallness. -/
theorem isMetricTouchFree_near_hyp {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {K : Set E3}
    (hK : IsClosed K) {r : ℝ} (hr : 0 < r) (hrR : r < R) (hKr : K ⊆ ball 0 r)
    (hGK : ∀ z ∉ K, G z = G₀ z) : IsMetricTouchFree hG hR (ball (0 : E3) r) :=
  isMetricTouchFree_of_eqOn hG hR (isCometric_conformal contDiff_hypMu) hK.isOpen_compl
    (fun z hz hzK => by
      rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at hz
      have := mem_ball_zero_iff.1 (hKr hzK)
      linarith)
    (fun z hz => hGK z hz) (isMetricTouchFree_hyp_ball hR hr hrR)

/-- **Geodesic convexity of `ball 0 r` for `G`** (`G = G₀` off a closed `K ⊆ ball 0 r`). -/
theorem isMetricPolarConvexOn_near_hyp {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {K : Set E3}
    (hK : IsClosed K) {r : ℝ} (hr : 0 < r) (hrR : r < R) (hKr : K ⊆ ball 0 r)
    (hGK : ∀ z ∉ K, G z = G₀ z) : IsMetricPolarConvexOn hG hR (ball (0 : E3) r) :=
  isMetricPolarConvexOn_of_touchFree hG hR isOpen_ball
    (isMetricTouchFree_near_hyp hR hG hK hr hrR hKr hGK)

lemma exp_neg_two_hypMu {z : E3} (hz : -1 / 2 ≤ z 0) :
    Real.exp (-2 * hypMu z) = (1 + z 0) ^ 2 := by
  rw [show -2 * hypMu z = -(2 * hypMu z) by ring, Real.exp_neg, exp_two_hypMu hz, inv_inv]

/-- **Pointwise bounds on the unit shell near `G₀`.** For `‖z‖ < 1/2`, `‖G z - G₀ z‖ ≤ δ`,
`‖D(G - G₀)(z)‖ ≤ δ`, `δ ≤ 1/16` and `⟨ξ, G z ξ⟫ = 1`: `|ξ| ≤ 3` and the rate
`1 - ⟨∂ₓH_G(z, ξ), z⟩` is at least `1/3`. -/
theorem unit_bounds_near_hyp {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {δ : ℝ}
    (hδ : δ ≤ 1 / 16) {z : E3} (hz : ‖z‖ < 1 / 2) (h0 : ‖G z - G₀ z‖ ≤ δ)
    (h1 : ‖fderiv ℝ (fun y => G y - G₀ y) z‖ ≤ δ) {ξ : E3} (hξ : ⟪ξ, G z ξ⟫ = 1) :
    ‖ξ‖ ≤ 3 ∧ 1 / 3 ≤ 1 - ⟪posGrad (metricHam G) (z, ξ), z⟫ := by
  have hz0 := CurvedPestovNoReturn3D.abs_apply_le_norm z
  have hz0l : -1 / 2 < z 0 := by linarith [neg_abs_le (z 0)]
  have hz0u : z 0 < 1 / 2 := by linarith [le_abs_self (z 0)]
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h0
  set A := ⟪ξ, G₀ z ξ⟫ with hAdef
  have hA : A = (1 + z 0) ^ 2 * ‖ξ‖ ^ 2 := by
    rw [hAdef, hypCometric_eq]
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [← exp_neg_two_hypMu hz0l.le]; rfl
  set D := ⟪ξ, (G z - G₀ z) ξ⟫ with hDdef
  have hAD : 1 = A + D := by
    rw [← hξ, hAdef, hDdef, sub_apply, inner_sub_right]; ring
  have hD : |D| ≤ δ * ‖ξ‖ ^ 2 := by
    calc |D| ≤ ‖ξ‖ * ‖(G z - G₀ z) ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖G z - G₀ z‖ * ‖ξ‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖ξ‖ * (δ * ‖ξ‖) := by gcongr
      _ = δ * ‖ξ‖ ^ 2 := by ring
  have hsq : (1 / 4 : ℝ) ≤ (1 + z 0) ^ 2 := by nlinarith
  have hξ2 : ‖ξ‖ ^ 2 ≤ 16 / 3 := by
    have := neg_abs_le D
    have : (1 / 4 : ℝ) * ‖ξ‖ ^ 2 ≤ A := by rw [hA]; gcongr
    nlinarith [sq_nonneg ‖ξ‖]
  have hξ3 : ‖ξ‖ ≤ 3 := by nlinarith [norm_nonneg ξ]
  refine ⟨hξ3, ?_⟩
  -- the background term
  have hP0 : ⟪posGrad (metricHam G₀) (z, ξ), z⟫ = A * ((1 + z 0)⁻¹ * z 0) := by
    rw [posGrad_conformal contDiff_hypMu, real_inner_smul_left, inner_gradient, fderiv_hypMu,
      hypRate_eq hz0l.le, hA, exp_neg_two_hypMu hz0l.le]
    ring
  have hw : (1 + z 0)⁻¹ * z 0 ≤ 1 / 3 := by
    rw [inv_mul_le_iff₀ (by linarith)]; linarith
  have hA43 : A ≤ 4 / 3 := by
    have := le_abs_self D
    have : -D ≤ δ * ‖ξ‖ ^ 2 := by linarith [neg_abs_le D]
    nlinarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hP0b : A * ((1 + z 0)⁻¹ * z 0) ≤ 4 / 9 := by
    rcases le_total 0 ((1 + z 0)⁻¹ * z 0) with h | h
    · nlinarith
    · nlinarith
  -- the perturbation term
  have hP1 : |1 / 2 * ⟪ξ, fderiv ℝ (fun y => G y - G₀ y) z z ξ⟫| ≤ 1 / 12 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : |⟪ξ, fderiv ℝ (fun y => G y - G₀ y) z z ξ⟫| ≤ δ * ‖z‖ * ‖ξ‖ ^ 2 := by
      calc _ ≤ ‖ξ‖ * ‖fderiv ℝ (fun y => G y - G₀ y) z z ξ‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖ξ‖ * (‖fderiv ℝ (fun y => G y - G₀ y) z z‖ * ‖ξ‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖ξ‖ * ((‖fderiv ℝ (fun y => G y - G₀ y) z‖ * ‖z‖) * ‖ξ‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖ξ‖ * ((δ * ‖z‖) * ‖ξ‖) := by gcongr
        _ = δ * ‖z‖ * ‖ξ‖ ^ 2 := by ring
    have hb : δ * ‖z‖ * ‖ξ‖ ^ 2 ≤ 1 / 16 * (1 / 2) * (16 / 3) := by
      gcongr
    linarith
  have hsplit := inner_posGrad_eq_add hG (isCometric_conformal contDiff_hypMu) (z, ξ) z
  have := le_abs_self (1 / 2 * ⟪ξ, fderiv ℝ (fun y => G y - G₀ y) z z ξ⟫)
  simp only at hsplit
  linarith

/-- **Non-trapping near `G₀`.** If `‖G - G₀‖ ≤ δ` and `‖D(G - G₀)‖ ≤ δ` on `ball 0 ρ'`,
`δ ≤ 1/16`, `ρ' < 1/2`, `ρ' ≤ R`, every unit `G`-geodesic from the ball leaves it by time `10`. -/
theorem isMetricNonTrappingOn_near_hyp {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) {δ : ℝ}
    (hδ : δ ≤ 1 / 16) {ρ' : ℝ} (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' ≤ R)
    (h0 : ∀ z ∈ ball (0 : E3) ρ', ‖G z - G₀ z‖ ≤ δ)
    (h1 : ∀ z ∈ ball (0 : E3) ρ', ‖fderiv ℝ (fun y => G y - G₀ y) z‖ ≤ δ) :
    IsMetricNonTrappingOn hG hR (ball (0 : E3) ρ') 10 := by
  intro p hp θ hθ
  by_contra hno
  push Not at hno
  have hsmall : ∀ z ∈ ball (0 : E3) ρ', ‖z‖ < 1 / 2 := fun z hz => by
    have := mem_ball_zero_iff.1 hz; linarith
  have h := time_le_of_rate hG hR (S := ball (0 : E3) ρ') (M := ρ') (B := 3) (c := 1 / 3)
    (fun z hz => (mem_ball_zero_iff.1 hz).le) hρ'R
    (fun z hz ξ hξ => (unit_bounds_near_hyp hG hδ (hsmall z hz) (h0 z hz) (h1 z hz) hξ).1)
    (fun z hz ξ hξ => (unit_bounds_near_hyp hG hδ (hsmall z hz) (h0 z hz) (h1 z hz) hξ).2)
    hθ (T := 10) (by norm_num) (fun t ht => by
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, metricFlow_zero]; exact hp
      · exact hno t ⟨h, ht.2⟩)
  linarith

/-- **The simplicity bundle on the ball** (what the ball assembly consumes): `G` is simple on
`ball 0 ρ'`, non-trapping there with time `10`, and every sphere `‖x‖ = s`, `r < s ≤ ρ'`, is
touch-free, so every `ball 0 s` is geodesically convex. -/
structure SimpleBallHyps {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G) (hR : 0 < R)
    (r ρ' : ℝ) : Prop where
  simple : IsMetricSimpleOn hG hR (ball (0 : E3) ρ')
  nonTrapping : IsMetricNonTrappingOn hG hR (ball (0 : E3) ρ') 10
  touchFree : ∀ s, r < s → s ≤ ρ' → IsMetricTouchFree hG hR (ball (0 : E3) s)
  convex : ∀ s, r < s → s ≤ ρ' → IsMetricPolarConvexOn hG hR (ball (0 : E3) s)

/-- **The bundle from no conjugate points** (R6 session 1): for `0 < r < ρ' < 1/2`, `ρ' < R`,
`G = G₀` off `closedBall 0 r` and `C¹`-closeness `δ ≤ 1/16` on `ball 0 ρ'`, the only remaining
input is `MetricNoConjugatePointsOn` on `ball 0 ρ'`. -/
theorem simpleBallHyps_of_noConjugatePoints {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G)
    {δ r ρ' : ℝ} (hr : 0 < r) (hrρ' : r < ρ') (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' < R)
    (hδ : δ ≤ 1 / 16) (hGK : ∀ z ∉ closedBall (0 : E3) r, G z = G₀ z)
    (h0 : ∀ z ∈ ball (0 : E3) ρ', ‖G z - G₀ z‖ ≤ δ)
    (h1 : ∀ z ∈ ball (0 : E3) ρ', ‖fderiv ℝ (fun y => G y - G₀ y) z‖ ≤ δ)
    (hconj : MetricNoConjugatePointsOn hG hR (ball (0 : E3) ρ')) :
    SimpleBallHyps hG hR r ρ' := by
  have htf : ∀ s, r < s → s ≤ ρ' → IsMetricTouchFree hG hR (ball (0 : E3) s) :=
    fun s hs hsρ => isMetricTouchFree_near_hyp hR hG isClosed_closedBall (hr.trans hs)
      (hsρ.trans_lt hρ'R) (closedBall_subset_ball hs) hGK
  have hcv : ∀ s, r < s → s ≤ ρ' → IsMetricPolarConvexOn hG hR (ball (0 : E3) s) :=
    fun s hs hsρ => isMetricPolarConvexOn_of_touchFree hG hR isOpen_ball (htf s hs hsρ)
  have hNT := isMetricNonTrappingOn_near_hyp hR hG hδ hρ'2 hρ'R.le h0 h1
  exact ⟨isMetricSimpleOn_of_noConjugatePoints_of_convex hG hR isOpen_ball
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρ'R.le)) (convex_ball 0 ρ')
    ⟨0, mem_ball_self (hr.trans hrρ')⟩ hconj (hcv ρ' hrρ' le_rfl) hNT, hNT, htf, hcv⟩

/-- Same, with the smallness in `iteratedFDeriv` form (`k ≤ 1`, all `x`), the form the
assembly uses (`‖D^k(G - G₀)‖ ≤ δ`). -/
theorem simpleBallHyps_of_noConjugatePoints_iter {G : E3 → E3 →L[ℝ] E3} (hG : IsCometric G)
    {δ r ρ' : ℝ} (hr : 0 < r) (hrρ' : r < ρ') (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' < R)
    (hδ : δ ≤ 1 / 16) (hGK : ∀ z ∉ closedBall (0 : E3) r, G z = G₀ z)
    (hk : ∀ k ≤ 1, ∀ x, ‖iteratedFDeriv ℝ k (fun y => G y - G₀ y) x‖ ≤ δ)
    (hconj : MetricNoConjugatePointsOn hG hR (ball (0 : E3) ρ')) :
    SimpleBallHyps hG hR r ρ' :=
  simpleBallHyps_of_noConjugatePoints hR hG hr hrρ' hρ'2 hρ'R hδ hGK
    (fun z _ => by simpa [norm_iteratedFDeriv_zero] using hk 0 (by norm_num) z)
    (fun z _ => by simpa [norm_iteratedFDeriv_one] using hk 1 le_rfl z)
    hconj

/-- **Non-vacuity: the bundle holds for `g₀` itself**, unconditionally (no conjugate points
from curvature `-1`, `ConformalNoConjugateCurvature3D`). -/
theorem simpleBallHyps_hyp {r ρ' : ℝ} (hr : 0 < r) (hrρ' : r < ρ') (hρ'2 : ρ' < 1 / 2)
    (hρ'R : ρ' < R) : SimpleBallHyps (isCometric_conformal contDiff_hypMu) hR r ρ' := by
  refine simpleBallHyps_of_noConjugatePoints hR (isCometric_conformal contDiff_hypMu) (δ := 0)
    hr hrρ' hρ'2 hρ'R (by norm_num) (fun _ _ => rfl) (fun z _ => by simp)
    (fun z _ => by
      have : fderiv ℝ (fun y => G₀ y - G₀ y) z = 0 := by simp
      rw [this]; exact (norm_zero (E := E3 →L[ℝ] E3 →L[ℝ] E3)).le) ?_
  exact CurvedTomographyVolumeRigidity3D.metricNoConjugatePointsOn_conformal contDiff_hypMu hR
    (ConformalNoConjugateSmall3D.noConjugatePointsOn_of_curvForm_nonneg _ hR
      (ball_subset_ball hρ'R.le) fun x hx X Y =>
        HyperbolicSimple3D.curvForm_conf_hyp_nonneg (HyperbolicSimple3D.slab_of_mem_ball hρ'2 hx)
          X Y)

end Hyp

end MathlibExt.Analysis.Scattering.NearHypSimple3D
