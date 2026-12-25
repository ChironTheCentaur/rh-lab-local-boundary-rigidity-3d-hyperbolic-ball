/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarInverse3D
public import MathlibExt.Analysis.Scattering.HyperbolicSimple3D

/-!
# The ray upper bound on the hyperbolic ball (BR1-Curved, rung R3c)

For the hyperbolic background `g₀ = e^{2μ} δ` of `HyperbolicBackground3D` and `Ω = ball 0 ρ`,
`0 < ρ < ρ' < 1/2`, `U = ball 0 ρ'`, this file instantiates the corrector bound of rung R3b with
base points on a shell `P = {ρ₂ ≤ |x| ≤ ρ₁}` (`radialCorrectorBound_hyp`), proves that every
backward unit geodesic from `Ω` reaches `P` before leaving `U` (`hback_hyp`, the first backward
time it reaches `|x| = ρ₂`), and concludes the quadratic upper bound

  `I f ≤ C₀ M²`   from `d_g ≤ d_{g₀}` on `∂Ω × ∂Ω`, `g = g₀ + f`, `|f|, |Df| ≤ M`

(`rayTensor_le_hyp`), with no named hypothesis left: `RadialCorrectorBound` is discharged.

No novelty is claimed for the mathematics (on paper: the standard calibration argument).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HyperbolicRayUpper3D

open Real Metric Set Filter
open scoped _root_.Topology
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.HyperbolicSimple3D
open MathlibExt.Analysis.Scattering.CurvedPestovNoReturn3D
  (contDiff_ballDefining ball_eq_ballDefining)
open MathlibExt.Analysis.Scattering.CurvedPestovStrictConvex3D
  (exists_nonTrappingOn_of_strictlyConvexOver)
open MathlibExt.Analysis.Scattering.CurvedPestovStability3D (rayTensor)
open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D (sphereLift)
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D (riemDist)
open MathlibExt.Analysis.Scattering.BoundaryLengthComparison3D (perturbedMetric)
open MathlibExt.Analysis.Scattering.RayUpperBound3D (RadialCorrectorBound)

local notation "E3" => Ed 3

variable {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow contDiff_hypMu hR

/-- Hyperbolic balls are non-trapping. -/
lemma exists_nonTrapping_hyp_ball {r : ℝ} (hr : 0 < r) (hr2 : r < 1 / 2) (hrR : r ≤ R) :
    ∃ T : ℝ, IsNonTrappingOn contDiff_hypMu hR (ball (0 : E3) r) T := by
  obtain ⟨T, -, hNT⟩ := exists_nonTrappingOn_of_strictlyConvexOver contDiff_hypMu hR
    (contDiff_ballDefining r) (ball_eq_ballDefining hr) isBounded_ball
    (by rw [closure_ball 0 hr.ne']; exact strictlyConvexOver_hyp hR hr2 hrR)
  refine ⟨T, fun p hp θ hθ => ?_⟩
  obtain ⟨t, ht, hout⟩ := hNT (p, θ) (subset_closure hp) (by rw [hθ]; constructor <;> norm_num)
  refine ⟨t, ⟨ht.1.lt_of_ne fun h0 => ?_, ht.2⟩, fun hin => hout (subset_closure hin)⟩
  rw [← h0, conformalGeodesicFlow_zero] at hout
  exact hout (subset_closure hp)

/-- **The corrector bound on the hyperbolic ball**, base points on the shell
`{ρ₂ ≤ |x| ≤ ρ₁}`, `ρ < ρ₂ ≤ ρ₁ < ρ' < 1/2`. -/
theorem radialCorrectorBound_hyp {ρ ρ₂ ρ₁ ρ' : ℝ} (hρ : 0 < ρ) (hρ₂ : ρ < ρ₂) (h₂₁ : ρ₂ ≤ ρ₁)
    (h₁' : ρ₁ < ρ') (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ RadialCorrectorBound contDiff_hypMu hR (ball (0 : E3) ρ') (ball 0 ρ)
      (closedBall 0 ρ₁ \ ball 0 ρ₂) C := by
  set r := (ρ₁ + ρ') / 2
  have hr0 : 0 < r := by simp only [r]; linarith
  have hr1 : ρ₁ < r := by simp only [r]; linarith
  have hr' : r < ρ' := by simp only [r]; linarith
  obtain ⟨T, hNT⟩ := exists_nonTrapping_hyp_ball hR hr0 (by linarith) (by linarith)
  refine PolarInverse3D.exists_radialCorrectorBound
    (isSimpleOn_hyp_ball hR (by linarith) hρ'2 hρ'R)
    (isSimpleOn_hyp_ball hR hr0 (by linarith) (by linarith)) hNT ?_
    ((isCompact_closedBall _ _).diff isOpen_ball) ?_ ?_ ?_
  · rw [closure_ball 0 hr0.ne']; exact closedBall_subset_ball hr'
  · exact sdiff_subset.trans (closedBall_subset_ball hr1)
  · rw [closure_ball 0 hρ.ne']; exact closedBall_subset_ball (by linarith)
  · rw [closure_ball 0 hρ.ne', disjoint_iff_forall_ne]
    rintro x ⟨-, hx⟩ y hy rfl
    have h1 : ρ₂ ≤ ‖x‖ := by simpa using hx
    have h2 : ‖x‖ ≤ ρ := by simpa using hy
    linarith

/-- **Backward geodesics from `Ω` reach the shell inside `U`.** For `x ∈ ball 0 ρ` and a unit
`s`, the first backward time `t₀ < 0` with `|x(t₀)| = ρ₂` has `x(t₀)` on the shell
`{ρ₂ ≤ |x| ≤ ρ₁}`, outside `closedBall 0 ρ`, and `|x(t)| ≤ ρ₂ < ρ'` on `[t₀, 0]`. -/
theorem hback_hyp {ρ ρ₂ ρ₁ ρ' : ℝ} (hρ : 0 < ρ) (hρ₂ : ρ < ρ₂) (h₂₁ : ρ₂ ≤ ρ₁)
    (h₁' : ρ₁ < ρ') (hρ'2 : ρ' < 1 / 2) (hρ'R : ρ' ≤ R) :
    ∀ x ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 → ∃ t₀ < 0,
      (φ t₀ (sphereLift hypMu (x, s))).1 ∈ closedBall 0 ρ₁ \ ball 0 ρ₂ ∧
      (φ t₀ (sphereLift hypMu (x, s))).1 ∉ closure (ball (0 : E3) ρ) ∧
      ∀ t ∈ Icc t₀ 0, (φ t (sphereLift hypMu (x, s))).1 ∈ ball (0 : E3) ρ' := by
  have hρ₂0 : 0 < ρ₂ := by linarith
  obtain ⟨T, hT0, hT⟩ := CurvedRaySmall3D.exists_exit_time contDiff_hypMu hR
    (contDiff_ballDefining ρ₂) (convexFoliation_hyp hR ρ₂) (ball_eq_ballDefining hρ₂0)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
    (by rw [closure_ball 0 hρ₂0.ne']; exact strictlyConvexOver_hyp hR (by linarith) (by linarith))
    (subset_refl _)
  intro x hx s hs
  set γ : ℝ → E3 := fun t => (φ t (sphereLift hypMu (x, s))).1 with hγdef
  have hγc : Continuous γ :=
    continuous_fst.comp ((conformalGeodesicFlow_contDiff contDiff_hypMu hR 0).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hx₂ : x ∈ ball (0 : E3) ρ₂ := ball_subset_ball hρ₂.le hx
  have hγ0 : γ 0 = x := by
    simp only [hγdef, conformalGeodesicFlow_zero]; rfl
  have hγ0n : ‖γ 0‖ < ρ₂ := by rw [hγ0]; simpa using hx₂
  set S : Set ℝ := {t | t ∈ Icc (-T) 0 ∧ ρ₂ ≤ ‖γ t‖} with hSdef
  have hTS : -T ∈ S := by
    refine ⟨⟨le_rfl, by linarith⟩, ?_⟩
    have := hT x hx₂ s hs (-T) (by rw [abs_neg, abs_of_nonneg hT0])
    simpa using this
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hγc.norm)
  have hSb : BddAbove S := ⟨0, fun t ht => ht.1.2⟩
  set t₀ := sSup S with ht₀def
  have ht₀S : t₀ ∈ S := hSc.csSup_mem ⟨-T, hTS⟩ hSb
  have ht₀0 : t₀ < 0 := by
    rcases ht₀S.1.2.lt_or_eq with h | h
    · exact h
    · exfalso; have := ht₀S.2; rw [h] at this; linarith
  have hafter : ∀ t ∈ Ioc t₀ 0, ‖γ t‖ < ρ₂ := by
    intro t ht
    by_contra hle; push Not at hle
    have : t ∈ S := ⟨⟨by linarith [ht₀S.1.1, ht.1], ht.2⟩, hle⟩
    have := le_csSup hSb this
    linarith [ht.1]
  have hle₂ : ‖γ t₀‖ ≤ ρ₂ := by
    have htend : Tendsto (fun t => ‖γ t‖) (𝓝[>] t₀) (𝓝 ‖γ t₀‖) :=
      (hγc.norm.tendsto t₀).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀0] with t ht
    exact (hafter t ⟨ht.1, ht.2.le⟩).le
  refine ⟨t₀, ht₀0, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa using hle₂.trans h₂₁
  · have := ht₀S.2; simpa using this
  · rw [closure_ball 0 hρ.ne']
    intro h
    have h1 : ‖γ t₀‖ ≤ ρ := by simpa using h
    linarith [ht₀S.2]
  · intro t ht
    have : ‖γ t‖ ≤ ρ₂ := by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]; exact hle₂
      · exact (hafter t ⟨h, ht.2⟩).le
    simpa using (show ‖γ t‖ < ρ' by linarith)

/-- **The quadratic ray upper bound on the hyperbolic ball (rung 2d-3), unconditional.** For
`Ω = ball 0 ρ`, `0 < ρ < ρ' < 1/2`, `ρ' ≤ R`, there is `C₀ ≥ 0` such that every `C¹` tensor `f`
supported in `Ω` with `|f|, |Df| ≤ M` and `d_g ≤ d_{g₀}` on `∂Ω × ∂Ω` (`g = g₀ + f`) has
`I f ≤ C₀ M²` at every point of `Ω` in every unit direction. -/
theorem rayTensor_le_hyp {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ') (hρ'2 : ρ' < 1 / 2)
    (hρ'R : ρ' ≤ R) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 1 (f i j)) →
      (∀ i j x, f i j x ≠ 0 → x ∈ ball (0 : E3) ρ) → ∀ M : ℝ, 0 ≤ M →
      (∀ i j, ∀ m : ℕ, m ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ M) →
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        riemDist (closure (ball (0 : E3) ρ)) (perturbedMetric hypMu f) p p' ≤
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p') →
      ∀ x ∈ ball (0 : E3) ρ, ∀ s : E3, ‖s‖ = 1 →
        rayTensor contDiff_hypMu hR f x s ≤ C₀ * M ^ 2 := by
  set ρ₂ := (ρ + ρ') / 2
  have h1 : ρ < ρ₂ := by simp only [ρ₂]; linarith
  have h2 : ρ₂ < ρ' := by simp only [ρ₂]; linarith
  obtain ⟨C, hC, hcorr⟩ := radialCorrectorBound_hyp hR hρ h1 le_rfl h2 hρ'2 hρ'R
  exact RayUpperBound3D.rayTensor_le_of_riemDist_le contDiff_hypMu hR (contDiff_ballDefining ρ)
    (convexFoliation_hyp hR ρ) (ball_eq_ballDefining hρ)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
    (by rw [closure_ball 0 hρ.ne']; exact strictlyConvexOver_hyp hR (by linarith) (by linarith))
    (isSimpleOn_hyp_ball hR (by linarith) hρ'2 hρ'R)
    (by rw [closure_ball 0 hρ.ne']; exact closedBall_subset_ball hρρ') hC hcorr
    (hback_hyp hR hρ h1 le_rfl h2 hρ'2 hρ'R)

end MathlibExt.Analysis.Scattering.HyperbolicRayUpper3D
