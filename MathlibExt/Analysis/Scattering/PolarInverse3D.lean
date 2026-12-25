/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CorrectorSmooth3D
public import MathlibExt.Analysis.Scattering.ConformalExpDiffeo3D

/-!
# Inverting the polar exponential map (BR1-Curved, rung R3b)

For a simple conformal background `g₀ = e^{2μ} δ` on `U`, the radial corrector
`w = radialCorrector U p₀ f` is, near `y = exp_{p₀} v`, the composite `W(p₀, ·) ∘ exp_{p₀}⁻¹` of
the polar-variable corrector `W = corrW` of rung R3a with the local inverse of `exp_{p₀}`. So
`Dw(y) = D_v W ∘ (D exp_{p₀}(v))⁻¹` (`hasFDerivAt_radialCorrector`).

For the uniform bound, the base points run over a compact `P` and the targets over `closure Ω`,
both inside a smaller simple, non-trapping `W` with `closure W ⊆ U`. The polar preimages `(p₀, v)`
then lie in a compact set `K'` with `v` bounded away from `0` (displacement `≤ L · N(v)`) and from
`∞` (non-trapping), on which `‖(D exp_{p₀}(v))⁻¹‖` is continuous, hence bounded
(`exists_radialCorrectorBound`). This discharges the named input `RadialCorrectorBound` of
`RayUpperBound3D` for any such geometry.

## Main results
* `contDiffAt_expJ`: `(p, v) ↦ exp_p(v)` is jointly `C¹` off `v = 0`.
* `hasFDerivAt_radialCorrector`: the chain rule through the local inverse.
* `norm_expPolar_sub_le`: `‖exp_p(v) - p‖ ≤ L N(v)` when `e^{-μ} ≤ L` on `closedBall 0 R`.
* `exists_radialCorrectorBound`: `RadialCorrectorBound U Ω P C` for some `C ≥ 0`.

No novelty is claimed for the mathematics (inverse function theorem plus compactness).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PolarInverse3D

open Real Metric Set Filter Function
open scoped _root_.Topology
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.RayUpperBound3D (tensorQuad radialCorrector
  RadialCorrectorBound)
open MathlibExt.Analysis.Scattering.CorrectorSmooth3D (corrW corrW_eq exists_hasFDerivAt_corrW)

local notation "E3" => Ed 3
local notation "P3" => Phase 3

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

/-! ## Joint regularity of `exp` -/

/-- `(p, v) ↦ exp_p(v)`. -/
def expJ (z : E3 × E3) : E3 := expPolar hμ hR z.1 z.2

lemma contDiffAt_expJ {z : E3 × E3} (hz : z.2 ≠ 0) : ContDiffAt ℝ 1 (expJ hμ hR) z := by
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by exact_mod_cast le_top)
  have hN : ContDiffAt ℝ 1 (fun w : E3 × E3 => polarRadius μ w.1 w.2) z :=
    (Real.contDiff_exp.contDiffAt.comp z ((hμ1.comp contDiff_fst).contDiffAt)).mul
      ((contDiffAt_norm ℝ hz).comp z contDiffAt_snd)
  have hdir : ContDiffAt ℝ 1 (fun w : E3 × E3 => polarDir μ w.1 w.2) z :=
    (hN.inv (polarRadius_pos hz).ne').smul contDiffAt_snd
  have hin : ContDiffAt ℝ 1
      (fun w : E3 × E3 => (((w.1, polarDir μ w.1 w.2) : P3), polarRadius μ w.1 w.2)) z :=
    (contDiffAt_fst.prodMk hdir).prodMk hN
  exact contDiff_fst.contDiffAt.comp z
    ((conformalGeodesicFlow_contDiff hμ hR 1).contDiffAt.comp z hin)

/-- The partial derivative of `expJ` in `v` is `D exp_p(v)`. -/
lemma hasFDerivAt_expPolar_of_expJ {p v : E3} (hv : v ≠ 0) :
    HasFDerivAt (expPolar hμ hR p) ((fderiv ℝ (expJ hμ hR) (p, v)).comp
      ((0 : E3 →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ E3))) v := by
  have h := ((contDiffAt_expJ hμ hR (z := (p, v)) hv).differentiableAt one_ne_zero).hasFDerivAt
  have hi : HasFDerivAt (fun w : E3 => ((p, w) : E3 × E3))
      ((0 : E3 →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ E3)) v :=
    (hasFDerivAt_const p v).prodMk (hasFDerivAt_id v)
  exact h.comp v hi

/-- `(p, v) ↦ D exp_p(v)` is continuous off `v = 0`. -/
lemma continuousOn_fderiv_expPolar :
    ContinuousOn (fun z : E3 × E3 => fderiv ℝ (expPolar hμ hR z.1) z.2) {z | z.2 ≠ 0} := by
  have hO : IsOpen {z : E3 × E3 | z.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hC : ContDiffOn ℝ 1 (expJ hμ hR) {z | z.2 ≠ 0} := fun z hz =>
    (contDiffAt_expJ hμ hR hz).contDiffWithinAt
  have hF := hC.continuousOn_fderiv_of_isOpen hO le_rfl
  refine (hF.clm_comp
    (continuousOn_const (c := (0 : E3 →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ E3)))).congr
    fun z hz => ?_
  exact (hasFDerivAt_expPolar_of_expJ hμ hR (p := z.1) hz).fderiv

/-! ## The chain rule through the local inverse -/

lemma exists_equiv_of_surjective {A : E3 →L[ℝ] E3} (hA : Surjective A) :
    ∃ e : E3 ≃L[ℝ] E3, (e : E3 →L[ℝ] E3) = A := by
  have hinj : Injective A := (LinearMap.injective_iff_surjective (f := (A : E3 →ₗ[ℝ] E3))).2 hA
  exact ⟨(LinearEquiv.ofBijective (A : E3 →ₗ[ℝ] E3) ⟨hinj, hA⟩).toContinuousLinearEquiv,
    by ext; rfl⟩

lemma ring_inverse_eq {A : E3 →L[ℝ] E3} (e : E3 ≃L[ℝ] E3) (he : (e : E3 →L[ℝ] E3) = A) :
    Ring.inverse A = (e.symm : E3 →L[ℝ] E3) := by
  subst he
  exact Ring.inverse_unit (ContinuousLinearEquiv.toUnit e)

variable {hμ hR}

/-- **The chain rule for the corrector.** At `y = exp_p v`, `v` in the polar domain, the radial
corrector has derivative `D_v W ∘ (D exp_p(v))⁻¹`. -/
theorem hasFDerivAt_radialCorrector {U : Set E3} (hU : IsSimpleOn hμ hR U) {p : E3} (hp : p ∈ U)
    {v : E3} (hv : v ∈ polarDomain hμ hR p U) (e : E3 ≃L[ℝ] E3)
    (he : (e : E3 →L[ℝ] E3) = fderiv ℝ (expPolar hμ hR p) v)
    (f : Fin 3 → Fin 3 → E3 → ℝ) {D : E3 →L[ℝ] ℝ} (hD : HasFDerivAt (corrW hμ hR f p) D v) :
    HasFDerivAt (radialCorrector hμ hR U p f) (D.comp (e.symm : E3 →L[ℝ] E3))
      (expPolar hμ hR p v) := by
  have hv0 : v ≠ 0 := hv.1
  have hf := contDiffAt_expPolar hμ hR (p := p) hv0
  have hf' : HasFDerivAt (expPolar hμ hR p) (e : E3 →L[ℝ] E3) v := by
    rw [he]; exact (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hf.hasStrictFDerivAt hf' one_ne_zero
  set g := invFunOn (expPolar hμ hR p) (polarDomain hμ hR p U) with hgdef
  have hg : ∀ᶠ w in 𝓝 v, g (expPolar hμ hR p w) = w := by
    filter_upwards [(isOpen_polarDomain hμ hR hU hp).mem_nhds hv] with w hw
    exact (hU.bijOn p hp).injOn.leftInvOn_invFunOn hw
  have hloc := hs.localInverse_unique hg
  have hL : HasFDerivAt (hs.localInverse (expPolar hμ hR p) e v) (e.symm : E3 →L[ℝ] E3)
      (expPolar hμ hR p v) := hs.to_localInverse.hasFDerivAt
  have hLv : hs.localInverse (expPolar hμ hR p) e v (expPolar hμ hR p v) = v :=
    hs.localInverse_apply_image
  have hD' : HasFDerivAt (corrW hμ hR f p) D
      (hs.localInverse (expPolar hμ hR p) e v (expPolar hμ hR p v)) := by rw [hLv]; exact hD
  have hcomp := hD'.comp (expPolar hμ hR p v) hL
  have hne : ∀ᶠ y in 𝓝 (expPolar hμ hR p v), hs.localInverse (expPolar hμ hR p) e v y ≠ 0 := by
    have hmem : hs.localInverse (expPolar hμ hR p) e v (expPolar hμ hR p v) ∈ ({0}ᶜ : Set E3) := by
      rw [hLv]; exact hv0
    exact hL.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hmem)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hloc, hne] with y hy hy0
  simp only [Function.comp_apply]
  rw [corrW_eq hμ hR f p hy0, ← hy]
  rfl

/-! ## Displacement and length bounds -/

/-- **Displacement is at most `L` times the polar radius**, if `e^{-μ} ≤ L` on `closedBall 0 R`. -/
theorem norm_expPolar_sub_le {U : Set E3} (hU : IsSimpleOn hμ hR U) {p : E3} (hp : p ∈ U)
    {v : E3} (hv : v ∈ polarDomain hμ hR p U) {L : ℝ}
    (hL : ∀ x ∈ closedBall (0 : E3) R, Real.exp (-μ x) ≤ L) :
    ‖expPolar hμ hR p v - p‖ ≤ L * polarRadius μ p v := by
  set N := polarRadius μ p v
  set θ := polarDir μ p v
  have hN : 0 < N := polarRadius_pos hv.1
  have hE1 : conformalEnergy μ ((p, θ) : P3) = 1 := conformalEnergy_polarDir hv.1
  have hE : conformalEnergy μ ((p, θ) : P3) ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    rw [hE1]; constructor <;> norm_num
  have hball := polarDomain_ball hμ hR hU hp hv
  have hder : ∀ t ∈ Icc 0 N, HasDerivWithinAt (fun s => (φ s (p, θ)).1) (φ t (p, θ)).2
      (Icc 0 N) t := fun t ht =>
    (hasDerivAt_flow_fst_of_band hμ hR hE (hball t ht)).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico 0 N, ‖(φ t (p, θ)).2‖ ≤ L := by
    intro t ht
    have hx := hball t (Ico_subset_Icc_self ht)
    have hen : Real.exp (2 * μ (φ t (p, θ)).1) * ‖(φ t (p, θ)).2‖ ^ 2 = 1 := by
      have := conformalGeodesicFlow_energy hμ hR ((p, θ) : P3) t
      rw [hE1] at this; exact this
    have h2 : Real.exp (2 * μ (φ t (p, θ)).1) = Real.exp (μ (φ t (p, θ)).1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2, ← mul_pow] at hen
    have h1 : Real.exp (μ (φ t (p, θ)).1) * ‖(φ t (p, θ)).2‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 hen
    have h3 : ‖(φ t (p, θ)).2‖ = Real.exp (-μ (φ t (p, θ)).1) := by
      rw [Real.exp_neg]
      exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1)
    rw [h3]; exact hL _ (by simpa using hx)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd N ⟨hN.le, le_rfl⟩
  simpa [conformalGeodesicFlow_zero, expPolar, N, θ] using h

/-- On a non-trapping `W`, polar radii of the polar domain are at most the trapping time. -/
theorem polarRadius_le_of_nonTrapping {W : Set E3} {T : ℝ} (hNT : IsNonTrappingOn hμ hR W T)
    {p : E3} (hp : p ∈ W) {v : E3} (hv : v ∈ polarDomain hμ hR p W) : polarRadius μ p v ≤ T := by
  by_contra h
  push Not at h
  obtain ⟨t, ht, hout⟩ := hNT p hp (polarDir μ p v) (conformalEnergy_polarDir hv.1)
  have hN := polarRadius_pos (μ := μ) (p := p) hv.1
  have hs : t / polarRadius μ p v ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos ht.1 hN, (div_le_one hN).2 (ht.2.trans h.le)⟩
  have := hv.2 _ hs
  rw [expPolar_smul_eq hμ hR hs.1, div_mul_cancel₀ _ hN.ne'] at this
  exact hout this

lemma polarDomain_mono {p : E3} {W U : Set E3} (hWU : W ⊆ U) :
    polarDomain hμ hR p W ⊆ polarDomain hμ hR p U := fun _ hv =>
  ⟨hv.1, fun s hs => hWU (hv.2 s hs)⟩

/-! ## The uniform bound -/

set_option synthInstance.maxHeartbeats 400000 in
-- `HasSummableGeomSeries (E3 →L[ℝ] E3)` (for `NormedRing.inverse_continuousAt`) takes more than
-- the default instance budget to find through `CompleteSpace`.
/-- **The corrector bound, discharged.** If `U` and a smaller `W` (`closure W ⊆ U`) are simple,
`W` is non-trapping, and the compact `P` and `closure Ω` are disjoint subsets of `W`, then
`RadialCorrectorBound U Ω P C` holds for some `C ≥ 0`. -/
theorem exists_radialCorrectorBound {U W Ω P : Set E3} (hU : IsSimpleOn hμ hR U)
    (hW : IsSimpleOn hμ hR W) {T : ℝ} (hNT : IsNonTrappingOn hμ hR W T)
    (hWU : closure W ⊆ U) (hP : IsCompact P) (hPW : P ⊆ W) (hΩW : closure Ω ⊆ W)
    (hPΩ : Disjoint P (closure Ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ RadialCorrectorBound hμ hR U Ω P C := by
  have hμc : Continuous μ := hμ.continuous
  -- bounds for `e^{±μ}` on `closedBall 0 R`
  obtain ⟨L₁, hL₁⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    (f := fun x => Real.exp (-μ x)) (hμc.neg.rexp).continuousOn
  obtain ⟨L₂, hL₂⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    (f := fun x => Real.exp (μ x)) hμc.rexp.continuousOn
  set L := max (max L₁ L₂) 1 with hLdef
  have hL1 : 1 ≤ L := le_max_right _ _
  have hLpos : 0 < L := by linarith
  have hLm : ∀ x ∈ closedBall (0 : E3) R, Real.exp (-μ x) ≤ L := fun x hx =>
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hL₁ x hx).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  have hLp : ∀ x ∈ closedBall (0 : E3) R, Real.exp (μ x) ≤ L := fun x hx =>
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hL₂ x hx).trans
      ((le_max_right _ _).trans (le_max_left _ _)))
  -- separation of `P` from `closure Ω`
  obtain ⟨δ, hδ, hδP⟩ := hP.exists_cthickening_subset_open isClosed_closure.isOpen_compl
    (fun x hx hxΩ => hPΩ.ne_of_mem hx hxΩ rfl)
  have hsep : ∀ p ∈ P, ∀ y ∈ closure Ω, δ < ‖y - p‖ := by
    intro p hp y hy
    by_contra hle; push Not at hle
    have : y ∈ cthickening δ P := mem_cthickening_of_dist_le y p δ P hp (by
      rw [dist_eq_norm]; exact hle)
    exact hδP this hy
  have hWR : W ⊆ closedBall (0 : E3) R := hW.subset_ball
  set b := δ / (L * L) with hbdef
  have hb : 0 < b := div_pos hδ (by positivity)
  set B := L * max T 0 with hBdef
  -- the polar preimage of a target
  have hpre : ∀ p ∈ P, ∀ y ∈ closure Ω, ∃ v, v ∈ polarDomain hμ hR p W ∧ expPolar hμ hR p v = y ∧
      b ≤ ‖v‖ ∧ ‖v‖ ≤ B := by
    intro p hp y hy
    have hpW := hPW hp
    have hyp : y ∈ W \ {p} := ⟨hΩW hy, fun h => hPΩ.ne_of_mem hp hy (h.symm ▸ rfl)⟩
    obtain ⟨v, hvD, hvy⟩ := (hW.bijOn p hpW).surjOn hyp
    have hpR : p ∈ closedBall (0 : E3) R := hWR hpW
    have hNe : polarRadius μ p v = Real.exp (μ p) * ‖v‖ := rfl
    have hvN : ‖v‖ = Real.exp (-μ p) * polarRadius μ p v := by
      rw [hNe, ← mul_assoc, ← Real.exp_add]; simp
    refine ⟨v, hvD, hvy, ?_, ?_⟩
    · have h1 := norm_expPolar_sub_le hW hpW hvD hLm
      rw [hvy] at h1
      have h2 : polarRadius μ p v ≤ L * ‖v‖ := by
        rw [hNe]; exact mul_le_mul_of_nonneg_right (hLp p hpR) (norm_nonneg _)
      have h3 := hsep p hp y hy
      rw [hbdef, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    · have h1 := polarRadius_le_of_nonTrapping hNT hpW hvD
      rw [hvN, hBdef]
      calc Real.exp (-μ p) * polarRadius μ p v ≤ Real.exp (-μ p) * max T 0 :=
            mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) (Real.exp_pos _).le
        _ ≤ L * max T 0 := mul_le_mul_of_nonneg_right (hLm p hpR) (le_max_right _ _)
  -- the compact set of polar data
  set A : Set (E3 × E3) := P ×ˢ (closedBall 0 B \ ball 0 b) with hAdef
  have hA : IsCompact A := hP.prod ((isCompact_closedBall 0 B).diff isOpen_ball)
  have hA0 : ∀ z ∈ A, z.2 ≠ 0 := by
    intro z hz h0
    exact hz.2.2 (by rw [h0]; exact mem_ball_self hb)
  set F : ℝ → E3 × E3 → E3 := fun s z => expPolar hμ hR z.1 (s • z.2) with hFdef
  have hFc : ∀ s ∈ Ioc (0 : ℝ) 1, ContinuousOn (F s) A := by
    intro s hs z hz
    have hz0 : (z.1, s • z.2).2 ≠ 0 := smul_ne_zero hs.1.ne' (hA0 z hz)
    have h1 := (contDiffAt_expJ hμ hR hz0).continuousAt
    have h2 : Continuous fun w : E3 × E3 => ((w.1, s • w.2) : E3 × E3) :=
      continuous_fst.prodMk (continuous_snd.const_smul s)
    exact (ContinuousAt.comp (f := fun w : E3 × E3 => ((w.1, s • w.2) : E3 × E3))
      (g := expJ hμ hR) (x := z) h1 h2.continuousAt).continuousWithinAt
  set K : Set (E3 × E3) := A ∩ ⋂ s ∈ Ioc (0 : ℝ) 1, (A ∩ F s ⁻¹' closure W) with hKdef
  have hKc : IsCompact K := by
    refine hA.of_isClosed_subset ?_ inter_subset_left
    exact hA.isClosed.inter (isClosed_biInter fun s hs =>
      (hFc s hs).preimage_isClosed_of_isClosed hA.isClosed isClosed_closure)
  have hK0 : ∀ z ∈ K, z.2 ≠ 0 := fun z hz => hA0 z hz.1
  have hKdom : ∀ z ∈ K, z.1 ∈ U ∧ z.2 ∈ polarDomain hμ hR z.1 U := by
    intro z hz
    refine ⟨hWU (subset_closure (hPW hz.1.1)), hK0 z hz, fun s hs => hWU ?_⟩
    have := mem_iInter₂.1 hz.2 s hs
    exact this.2
  -- the derivative bound in the polar variable (R3a)
  obtain ⟨C₁, hC₁, hW1⟩ := exists_hasFDerivAt_corrW hμ hR hKc hK0
  -- the inverse bound
  have hInv : ContinuousOn (fun z : E3 × E3 => Ring.inverse (fderiv ℝ (expPolar hμ hR z.1) z.2))
      K := by
    intro z hz
    obtain ⟨hzU, hzD⟩ := hKdom z hz
    obtain ⟨e, he⟩ := exists_equiv_of_surjective (hU.surj z.1 hzU z.2 hzD)
    have hcA : ContinuousWithinAt (fun z : E3 × E3 => fderiv ℝ (expPolar hμ hR z.1) z.2) K z :=
      ((continuousOn_fderiv_expPolar hμ hR).mono fun w hw => hK0 w hw) z hz
    have hci : ContinuousAt Ring.inverse (fderiv ℝ (expPolar hμ hR z.1) z.2) := by
      rw [← he]; exact NormedRing.inverse_continuousAt (ContinuousLinearEquiv.toUnit e)
    exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse)
      (f := fun z : E3 × E3 => fderiv ℝ (expPolar hμ hR z.1) z.2) hci hcA
  obtain ⟨C₂, hC₂⟩ := hKc.exists_bound_of_continuousOn hInv
  set C₂' := max C₂ 0
  refine ⟨C₁ * C₂', mul_nonneg hC₁ (le_max_right _ _), ?_⟩
  intro p hp f hf _ M hM hMf y hy
  obtain ⟨v, hvW, hvy, hvb, hvB⟩ := hpre p hp y hy
  have hzK : ((p, v) : E3 × E3) ∈ K := by
    have hzA : ((p, v) : E3 × E3) ∈ A := ⟨hp, by simpa using hvB, by simpa using hvb⟩
    refine ⟨hzA, mem_iInter₂.2 fun s hs => ⟨hzA, ?_⟩⟩
    exact subset_closure (hvW.2 s hs)
  obtain ⟨hpU, hvU⟩ := hKdom _ hzK
  have hf0 : ∀ i j x, |f i j x| ≤ M := fun i j x => by
    have := hMf i j 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hf1 : ∀ i j x, ‖fderiv ℝ (f i j) x‖ ≤ M := fun i j x => by
    have := hMf i j 1 le_rfl x
    rwa [norm_iteratedFDeriv_one] at this
  obtain ⟨D, hD, hDle⟩ := hW1 f hf M hf0 hf1 _ hzK
  obtain ⟨e, he⟩ := exists_equiv_of_surjective (hU.surj p hpU v hvU)
  have hfd := hasFDerivAt_radialCorrector hU hpU hvU e he f hD
  rw [hvy] at hfd
  refine ⟨hfd.differentiableAt, ?_⟩
  rw [hfd.fderiv]
  have he2 : ‖(e.symm : E3 →L[ℝ] E3)‖ ≤ C₂' := by
    have := hC₂ _ hzK
    rw [ring_inverse_eq e he] at this
    exact this.trans (le_max_left _ _)
  calc ‖D.comp (e.symm : E3 →L[ℝ] E3)‖ ≤ ‖D‖ * ‖(e.symm : E3 →L[ℝ] E3)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (C₁ * M) * C₂' := mul_le_mul hDle he2 (norm_nonneg _) (by positivity)
    _ = C₁ * C₂' * M := by ring

end MathlibExt.Analysis.Scattering.PolarInverse3D
