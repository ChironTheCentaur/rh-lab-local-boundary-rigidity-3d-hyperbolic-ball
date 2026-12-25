/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D
public import MathlibExt.Analysis.Scattering.FlatCubeRigidityWitness3D

/-!
# A non-trivial witness for local boundary rigidity of the hyperbolic ball (BR1-Curved R7)

`LocalBoundaryRigidityHypBall3D.local_boundary_rigidity_hyperbolic_ball_of_noConj` says: for
`0 < r < ρ ≤ 1/4` and `R ≥ 2` there is `δ > 0` such that every metric `g` that equals the
hyperbolic `g₀ = e^{2μ} δ` off `closedBall 0 r`, is `C^18`-close to it (as a cometric), and has
the boundary distances of `g₀` on `∂(ball 0 ρ)` satisfies `Φ^* g = g₀` for a diffeomorphism `Φ`
that is the identity off `closedBall 0 r`.

Here we show these hypotheses are met, for **every** `δ > 0`, by metrics that are **not** `g₀`:
`g = Φ_s^* g₀` for the shear `Φ_s(x) = x + s χ(x) e₀` of `FlatCubeRigidityWitness3D`
(`χ` a bump supported in `ball 0 (r/2)`) and `s ≠ 0` small. Its cometric is
`G_s(x) = e^{-2μ(Φ_s x)} (DΦ_s)⁻¹ (DΦ_s)⁻ᵀ`, and its `(0,1)` entry is
`e^{2μ(Φ_s x)} s ∂₁χ (1 + s ∂₀χ)`, which is `≠ 0` somewhere, while `g₀` is diagonal.

## Main results
* `hyp_ball_rigidity_witness`: for every `δ > 0`, a `g ≠ g₀` meeting every hypothesis.
* `local_boundary_rigidity_hyperbolic_ball_nonvacuous`: the theorem (from the named input R6b)
  together with such a witness at its own `δ`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HypBallRigidityWitness3D

open Real Metric Set Filter
open scoped _root_.Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ConformalMukhometov3D
open MathlibExt.Analysis.Scattering.HyperbolicBackground3D
open MathlibExt.Analysis.Scattering.FlatCubeRigidityWitness3D
open MathlibExt.Analysis.Scattering.LocalBoundaryRigidityHypBall3D
open MathlibExt.Analysis.Scattering.SemigeodesicGauge3D (heightCometric)

local notation "E3" => Ed 3

open ContinuousLinearMap (adjoint)
open scoped Matrix

-- instance shortcuts for the operator space (otherwise elaboration times out)
local instance instNACGEnd3 : NormedAddCommGroup (E3 →L[ℝ] E3) := inferInstance
local instance instNSEnd3 : NormedSpace ℝ (E3 →L[ℝ] E3) := inferInstance
local instance instNREnd3 : NormedRing (E3 →L[ℝ] E3) := inferInstance
local instance instNAEnd3 : NormedAlgebra ℝ (E3 →L[ℝ] E3) := inferInstance

variable {r : ℝ}

/-! ## The cometric and the metric of `Φ_s^* g₀` -/

/-- The conformal factor `e^{-2μ(Φ_s x)}` of the pulled-back cometric. -/
def cfac (hr : 0 < r) (s : ℝ) (x : E3) : ℝ := Real.exp (-2 * hypMu (shear hr s x))

/-- The cometric `G_s(x) = e^{-2μ(Φ_s x)} (DΦ_s)⁻¹ (DΦ_s)⁻ᵀ`, the inverse of `Φ_s^* g₀`. -/
def cometricH (hr : 0 < r) (s : ℝ) (x : E3) : E3 →L[ℝ] E3 := cfac hr s x • cometric hr s x

/-- The metric as a field of operators, `e^{2μ(Φ_s x)} (DΦ_s)ᵀ DΦ_s`. -/
def metricCLMH (hr : 0 < r) (s : ℝ) (x : E3) : E3 →L[ℝ] E3 :=
  Real.exp (2 * hypMu (shear hr s x)) • metricCLM hr s x

/-- The metric matrix field `g_s = Φ_s^* g₀`. -/
def metricMatH (hr : 0 < r) (s : ℝ) : AnisoMatR 3 :=
  pullbackMetric (shear hr s) (expConformalMetric hypMu)

lemma metricMatH_eq (hr : 0 < r) (s : ℝ) (x : E3) :
    metricMatH hr s x = Real.exp (2 * hypMu (shear hr s x)) • metricMat hr s x := by
  simp only [metricMatH, metricMat, pullbackMetric, expConformalMetric, flatMetric,
    Matrix.mul_smul, Matrix.smul_mul, mul_zero, Real.exp_zero, one_smul]

lemma contDiff_shear_param (hr : 0 < r) {f : ℝ × E3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × E3 => shear hr (f p) p.2) :=
  contDiff_snd.add ((hf.mul ((bump hr).contDiff.comp contDiff_snd)).smul contDiff_const)

lemma contDiff_cfac_param (hr : 0 < r) {f : ℝ × E3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × E3 => cfac hr (f p) p.2) :=
  (contDiff_const.mul (contDiff_hypMu.comp (contDiff_shear_param hr hf))).exp

lemma contDiff_cometricH_param (hr : 0 < r) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, ‖fderiv ℝ (bump hr) x‖ ≤ M) :
    ContDiff ℝ ∞ (fun p : ℝ × E3 => cometricH hr (sig M p.1) p.2) :=
  (contDiff_cfac_param hr ((contDiff_sig M).comp contDiff_fst)).smul
    (contDiff_cometric_param hr hM0 hM)

lemma isCometric_cometricH (hr : 0 < r) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, ‖fderiv ℝ (bump hr) x‖ ≤ M) (t : ℝ) : IsCometric (cometricH hr (sig M t)) where
  smooth := by
    have h := (contDiff_cometricH_param hr hM0 hM).comp
      ((contDiff_const (c := t)).prodMk (contDiff_id (𝕜 := ℝ) (E := E3)))
    exact h
  symm x u w := by
    have h := (isCometric_cometric hr hM0 hM t).symm x u w
    simp only [cometricH, smul_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h]
  pos x u hu := by
    have h := (isCometric_cometric hr hM0 hM t).pos x u hu
    simp only [cometricH, smul_apply, inner_smul_right]
    exact mul_pos (Real.exp_pos _) h

lemma metricCLMH_comp_cometricH (hr : 0 < r) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ (bump hr) x‖ ≤ M)
    {s : ℝ} (hs : |s| * M ≤ 1 / 2) (x : E3) :
    (metricCLMH hr s x).comp (cometricH hr s x) = ContinuousLinearMap.id ℝ E3 := by
  simp only [metricCLMH, cometricH, cfac, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, metricCLM_comp_cometric hr hM hs x, smul_smul,
    ← Real.exp_add]
  rw [show -2 * hypMu (shear hr s x) + 2 * hypMu (shear hr s x) = 0 by ring, Real.exp_zero,
    one_smul]

lemma metricCLMH_link (hr : 0 < r) (s : ℝ) (x v : E3) :
    (metricCLMH hr s x v).ofLp = (metricMatH hr s x).mulVec v.ofLp := by
  rw [metricMatH_eq, Matrix.smul_mulVec, ← metricCLM_link, metricCLMH,
    smul_apply, WithLp.ofLp_smul]

lemma metricMatH_isSymm (hr : 0 < r) (s : ℝ) (x : E3) : (metricMatH hr s x).IsSymm := by
  rw [metricMatH_eq]; exact (metricMat_isSymm hr s x).smul _

lemma contDiff_metricMatH_entry (hr : 0 < r) (s : ℝ) (k l : Fin 3) :
    ContDiff ℝ ∞ (fun x => metricMatH hr s x k l) := by
  simp only [metricMatH_eq, Matrix.smul_apply, smul_eq_mul]
  refine ContDiff.mul ?_ (contDiff_metricMat_entry hr s k l)
  exact (contDiff_const.mul (contDiff_hypMu.comp
    (contDiff_shear hr s))).exp

lemma cometricH_of_shear_eq (hr : 0 < r) {s : ℝ} {x : E3} (hx : shear hr s x = x)
    (hD : shearD hr s x = ContinuousLinearMap.id ℝ E3) :
    cometricH hr s x = heightCometric hypProfile x := by
  rw [cometricH, cfac, hx, cometric_of_shearD_eq_id hr hD]
  rfl

/-- The `(0,1)` entry of `Φ_s^* δ` is `s ∂₁χ (1 + s ∂₀χ)`. -/
lemma metricMat_zero_one (hr : 0 < r) (s : ℝ) (x : E3) :
    metricMat hr s x 0 1 =
      s * fderiv ℝ (bump hr) x (EuclideanSpace.single 1 1) *
        (1 + s * fderiv ℝ (bump hr) x (EuclideanSpace.single 0 1)) := by
  rw [metricMat_eq]
  simp [Matrix.mul_apply, Fin.sum_univ_three, clmToMat, shearD]
  ring

/-! ## The witness -/

/-- **The witness.** For every `δ > 0` there are a cometric `G`, its operator inverse `gL` and its
matrix `g` meeting every hypothesis of `local_boundary_rigidity_hyperbolic_ball_of_noConj` with
that `δ` (for any `ρ > r`), and `g` is not `g₀`. (`g = Φ_s^* g₀` for the shear `Φ_s`.) -/
theorem hyp_ball_rigidity_witness {ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (G : E3 → E3 →L[ℝ] E3) (_hG : IsCometric G) (gL : E3 → E3 →L[ℝ] E3)
      (g : AnisoMatR 3), (∀ x, (gL x).comp (G x) = ContinuousLinearMap.id ℝ E3) ∧
      (∀ x v, (gL x v).ofLp = (g x).mulVec v.ofLp) ∧ (∀ x, (g x).IsSymm) ∧
      (∀ k l, ∀ n : ℕ, ContDiff ℝ n (fun x => g x k l)) ∧
      (∀ z ∉ closedBall (0 : E3) r, G z = heightCometric hypProfile z) ∧
      (∀ k : ℕ, k ≤ 18 → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => G y - heightCometric hypProfile y) x‖ ≤ δ) ∧
      (∀ p ∈ frontier (ball (0 : E3) ρ), ∀ p' ∈ frontier (ball (0 : E3) ρ),
        riemDist (closure (ball (0 : E3) ρ)) g p p' =
          riemDist (closure (ball (0 : E3) ρ)) (expConformalMetric hypMu) p p') ∧
      ∃ x, g x ≠ expConformalMetric hypMu x := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_fderiv_bump hr
  have hρ : 0 < ρ := hr.trans hrρ
  set Fm : ℝ → E3 → (E3 →L[ℝ] E3) :=
    fun t x => cometricH hr (sig M t) x - heightCometric hypProfile x with hFm
  have hG₀ : ContDiff ℝ ∞ (heightCometric hypProfile) :=
    (SemigeodesicGauge3D.isCometric_height contDiff_hypProfile).smooth
  have hF : ContDiff ℝ ∞ (Function.uncurry Fm) :=
    (contDiff_cometricH_param hr hM0 hM).sub (hG₀.comp contDiff_snd)
  have hoff : ∀ s, ∀ x ∉ closedBall (0 : E3) (r / 2),
      cometricH hr s x = heightCometric hypProfile x := fun s x hx =>
    cometricH_of_shear_eq hr
      (shear_of_not_mem hr s fun h => hx (ball_subset_closedBall h)) (shearD_of_not_mem hr s hx)
  have h0 : ∀ x, Fm 0 x = 0 := fun x => by
    have hsh : shear hr 0 x = x := by simp [shear]
    simp only [hFm, sig_zero, cometricH_of_shear_eq hr hsh (shearD_zero hr x), sub_self]
  have hout : ∀ t, ∀ x ∉ closedBall (0 : E3) (r / 2), Fm t x = 0 := fun t x hx => by
    simp only [hFm, hoff _ x hx, sub_self]
  have hev := eventually_norm_iteratedFDeriv_param_le hF h0 (isCompact_closedBall 0 (r / 2))
    hout 18 hδ
  obtain ⟨t, ht, ht0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := {0}ᶜ))).exists
  have ht0' : t ≠ 0 := ht0
  set s := sig M t with hsdef
  have hs : |s| * M ≤ 1 / 2 := abs_sig_mul_le hM0 t
  have hs0 : s ≠ 0 := sig_ne_zero hM0 ht0'
  obtain ⟨Φ, hΦ, hΦs⟩ := SemigeodesicGauge3D.exists_homeomorph_of_norm_fderiv_sub_id_le
    (contDiff_shear hr s) (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (fun x => by rw [fderiv_shear]; exact (norm_shearD_sub_id_le hr hM s x).trans hs)
  refine ⟨cometricH hr s, isCometric_cometricH hr hM0 hM t, metricCLMH hr s, metricMatH hr s,
    metricCLMH_comp_cometricH hr hM hs, metricCLMH_link hr s, metricMatH_isSymm hr s,
    fun k l n => contDiff_infty.1 (contDiff_metricMatH_entry hr s k l) n, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => hoff s z fun h => hz (closedBall_subset_closedBall (by linarith) h)
  · exact fun k hk x => ht k hk x
  · intro p hp p' hp'
    have hKΩ : closedBall (0 : E3) r ⊆ closure (ball (0 : E3) ρ) :=
      (closedBall_subset_ball hrρ).trans subset_closure
    have hid : ∀ x ∉ closedBall (0 : E3) r, shear hr s x = x := fun x hx =>
      shear_of_not_mem hr s fun h =>
        hx (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall h))
    have hnot : ∀ z ∈ frontier (ball (0 : E3) ρ), z ∉ closedBall (0 : E3) r := fun z hz hzK => by
      rw [frontier_ball 0 hρ.ne', mem_sphere_zero_iff_norm] at hz
      rw [mem_closedBall_zero_iff, hz] at hzK
      linarith
    have hinj : Function.Injective (shear hr s) := hΦ ▸ Φ.injective
    have hΦ1 : ContDiff ℝ 1 (shear hr s) :=
      (contDiff_shear hr s).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    have hΨ1 : ContDiff ℝ 1 (Φ.symm : E3 → E3) :=
      hΦs.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    exact boundary_rigidity_isometry_gauge_invariance hΦ1 hΨ1
      (fun x => by rw [← hΦ]; exact Φ.symm_apply_apply x)
      (fun y => by rw [← hΦ]; exact Φ.apply_symm_apply y)
      (LocalBoundaryRigidityFlat3D.mem_iff_of_injective_of_eq_self hinj hKΩ hid)
      (hid p (hnot p hp)) (hid p' (hnot p' hp'))
  · obtain ⟨c, hc⟩ := exists_fderiv_bump_ne_zero hr
    set x : E3 := c • EuclideanSpace.single 1 1
    refine ⟨x, fun h => ?_⟩
    have h01 := congrFun (congrFun h 0) 1
    rw [metricMatH_eq, Matrix.smul_apply, metricMat_zero_one, expConformalMetric,
      Matrix.smul_apply, Matrix.one_apply_ne (by decide), smul_zero, smul_eq_mul] at h01
    have h1 : 0 < 1 + s * fderiv ℝ (bump hr) x (EuclideanSpace.single 0 1) := by
      have hb : |fderiv ℝ (bump hr) x (EuclideanSpace.single 0 1)| ≤ M := by
        have := (fderiv ℝ (bump hr) x).le_opNorm (EuclideanSpace.single 0 1)
        have hn : ‖(EuclideanSpace.single 0 1 : E3)‖ = 1 := by simp
        rw [hn, mul_one, Real.norm_eq_abs] at this
        exact this.trans (hM x)
      have : |s * fderiv ℝ (bump hr) x (EuclideanSpace.single 0 1)| ≤ 1 / 2 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hb (abs_nonneg s)).trans hs
      linarith [neg_abs_le (s * fderiv ℝ (bump hr) x (EuclideanSpace.single 0 1))]
    rcases mul_eq_zero.1 h01 with he | h'
    · exact (Real.exp_pos _).ne' he
    rcases mul_eq_zero.1 h' with h'' | h''
    · rcases mul_eq_zero.1 h'' with h3 | h3
      · exact hs0 h3
      · exact hc h3
    · exact h1.ne' h''

/-- **The theorem is not vacuous** (conditional on the named input R6b, like the theorem).
With the `δ` of `local_boundary_rigidity_hyperbolic_ball_of_noConj`, some metric `g ≠ g₀`
meets all its hypotheses, and the theorem then gives the diffeomorphism `Φ` (identity off
`closedBall 0 r`) with `Φ^* g = g₀`. -/
theorem local_boundary_rigidity_hyperbolic_ball_nonvacuous {ρ R : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrρ : r < ρ) (hρ4 : ρ ≤ 1 / 4) (hR2 : 2 ≤ R) (hnoconj : NoConjugateNearHyp r (3 / 8) hR) :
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
        ∀ x, pullbackMetric Φ g x = expConformalMetric hypMu x := by
  obtain ⟨δ, hδ, hthm⟩ :=
    local_boundary_rigidity_hyperbolic_ball_of_noConj hR hr hrρ hρ4 hR2 hnoconj
  obtain ⟨G, hG, gL, g, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    hyp_ball_rigidity_witness (ρ := ρ) hr hrρ hδ
  exact ⟨δ, hδ, G, hG, gL, g, h1, h2, h3, h4, h5, h6, h7, h8,
    hthm G hG gL g h1 h2 h3 h4 h5 h6 h7⟩

end MathlibExt.Analysis.Scattering.HypBallRigidityWitness3D
