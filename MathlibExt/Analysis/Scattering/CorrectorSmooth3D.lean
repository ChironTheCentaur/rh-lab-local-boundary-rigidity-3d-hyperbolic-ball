/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RayUpperBound3D

/-!
# The radial corrector is `C¹` in the polar variable (BR1-Curved, rung R3a)

`RayUpperBound3D.RadialCorrectorBound` asks for a uniform `C¹` bound on the radial corrector
`w(y) = ½ ∫₀^{u(y)} f(γ̇, γ̇)` along the `g₀`-geodesic from a base point `p₀` to `y`. Written in the
polar variable `v = exp_{p₀}⁻¹ y`, the corrector is

  `W(p₀, v) = ½ ∫₀¹ N(v) · f(γ̇, γ̇)(φ_{N(v) s}(p₀, v/N(v))) ds`,   `N(v) = e^{μ(p₀)} |v|`,

(`corrW_eq`: the change of variables `τ = N(v) s`). This file proves, for any smooth conformal
background `g₀ = e^{2μ} δ` (no curvature assumption), that `W(p₀, ·)` is differentiable at every
`v ≠ 0` with `|D_v W| ≤ C M` for every `C¹` tensor `f` with `|f|, |Df| ≤ M`, the constant `C` being
uniform over any compact set of `(p₀, v)` with `v ≠ 0` (`exists_hasFDerivAt_corrW`). The remaining
half of the corrector bound (the inverse `v = exp_{p₀}⁻¹ y` and its derivative) is rung R3b.

## Main results
* `hasFDerivAt_tensorQuad`, `norm_tqD_le`: the derivative of `z ↦ f(z.1)(z.2, z.2)` on phase space
  and the bound `9 M (|z.2|² + 2 |z.2|)`.
* `corrW_eq`: `W(p₀, v) = ½ ∫₀^{N(v)} f(γ̇, γ̇)` (the form used in `radialCorrector`).
* `exists_hasFDerivAt_corrW`: the uniform derivative bound.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.CorrectorSmooth3D

open Real Metric Set Filter MeasureTheory
open scoped _root_.Topology
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D hiding sphereLift
open MathlibExt.Analysis.Scattering.RayUpperBound3D (tensorQuad)

local notation "E3" => Ed 3
local notation "P3" => Phase 3

/-! ## The derivative of `tensorQuad` on phase space -/

/-- The derivative of `z ↦ f(z.1)(z.2, z.2)`, term by term (product rule order). -/
def tqD (f : Fin 3 → Fin 3 → E3 → ℝ) (z : P3) : P3 →L[ℝ] ℝ :=
  ∑ i, ∑ j, ((f i j z.1 * z.2 i) •
      ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E3 E3)) +
    z.2 j • (f i j z.1 • ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ E3 E3)) +
      z.2 i • (fderiv ℝ (f i j) z.1).comp (ContinuousLinearMap.fst ℝ E3 E3)))

lemma hasFDerivAt_tensorQuad {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 1 (f i j))
    (z : P3) : HasFDerivAt (tensorQuad f) (tqD f z) z := by
  unfold tensorQuad tqD
  refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
  have ha : HasFDerivAt (fun z : P3 => f i j z.1)
      ((fderiv ℝ (f i j) z.1).comp (ContinuousLinearMap.fst ℝ E3 E3)) z :=
    ((hf i j).differentiable one_ne_zero _).hasFDerivAt.comp z hasFDerivAt_fst
  have hc : ∀ k : Fin 3, HasFDerivAt (fun z : P3 => z.2 k)
      ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E3 E3)) z :=
    fun k => ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ E3 E3)).hasFDerivAt
  exact (ha.mul (hc i)).mul (hc j)

lemma norm_proj_snd_le (k : Fin 3) :
    ‖(EuclideanSpace.proj k : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E3 E3)‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    have h1 : ‖(EuclideanSpace.proj k : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simpa using PiLp.norm_apply_le v k
    have h2 := ContinuousLinearMap.norm_snd_le ℝ E3 E3
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1)

lemma norm_fderiv_fst_le {F : E3 → ℝ} {M : ℝ} (x : E3) (h : ‖fderiv ℝ F x‖ ≤ M) :
    ‖(fderiv ℝ F x).comp (ContinuousLinearMap.fst ℝ E3 E3)‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans h
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc _ ≤ M * 1 := mul_le_mul h (ContinuousLinearMap.norm_fst_le ℝ E3 E3) (norm_nonneg _) hM
    _ = M := mul_one M

/-- **The bound on `tqD`**: `|D_z f(z.1)(z.2, z.2)| ≤ 9 M (|z.2|² + 2 |z.2|)`. -/
lemma norm_tqD_le {f : Fin 3 → Fin 3 → E3 → ℝ} {M : ℝ} (hfb : ∀ i j x, |f i j x| ≤ M)
    (hfd : ∀ i j x, ‖fderiv ℝ (f i j) x‖ ≤ M) (z : P3) :
    ‖tqD f z‖ ≤ 9 * (M * (‖z.2‖ ^ 2 + 2 * ‖z.2‖)) := by
  set N := ‖z.2‖
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfb 0 0 0)
  have hc : ∀ i, |z.2 i| ≤ N := fun i => by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
  have hN : 0 ≤ N := norm_nonneg _
  have hterm : ∀ i j, ‖((f i j z.1 * z.2 i) •
      ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E3 E3)) +
    z.2 j • (f i j z.1 • ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ E3 E3)) +
      z.2 i • (fderiv ℝ (f i j) z.1).comp (ContinuousLinearMap.fst ℝ E3 E3)))‖ ≤
      M * (N ^ 2 + 2 * N) := fun i j => by
    set a := f i j z.1
    have ha : |a| ≤ M := hfb _ _ _
    have hd := norm_fderiv_fst_le z.1 (hfd i j z.1)
    have hpi := norm_proj_snd_le i
    have hpj := norm_proj_snd_le j
    have hci := hc i
    have hcj := hc j
    calc _ ≤ ‖(a * z.2 i) •
          ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E3 E3))‖ +
          ‖z.2 j • (a • ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp
            (ContinuousLinearMap.snd ℝ E3 E3)) +
            z.2 i • (fderiv ℝ (f i j) z.1).comp (ContinuousLinearMap.fst ℝ E3 E3))‖ :=
          norm_add_le _ _
      _ ≤ (|a| * |z.2 i|) * 1 + |z.2 j| * (|a| * 1 + |z.2 i| * M) := by
        gcongr
        · rw [norm_smul, Real.norm_eq_abs, abs_mul]; gcongr
        · rw [norm_smul, Real.norm_eq_abs]; gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          gcongr
      _ ≤ (M * N) * 1 + N * (M * 1 + N * M) := by gcongr
      _ = M * (N ^ 2 + 2 * N) := by ring
  calc ‖tqD f z‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, M * (N ^ 2 + 2 * N) := by
        unfold tqD
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
    _ = _ := by simp; ring

lemma abs_tensorQuad_le {f : Fin 3 → Fin 3 → E3 → ℝ} {M : ℝ} (hfb : ∀ i j x, |f i j x| ≤ M)
    (z : P3) : |tensorQuad f z| ≤ 9 * (M * ‖z.2‖ ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfb 0 0 0)
  have hc : ∀ i, |z.2 i| ≤ ‖z.2‖ := fun i => by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
  calc |tensorQuad f z| ≤ ∑ i : Fin 3, ∑ j : Fin 3, |f i j z.1 * z.2 i * z.2 j| := by
        unfold tensorQuad
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, M * ‖z.2‖ * ‖z.2‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have := hc i; have := hc j
        gcongr
        · exact hfb i j z.1
    _ = _ := by simp; ring

lemma continuous_tqD {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 1 (f i j)) :
    Continuous (tqD f) := by
  unfold tqD
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have ha : Continuous fun z : P3 => f i j z.1 := (hf i j).continuous.comp continuous_fst
  have hd : Continuous fun z : P3 => fderiv ℝ (f i j) z.1 :=
    ((hf i j).continuous_fderiv one_ne_zero).comp continuous_fst
  have hv : ∀ k : Fin 3, Continuous fun z : P3 => z.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
  have hcomp : Continuous fun z : P3 =>
      (fderiv ℝ (f i j) z.1).comp (ContinuousLinearMap.fst ℝ E3 E3) :=
    (ContinuousLinearMap.compL ℝ P3 E3 ℝ |>.flip (ContinuousLinearMap.fst ℝ E3 E3)).continuous.comp
      hd
  exact ((ha.mul (hv i)).smul continuous_const).add ((hv j).smul ((ha.smul continuous_const).add
    ((hv i).smul hcomp)))

/-! ## The corrector in the polar variable -/

variable {μ : E3 → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ) {R : ℝ} (hR : 0 < R)

local notation "φ" => conformalGeodesicFlow hμ hR

/-- `N(p₀, v) = e^{μ(p₀)} |v|`, as a function of `x = ((p₀, v), s)`. -/
def corrN (x : (E3 × E3) × ℝ) : ℝ := polarRadius μ x.1.1 x.1.2

/-- The flow argument `((p₀, v/N), N s)`. -/
def corrArg (x : (E3 × E3) × ℝ) : P3 × ℝ :=
  ((x.1.1, polarDir μ x.1.1 x.1.2), polarRadius μ x.1.1 x.1.2 * x.2)

/-- The point `φ_{N s}(p₀, v/N)` of the polar geodesic at the fraction `s` of the way. -/
def corrPt (x : (E3 × E3) × ℝ) : P3 := φ (corrArg (μ := μ) x).2 (corrArg (μ := μ) x).1

/-- The integrand `N · f(γ̇, γ̇)`. -/
def corrInt (f : Fin 3 → Fin 3 → E3 → ℝ) (x : (E3 × E3) × ℝ) : ℝ :=
  corrN (μ := μ) x * tensorQuad f (corrPt hμ hR x)

/-- **The corrector in the polar variable**: `W(p₀, v) = ½ ∫₀¹ N(v) f(γ̇, γ̇)(φ_{N s}) ds`. -/
def corrW (f : Fin 3 → Fin 3 → E3 → ℝ) (p v : E3) : ℝ :=
  (1 / 2) * ∫ s in (0 : ℝ)..1, corrInt hμ hR f ((p, v), s)

/-- The set where the polar variable is nonzero. -/
def corrDom : Set ((E3 × E3) × ℝ) := {x | x.1.2 ≠ 0}

lemma isOpen_corrDom : IsOpen corrDom :=
  isOpen_ne_fun (continuous_snd.comp continuous_fst) continuous_const

include hμ in
lemma contDiffAt_corrN {x : (E3 × E3) × ℝ} (hx : x ∈ corrDom) :
    ContDiffAt ℝ 1 (corrN (μ := μ)) x := by
  have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by exact_mod_cast le_top)
  have h1 : ContDiffAt ℝ 1 (fun x : (E3 × E3) × ℝ => Real.exp (μ x.1.1)) x :=
    (Real.contDiff_exp.comp (hμ1.comp (contDiff_fst.comp contDiff_fst))).contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun x : (E3 × E3) × ℝ => ‖x.1.2‖) x :=
    (contDiffAt_norm ℝ hx).comp x (contDiff_snd.comp contDiff_fst).contDiffAt
  exact h1.mul h2

lemma contDiffAt_corrPt {x : (E3 × E3) × ℝ} (hx : x ∈ corrDom) :
    ContDiffAt ℝ 1 (corrPt hμ hR) x := by
  have hN := contDiffAt_corrN hμ hx
  have hNpos : corrN (μ := μ) x ≠ 0 := (polarRadius_pos hx).ne'
  have hdir : ContDiffAt ℝ 1 (fun x : (E3 × E3) × ℝ => polarDir μ x.1.1 x.1.2) x :=
    (hN.inv hNpos).smul (contDiff_snd.comp contDiff_fst).contDiffAt
  have harg : ContDiffAt ℝ 1 (corrArg (μ := μ)) x :=
    ((contDiff_fst.comp contDiff_fst).contDiffAt.prodMk hdir).prodMk (hN.mul contDiffAt_snd)
  exact (conformalGeodesicFlow_contDiff hμ hR 1).contDiffAt.comp x harg

/-- The full derivative of the integrand (product and chain rule order). -/
def corrD (f : Fin 3 → Fin 3 → E3 → ℝ) (x : (E3 × E3) × ℝ) : (E3 × E3) × ℝ →L[ℝ] ℝ :=
  corrN (μ := μ) x • (tqD f (corrPt hμ hR x)).comp (fderiv ℝ (corrPt hμ hR) x) +
    tensorQuad f (corrPt hμ hR x) • fderiv ℝ (corrN (μ := μ)) x

lemma hasFDerivAt_corrInt {f : Fin 3 → Fin 3 → E3 → ℝ} (hf : ∀ i j, ContDiff ℝ 1 (f i j))
    {x : (E3 × E3) × ℝ} (hx : x ∈ corrDom) :
    HasFDerivAt (corrInt hμ hR f) (corrD hμ hR f x) x := by
  have hN := ((contDiffAt_corrN hμ hx).differentiableAt one_ne_zero).hasFDerivAt
  have hP := ((contDiffAt_corrPt hμ hR hx).differentiableAt one_ne_zero).hasFDerivAt
  exact hN.mul ((hasFDerivAt_tensorQuad hf _).comp x hP)

/-- The `f`-independent coefficient of the derivative bound. -/
def corrCoef (x : (E3 × E3) × ℝ) : ℝ :=
  ‖(corrPt hμ hR x).2‖ ^ 2 * ‖fderiv ℝ (corrN (μ := μ)) x‖ +
    |corrN (μ := μ) x| * ((‖(corrPt hμ hR x).2‖ ^ 2 + 2 * ‖(corrPt hμ hR x).2‖) *
      ‖fderiv ℝ (corrPt hμ hR) x‖)

lemma norm_corrD_le {f : Fin 3 → Fin 3 → E3 → ℝ} {M : ℝ} (hfb : ∀ i j x, |f i j x| ≤ M)
    (hfd : ∀ i j x, ‖fderiv ℝ (f i j) x‖ ≤ M) (x : (E3 × E3) × ℝ) :
    ‖corrD hμ hR f x‖ ≤ 9 * M * corrCoef hμ hR x := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfb 0 0 0)
  have h1 := norm_tqD_le hfb hfd (corrPt hμ hR x)
  have h2 := abs_tensorQuad_le hfb (corrPt hμ hR x)
  unfold corrD corrCoef
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h3 : ‖(tqD f (corrPt hμ hR x)).comp (fderiv ℝ (corrPt hμ hR) x)‖ ≤
      9 * (M * (‖(corrPt hμ hR x).2‖ ^ 2 + 2 * ‖(corrPt hμ hR x).2‖)) *
        ‖fderiv ℝ (corrPt hμ hR) x‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
  calc _ ≤ |corrN (μ := μ) x| * (9 * (M * (‖(corrPt hμ hR x).2‖ ^ 2 +
        2 * ‖(corrPt hμ hR x).2‖)) * ‖fderiv ℝ (corrPt hμ hR) x‖) +
        9 * (M * ‖(corrPt hμ hR x).2‖ ^ 2) * ‖fderiv ℝ (corrN (μ := μ)) x‖ := by gcongr
    _ = _ := by ring

lemma continuousOn_corrCoef : ContinuousOn (corrCoef hμ hR) corrDom := by
  have hN : ContDiffOn ℝ 1 (corrN (μ := μ)) corrDom := fun x hx =>
    (contDiffAt_corrN hμ hx).contDiffWithinAt
  have hP : ContDiffOn ℝ 1 (corrPt hμ hR) corrDom := fun x hx =>
    (contDiffAt_corrPt hμ hR hx).contDiffWithinAt
  have hNd := hN.continuousOn_fderiv_of_isOpen isOpen_corrDom le_rfl
  have hPd := hP.continuousOn_fderiv_of_isOpen isOpen_corrDom le_rfl
  have hP2 : ContinuousOn (fun x => (corrPt hμ hR x).2) corrDom :=
    continuous_snd.comp_continuousOn hP.continuousOn
  unfold corrCoef
  exact ((hP2.norm.pow 2).mul hNd.norm).add (hN.continuousOn.abs.mul
    (((hP2.norm.pow 2).add (continuousOn_const.mul hP2.norm)).mul hPd.norm))

/-- The polar-variable slot `v ↦ ((p₀, v), s)`. -/
def vSlot : E3 →L[ℝ] (E3 × E3) × ℝ :=
  ((0 : E3 →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ E3)).prod (0 : E3 →L[ℝ] ℝ)

lemma hasFDerivAt_vSlot (p v : E3) (s : ℝ) :
    HasFDerivAt (fun w : E3 => ((p, w), s)) vSlot v :=
  ((hasFDerivAt_const p v).prodMk (hasFDerivAt_id v)).prodMk (hasFDerivAt_const s v)

lemma norm_vSlot_le : ‖vSlot‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    simp [vSlot, Prod.norm_def]

/-- **The change of variables `τ = N s`**: `W(p₀, v) = ½ ∫₀^{N(v)} f(γ̇, γ̇)`. -/
theorem corrW_eq (f : Fin 3 → Fin 3 → E3 → ℝ) (p : E3) {v : E3} (hv : v ≠ 0) :
    corrW hμ hR f p v = (1 / 2) * ∫ τ in (0 : ℝ)..polarRadius μ p v,
      tensorQuad f (φ τ (p, polarDir μ p v)) := by
  have hN : polarRadius μ p v ≠ 0 := (polarRadius_pos hv).ne'
  unfold corrW corrInt corrN corrPt corrArg
  simp only
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left
      (fun τ => tensorQuad f (φ τ (p, polarDir μ p v))) hN, mul_zero, mul_one, smul_eq_mul]
  field_simp

/-- **The uniform `C¹` bound in the polar variable (R3a).** For every compact set `K` of
`(p₀, v)` with `v ≠ 0` there is `C ≥ 0` such that for every `C¹` tensor `f` with `|f|, |Df| ≤ M`,
`W(p₀, ·)` is differentiable at `v` with `|D_v W| ≤ C M`, for all `(p₀, v) ∈ K`. -/
theorem exists_hasFDerivAt_corrW {K : Set (E3 × E3)} (hK : IsCompact K)
    (hK0 : ∀ x ∈ K, x.2 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 3 → Fin 3 → E3 → ℝ, (∀ i j, ContDiff ℝ 1 (f i j)) →
      ∀ M : ℝ, (∀ i j x, |f i j x| ≤ M) → (∀ i j x, ‖fderiv ℝ (f i j) x‖ ≤ M) →
      ∀ x ∈ K, ∃ D : E3 →L[ℝ] ℝ, HasFDerivAt (corrW hμ hR f x.1) D x.2 ∧ ‖D‖ ≤ C * M := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open
    (isOpen_ne_fun continuous_snd continuous_const) hK0
  have hS : IsCompact (cthickening δ K ×ˢ Icc (0 : ℝ) 1) :=
    hK.cthickening.prod isCompact_Icc
  have hSdom : cthickening δ K ×ˢ Icc (0 : ℝ) 1 ⊆ corrDom := fun x hx => hδK hx.1
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
    ((continuousOn_corrCoef hμ hR).mono hSdom)
  refine ⟨9 / 2 * max B 0, by positivity, fun f hf M hfb hfd x hx => ?_⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfb 0 0 0)
  obtain ⟨p, v⟩ := x
  have hnear : ∀ w ∈ ball v δ, (p, w) ∈ cthickening δ K := fun w hw =>
    thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨(p, v), hx, by
      rw [Prod.dist_eq, dist_self]; simpa [mem_ball] using hw⟩)
  have hdom : ∀ w ∈ ball v δ, ∀ s : ℝ, ((p, w), s) ∈ corrDom := fun w hw _ => hδK (hnear w hw)
  have hcont : ∀ w ∈ ball v δ, Continuous fun s : ℝ => corrInt hμ hR f ((p, w), s) := fun w hw =>
    continuous_iff_continuousAt.2 fun s =>
      ((hasFDerivAt_corrInt hμ hR hf (hdom w hw s)).continuousAt).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have hDcont : Continuous fun s : ℝ => (corrD hμ hR f ((p, v), s)).comp vSlot := by
    have hN : ContDiffOn ℝ 1 (corrN (μ := μ)) corrDom := fun x hx =>
      (contDiffAt_corrN hμ hx).contDiffWithinAt
    have hP : ContDiffOn ℝ 1 (corrPt hμ hR) corrDom := fun x hx =>
      (contDiffAt_corrPt hμ hR hx).contDiffWithinAt
    have hNd := hN.continuousOn_fderiv_of_isOpen isOpen_corrDom le_rfl
    have hPd := hP.continuousOn_fderiv_of_isOpen isOpen_corrDom le_rfl
    have hD : ContinuousOn (corrD hμ hR f) corrDom := by
      unfold corrD
      have hPc := hP.continuousOn
      refine (hN.continuousOn.smul ?_).add ?_
      · exact ((ContinuousLinearMap.compL ℝ ((E3 × E3) × ℝ) P3 ℝ).continuous₂.comp_continuousOn
          (((continuous_tqD hf).comp_continuousOn hPc).prodMk hPd))
      · exact ((RayUpperBound3D.continuous_tensorQuad fun i j =>
          (hf i j).continuous).comp_continuousOn hPc).smul hNd
    have hline : Continuous fun s : ℝ => ((p, v), s) := continuous_const.prodMk continuous_id
    have h1 : Continuous fun s : ℝ => corrD hμ hR f ((p, v), s) :=
      hD.comp_continuous hline fun s => hdom v (mem_ball_self hδ) s
    exact ((ContinuousLinearMap.compL ℝ E3 ((E3 × E3) × ℝ) ℝ).flip vSlot).continuous.comp h1
  have hbd : ∀ w ∈ ball v δ, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(corrD hμ hR f ((p, w), s)).comp vSlot‖ ≤ 9 * M * max B 0 := fun w hw s hs => by
    have hc : corrCoef hμ hR ((p, w), s) ≤ max B 0 := by
      have h := hB ((p, w), s) (mk_mem_prod (hnear w hw) hs)
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (le_max_left _ _))
    have h1 := norm_corrD_le hμ hR hfb hfd ((p, w), s)
    have h2 : 9 * M * corrCoef hμ hR ((p, w), s) ≤ 9 * M * max B 0 :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    calc _ ≤ ‖corrD hμ hR f ((p, w), s)‖ * ‖vSlot‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (9 * M * max B 0) * 1 :=
          mul_le_mul (h1.trans h2) norm_vSlot_le (norm_nonneg _) (by positivity)
      _ = 9 * M * max B 0 := mul_one _
  have hI := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (a := 0) (b := 1) (ball_mem_nhds v hδ)
    (F := fun w s => corrInt hμ hR f ((p, w), s))
    (F' := fun w s => (corrD hμ hR f ((p, w), s)).comp vSlot)
    (bound := fun _ => 9 * M * max B 0)
    (Filter.eventually_of_mem (ball_mem_nhds v hδ) fun w hw => (hcont w hw).aestronglyMeasurable)
    ((hcont v (mem_ball_self hδ)).intervalIntegrable 0 1)
    hDcont.aestronglyMeasurable
    (Eventually.of_forall fun s hs w hw => by
      rw [uIoc_of_le zero_le_one] at hs
      exact hbd w hw s ⟨hs.1.le, hs.2⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun s _ w hw => by
      have h := (hasFDerivAt_corrInt hμ hR hf (hdom w hw s)).comp w (hasFDerivAt_vSlot p w s)
      exact h)
  refine ⟨_, hI.const_mul (1 / 2 : ℝ), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun s => (corrD hμ hR f ((p, v), s)).comp vSlot) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      exact hbd v (mem_ball_self hδ) s ⟨hs.1.le, hs.2⟩
  simp only [sub_zero, abs_one, mul_one] at hint
  calc 1 / 2 * _ ≤ 1 / 2 * (9 * M * max B 0) := by gcongr
    _ = 9 / 2 * max B 0 * M := by ring

end MathlibExt.Analysis.Scattering.CorrectorSmooth3D
