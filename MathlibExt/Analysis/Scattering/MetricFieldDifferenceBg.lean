/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFieldDifference

/-!
# Field layer around an arbitrary background cometric (BR1-Curved R4a)

`MetricFieldDifference.exists_fieldDiff` compares the cut-off geodesic field `V_G` with the flat
one and needs `‖G - id‖ ≤ 1/4` everywhere. Here the background is an arbitrary cometric `G₀`
(no global bound: e.g. `G₀ = e^{-2m(x₀)} I` for the hyperbolic profile). For every `k` there are
`C, B ≥ 0` and `δ₀ > 0` such that every cometric `G` with `‖D^j (G - G₀)‖ ≤ δ ≤ δ₀` for `j ≤ k + 1`
has

  `‖D^j (V_G - V_{G₀})‖ ≤ C δ`  and  `‖D^j V_G‖ ≤ B`  for `j ≤ k`.

Route: the field only sees `G` on `closedBall 0 (R + 1)` (the spatial cut-off), so it is the same
compactly supported model function of the jet of the *localised* cometric `χ • G`
(`χ = 1` on `closedBall 0 (R + 1)`, `0` off `ball 0 (R + 2)`), now with cut-offs `‖A‖ ≤ Λ`,
`‖A'‖ ≤ Λ`, `‖ξ‖ ≤ Ξ` whose radii come from compactness bounds of `G₀` on the ball
(`fieldModelBg`, `hamCutoffField_eq_fieldModelBg`). The localised jets have globally bounded
derivatives, so `compDiffBound` applies as in the flat case.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg

open Real Metric Set Filter
open scoped RealInnerProductSpace NNReal Topology
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricFieldDifference
open MathlibExt.Analysis.Calculus.CompDifference

noncomputable section

variable {d : ℕ}

local instance instNACGEnd : NormedAddCommGroup (Ed d →L[ℝ] Ed d) := inferInstance
local instance instNSEnd : NormedSpace ℝ (Ed d →L[ℝ] Ed d) := inferInstance
local instance instNACGBil : NormedAddCommGroup (Ed d →L[ℝ] Ed d →L[ℝ] Ed d) := inferInstance
local instance instNSBil : NormedSpace ℝ (Ed d →L[ℝ] Ed d →L[ℝ] Ed d) := inferInstance
local instance instFDEnd : FiniteDimensional ℝ (Ed d →L[ℝ] Ed d) := inferInstance
local instance instFDBil : FiniteDimensional ℝ (Ed d →L[ℝ] Ed d →L[ℝ] Ed d) := inferInstance
local instance instNACGFieldIn : NormedAddCommGroup (FieldIn d) := inferInstance
local instance instNSFieldIn : NormedSpace ℝ (FieldIn d) := inferInstance
local instance instFDFieldIn : FiniteDimensional ℝ (FieldIn d) := inferInstance

/-! ## Leibniz for a scalar factor -/

section Leibniz

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

theorem norm_iteratedFDeriv_smul_le' {f : X → ℝ} {g : X → Y} {n : ℕ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (x : X) {a b : ℝ}
    (ha : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ a) (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ b) :
    ‖iteratedFDeriv ℝ n (fun y => f y • g y) x‖ ≤ 2 ^ n * (a * b) := by
  refine (norm_iteratedFDeriv_smul_le hf hg x le_rfl).trans ?_
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (Nat.zero_le _))
  have hsum : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (n - i) g x‖ ≤ (n.choose i : ℝ) * (a * b) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha i hin) (hb (n - i) (by omega))
      (norm_nonneg _) ha0) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hsum).trans_eq ?_
  rw [← Finset.sum_mul]
  have : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [this]

end Leibniz

/-! ## Localisation and the model -/

/-- `1` on `closedBall 0 (R + 1)`, `0` off `ball 0 (R + 2)`. -/
def locBump {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Ed d) :=
  ⟨R + 1, R + 2, by linarith, by linarith⟩

/-- The localised cometric `χ • G`. -/
def locG {R : ℝ} (hR : 0 < R) (G : Ed d → Ed d →L[ℝ] Ed d) (y : Ed d) : Ed d →L[ℝ] Ed d :=
  locBump hR y • G y

/-- A bump `1` on `closedBall 0 Λ`, `0` off `ball 0 (2Λ)`. -/
def radBump (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [HasContDiffBump V]
    {Λ : ℝ} (hΛ : 0 < Λ) : ContDiffBump (0 : V) :=
  ⟨Λ, 2 * Λ, hΛ, by linarith⟩

lemma radBump_eq_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [HasContDiffBump V]
    {Λ : ℝ} (hΛ : 0 < Λ) {v : V} (hv : ‖v‖ ≤ Λ) : radBump V hΛ v = 1 :=
  (radBump V hΛ).one_of_mem_closedBall (by simpa [radBump, dist_zero_right] using hv)

lemma radBump_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [HasContDiffBump V]
    {Λ : ℝ} (hΛ : 0 < Λ) {v : V} (hv : 2 * Λ ≤ ‖v‖) : radBump V hΛ v = 0 :=
  (radBump V hΛ).zero_of_le_dist (by simpa [radBump, dist_zero_right] using hv)

/-- **The model field with background radii.** -/
def fieldModelBg {R : ℝ} (hR : 0 < R) {Ξ Λ : ℝ} (hΞ : 0 < Ξ) (hΛ : 0 < Λ) (y : FieldIn d) :
    Phase d :=
  (spaceBump hR y.1.1 * hamBump (1 / 2 * ⟪y.1.2, y.2.1 y.1.2⟫) * radBump (Ed d) hΞ y.1.2 *
      radBump (Ed d →L[ℝ] Ed d) hΛ y.2.1 * radBump (Ed d →L[ℝ] Ed d →L[ℝ] Ed d) hΛ y.2.2) •
    (y.2.1 y.1.2, -posVec y.1.2 y.2.2)

theorem contDiff_fieldModelBg {R : ℝ} (hR : 0 < R) {Ξ Λ : ℝ} (hΞ : 0 < Ξ) (hΛ : 0 < Λ) :
    ContDiff ℝ (⊤ : ℕ∞) (fieldModelBg (d := d) hR hΞ hΛ) := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => y.1.1) := contDiff_fst.comp contDiff_fst
  have hξ : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => y.1.2) := contDiff_snd.comp contDiff_fst
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => y.2.1) := contDiff_fst.comp contDiff_snd
  have hA' : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => y.2.2) := contDiff_snd.comp contDiff_snd
  have hAξ : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => y.2.1 y.1.2) := hA.clm_apply hξ
  have hH : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => 1 / 2 * ⟪y.1.2, y.2.1 y.1.2⟫) :=
    contDiff_const.mul (hξ.inner ℝ hAξ)
  have hflip : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : FieldIn d => (ContinuousLinearMap.apply ℝ (Ed d) y.1.2).comp y.2.2) :=
    ((ContinuousLinearMap.apply ℝ (Ed d) :
      Ed d →L[ℝ] (Ed d →L[ℝ] Ed d) →L[ℝ] Ed d).contDiff.comp hξ).clm_comp hA'
  have hinn : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => innerSL ℝ y.1.2) :=
    (innerSL ℝ).contDiff.comp hξ
  have hpos : ContDiff ℝ (⊤ : ℕ∞) (fun y : FieldIn d => posVec y.1.2 y.2.2) := by
    have := ((InnerProductSpace.toDual ℝ (Ed d)).symm.contDiff.comp
      (hinn.clm_comp hflip)).const_smul (1 / 2 : ℝ)
    exact this
  unfold fieldModelBg
  exact (((((spaceBump hR).contDiff.comp hx).mul (hamBump.contDiff.comp hH)).mul
    ((radBump (Ed d) hΞ).contDiff.comp hξ)).mul ((radBump (Ed d →L[ℝ] Ed d) hΛ).contDiff.comp hA)).mul
      ((radBump (Ed d →L[ℝ] Ed d →L[ℝ] Ed d) hΛ).contDiff.comp hA') |>.smul (hAξ.prodMk hpos.neg)

theorem fieldModelBg_eq_zero_of_large {R : ℝ} (hR : 0 < R) {Ξ Λ : ℝ} (hΞ : 0 < Ξ) (hΛ : 0 < Λ)
    (y : FieldIn d) (hy : max (R + 1) (max (2 * Ξ) (2 * Λ)) ≤ ‖y‖) :
    fieldModelBg hR hΞ hΛ y = 0 := by
  suffices h : spaceBump hR y.1.1 * hamBump (1 / 2 * ⟪y.1.2, y.2.1 y.1.2⟫) * radBump (Ed d) hΞ y.1.2 *
      radBump (Ed d →L[ℝ] Ed d) hΛ y.2.1 * radBump (Ed d →L[ℝ] Ed d →L[ℝ] Ed d) hΛ y.2.2 = 0 by simp only [fieldModelBg, h, zero_smul]
  have hy' : max (R + 1) (max (2 * Ξ) (2 * Λ)) ≤
      max (max ‖y.1.1‖ ‖y.1.2‖) (max ‖y.2.1‖ ‖y.2.2‖) := by
    simpa [Prod.norm_def] using hy
  by_cases hx : R + 1 ≤ ‖y.1.1‖
  · rw [(spaceBump hR).zero_of_le_dist (by simpa [spaceBump, dist_zero_right] using hx)]; ring
  by_cases hξ : 2 * Ξ ≤ ‖y.1.2‖
  · rw [radBump_eq_zero hΞ hξ]; ring
  by_cases hA : 2 * Λ ≤ ‖y.2.1‖
  · rw [radBump_eq_zero hΛ hA]; ring
  by_cases hA' : 2 * Λ ≤ ‖y.2.2‖
  · rw [radBump_eq_zero hΛ hA']; ring
  push Not at hx hξ hA hA'
  exfalso
  have h1 : R + 1 ≤ max (R + 1) (max (2 * Ξ) (2 * Λ)) := le_max_left _ _
  have h2 : 2 * Ξ ≤ max (R + 1) (max (2 * Ξ) (2 * Λ)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 2 * Λ ≤ max (R + 1) (max (2 * Ξ) (2 * Λ)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have : max (max ‖y.1.1‖ ‖y.1.2‖) (max ‖y.2.1‖ ‖y.2.2‖) <
      max (R + 1) (max (2 * Ξ) (2 * Λ)) :=
    max_lt (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
  linarith


/-- **The field is the model of the localised jet.** Only the behaviour of `G` on
`ball 0 (R + 1)` enters: there `‖G‖, ‖DG‖ ≤ Λ`, and energy `< 3/4` forces `‖ξ‖ ≤ Ξ`. -/
theorem hamCutoffField_eq_fieldModelBg {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ}
    (hR : 0 < R) {Ξ Λ : ℝ} (hΞ : 0 < Ξ) (hΛ : 0 < Λ)
    (hA : ∀ x : Ed d, ‖x‖ < R + 1 → ‖G x‖ ≤ Λ ∧ ‖fderiv ℝ G x‖ ≤ Λ)
    (hξ : ∀ q : Phase d, ‖q.1‖ < R + 1 → metricHam G q < 3 / 4 → ‖q.2‖ ≤ Ξ) (q : Phase d) :
    hamCutoffField (metricHam G) hR q = fieldModelBg hR hΞ hΛ (fieldIn (locG hR G) q) := by
  have hHq : (1 / 2 * ⟪q.2, G q.1 q.2⟫) = metricHam G q := rfl
  by_cases hx : ‖q.1‖ < R + 1
  · have hloc : locG hR G =ᶠ[𝓝 q.1] G := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
      have hy' : ‖y‖ ≤ R + 1 := (mem_ball_zero_iff.mp hy).le
      simp only [locG]
      rw [(locBump hR).one_of_mem_closedBall (by
        simpa [locBump, mem_closedBall, dist_zero_right] using hy'), one_smul]
    have hjet : fieldIn (locG hR G) q = fieldIn G q := by
      simp only [fieldIn, hloc.eq_of_nhds, hloc.fderiv_eq]
    rw [hjet]
    by_cases hb : hamBump (metricHam G q) = 0
    · simp only [hamCutoffField, fieldModelBg, fieldIn, hHq, hb, mul_zero, zero_mul, zero_smul]
    · have hsupp : metricHam G q ∈ Function.support hamBump := hb
      rw [hamBump.support_eq] at hsupp
      have hlt : metricHam G q < 3 / 4 := by
        have := mem_ball.mp hsupp
        rw [Real.dist_eq] at this
        simp only [hamBump] at this
        linarith [le_abs_self (metricHam G q - 1 / 2)]
      obtain ⟨hA0, hA1⟩ := hA q.1 hx
      simp only [hamCutoffField, fieldModelBg, fieldIn, hHq,
        radBump_eq_one hΞ (hξ q hx hlt), radBump_eq_one hΛ hA0, radBump_eq_one hΛ hA1, mul_one,
        hamField, momGrad_metricHam hG, posGrad_metricHam hG.smooth]
  · push Not at hx
    have h0 : spaceBump hR q.1 = 0 :=
      (spaceBump hR).zero_of_le_dist (by simpa [spaceBump, dist_zero_right] using hx)
    simp only [hamCutoffField, fieldModelBg, fieldIn, h0, zero_mul, zero_smul]

/-! ## Jet bounds for a general smooth cometric field -/

theorem norm_iteratedFDeriv_fieldIn_le' {L : Ed d → Ed d →L[ℝ] Ed d}
    (hL : ContDiff ℝ (⊤ : ℕ∞) L) {i : ℕ} (hi1 : 1 ≤ i) (q : Phase d) :
    ‖iteratedFDeriv ℝ i (fieldIn L) q‖ ≤
      max 1 (max ‖iteratedFDeriv ℝ i L q.1‖ ‖iteratedFDeriv ℝ (i + 1) L q.1‖) := by
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  have c1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase d => L q.1) := hL.comp contDiff_fst
  have c2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase d => fderiv ℝ L q.1) :=
    (hL.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp contDiff_fst
  have hfun : fieldIn L = fun q : Phase d => (id q, (L q.1, fderiv ℝ L q.1)) := rfl
  rw [hfun, iteratedFDeriv_prodMk (contDiff_id (𝕜 := ℝ) (E := Phase d)).contDiffAt (c1.prodMk
      c2).contDiffAt hi',
    iteratedFDeriv_prodMk c1.contDiffAt c2.contDiffAt hi']
  refine (ContinuousMultilinearMap.opNorm_prod _ _).le.trans (max_le ?_
    ((ContinuousMultilinearMap.opNorm_prod _ _).le.trans (max_le ?_ ?_)))
  · exact (norm_iteratedFDeriv_id_le hi1 q).trans (le_max_left _ _)
  · exact (norm_iteratedFDeriv_comp_fst_le (F := Ed d) (hL.of_le hi') le_rfl q).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (norm_iteratedFDeriv_comp_fst_fderiv_le hL i q).trans
      ((le_max_right _ _).trans (le_max_right _ _))

theorem norm_iteratedFDeriv_fieldIn_sub_le' {L₁ L₂ : Ed d → Ed d →L[ℝ] Ed d}
    (h₁ : ContDiff ℝ (⊤ : ℕ∞) L₁) (h₂ : ContDiff ℝ (⊤ : ℕ∞) L₂) (i : ℕ) (q : Phase d) :
    ‖iteratedFDeriv ℝ i (fun q => fieldIn L₁ q - fieldIn L₂ q) q‖ ≤
      max ‖iteratedFDeriv ℝ i (fun y => L₁ y - L₂ y) q.1‖
        ‖iteratedFDeriv ℝ (i + 1) (fun y => L₁ y - L₂ y) q.1‖ := by
  set H : Ed d → Ed d →L[ℝ] Ed d := fun y => L₁ y - L₂ y
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := h₁.sub h₂
  have hDH : ∀ x, fderiv ℝ L₁ x - fderiv ℝ L₂ x = fderiv ℝ H x := fun x => by
    rw [fderiv_fun_sub (h₁.differentiable (by simp) x) (h₂.differentiable (by simp) x)]
  have heq : (fun q => fieldIn L₁ q - fieldIn L₂ q) =
      fun q : Phase d => ((0 : Phase d), (H q.1, fderiv ℝ H q.1)) := by
    funext q
    simp only [fieldIn, Prod.mk_sub_mk, sub_self, H, hDH]
  rw [heq]
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  have c1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase d => H q.1) := hH.comp contDiff_fst
  have c2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase d => fderiv ℝ H q.1) :=
    (hH.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp contDiff_fst
  rw [iteratedFDeriv_prodMk contDiff_const.contDiffAt (c1.prodMk c2).contDiffAt hi',
    iteratedFDeriv_prodMk c1.contDiffAt c2.contDiffAt hi']
  refine (ContinuousMultilinearMap.opNorm_prod _ _).le.trans (max_le ?_
    ((ContinuousMultilinearMap.opNorm_prod _ _).le.trans (max_le ?_ ?_)))
  · rw [show (fun _ : Phase d => (0 : Phase d)) = (0 : Phase d → Phase d) from rfl,
      iteratedFDeriv_zero]
    simp
  · exact (norm_iteratedFDeriv_comp_fst_le (F := Ed d) (hH.of_le hi') le_rfl q).trans
      (le_max_left _ _)
  · exact (norm_iteratedFDeriv_comp_fst_fderiv_le hH i q).trans (le_max_right _ _)

/-! ## Compactness constants of the background -/

/-- Uniform positivity of a cometric on a closed ball. -/
theorem exists_coercive {G₀ : Ed d → Ed d →L[ℝ] Ed d} (hG₀ : IsCometric G₀) (r : ℝ) :
    ∃ l : ℝ, 0 < l ∧ ∀ x : Ed d, ‖x‖ ≤ r → ∀ ξ : Ed d, l * ‖ξ‖ ^ 2 ≤ ⟪ξ, G₀ x ξ⟫ := by
  set K : Set (Ed d × Ed d) := closedBall (0 : Ed d) r ×ˢ sphere (0 : Ed d) 1
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hf : Continuous (fun p : Ed d × Ed d => ⟪p.2, G₀ p.1 p.2⟫) :=
    continuous_snd.inner ((hG₀.smooth.continuous.comp continuous_fst).clm_apply continuous_snd)
  have hscale : ∀ (x ξ : Ed d), ξ ≠ 0 → (x, ‖ξ‖⁻¹ • ξ) ∈ K → ‖x‖ ≤ r ∧
      ⟪ξ, G₀ x ξ⟫ = ‖ξ‖ ^ 2 * ⟪‖ξ‖⁻¹ • ξ, G₀ x (‖ξ‖⁻¹ • ξ)⟫ := by
    intro x ξ hξ hK
    refine ⟨by simpa [mem_closedBall, dist_zero_right] using hK.1, ?_⟩
    have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have : ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ) := by simp [smul_smul, hn.ne']
    conv_lhs => rw [this]
    simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  by_cases hne : K.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := hKc.exists_isMinOn hne hf.continuousOn
    set l := ⟪p₀.2, G₀ p₀.1 p₀.2⟫
    have hl : 0 < l := hG₀.pos _ _ (by
      intro h; have := hp₀.2; rw [mem_sphere_zero_iff_norm, h, norm_zero] at this
      norm_num at this)
    refine ⟨l, hl, fun x hx ξ => ?_⟩
    by_cases hξ : ξ = 0
    · simp [hξ]
    have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hK : (x, ‖ξ‖⁻¹ • ξ) ∈ K := ⟨by simpa [mem_closedBall, dist_zero_right] using hx, by
      simp [norm_smul, hn.ne']⟩
    rw [(hscale x ξ hξ hK).2]
    have := hmin hK
    simp only at this
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · refine ⟨1, one_pos, fun x hx ξ => ?_⟩
    by_cases hξ : ξ = 0
    · simp [hξ]
    exfalso
    have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    exact hne ⟨(x, ‖ξ‖⁻¹ • ξ), by simpa [mem_closedBall, dist_zero_right] using hx, by
      simp [norm_smul, hn.ne']⟩

lemma contDiff_locBump {R : ℝ} (hR : 0 < R) : ContDiff ℝ (⊤ : ℕ∞) (locBump (d := d) hR) :=
  (locBump hR).contDiff

lemma locBump_eq_zero {R : ℝ} (hR : 0 < R) (y : Ed d) (hy : R + 2 ≤ ‖y‖) : locBump hR y = 0 :=
  (locBump hR).zero_of_le_dist (by simpa [locBump, dist_zero_right] using hy)

lemma contDiff_locG {R : ℝ} (hR : 0 < R) {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) : ContDiff ℝ (⊤ : ℕ∞) (locG hR G) :=
  (contDiff_locBump hR).smul hG

lemma locG_sub {R : ℝ} (hR : 0 < R) (G G₀ : Ed d → Ed d →L[ℝ] Ed d) :
    (fun y => locG hR G y - locG hR G₀ y) = fun y => locBump hR y • (G y - G₀ y) := by
  funext y; simp [locG, smul_sub]

/-! ## The field layer -/

/-- **Field layer around a background cometric `G₀`.** -/
theorem exists_fieldDiffBg {G₀ : Ed d → Ed d →L[ℝ] Ed d} (hG₀ : IsCometric G₀) {R : ℝ}
    (hR : 0 < R) (k : ℕ) :
    ∃ C B δ₀ : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ 0 < δ₀ ∧ ∀ G : Ed d → Ed d →L[ℝ] Ed d, IsCometric G →
      ∀ δ : ℝ, δ ≤ δ₀ →
      (∀ j ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ j (fun y => G y - G₀ y) x‖ ≤ δ) →
      (∀ j ≤ k, ∀ q, ‖iteratedFDeriv ℝ j
        (fun q => cutField G hR q - cutField G₀ hR q) q‖ ≤ C * δ) ∧
      (∀ j ≤ k, ∀ q, ‖iteratedFDeriv ℝ j (cutField G hR) q‖ ≤ B) := by
  -- compactness constants of `G₀` on `closedBall 0 (R + 1)`
  obtain ⟨l, hl, hcoer⟩ := exists_coercive hG₀ (R + 1)
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : Ed d) (R + 1)).exists_bound_of_continuousOn
    hG₀.smooth.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : Ed d) (R + 1)).exists_bound_of_continuousOn
    (hG₀.smooth.continuous_fderiv (by simp)).continuousOn
  set Λ : ℝ := max (max C₁ C₂) 0 + 1
  have hΛ : 0 < Λ := by positivity
  set Ξ : ℝ := 3 / l + 1
  have hΞ : 0 < Ξ := by positivity
  set δ₀ : ℝ := min (l / 2) 1
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) one_pos
  -- the model
  set F := fieldModelBg (d := d) hR hΞ hΛ
  have hFb : IsBoundedContDiff (k + 1) F :=
    isBoundedContDiff_of_compact_support (contDiff_fieldModelBg hR hΞ hΛ)
      (fun y hy => fieldModelBg_eq_zero_of_large hR hΞ hΛ y hy) (k + 1)
  obtain ⟨BF, hBF0, hBF⟩ := exists_uniform_bound hFb.2
  -- the localising bump and the localised background
  have hχb : IsBoundedContDiff (k + 1) (locBump (d := d) hR) :=
    isBoundedContDiff_of_compact_support (contDiff_locBump hR) (locBump_eq_zero hR) (k + 1)
  obtain ⟨Bχ, hBχ0, hBχ⟩ := exists_uniform_bound hχb.2
  have hL0b : IsBoundedContDiff (k + 1) (locG hR G₀) :=
    isBoundedContDiff_of_compact_support (contDiff_locG hR hG₀.smooth)
      (R := R + 2) (fun y hy => by simp [locG, locBump_eq_zero hR y hy]) (k + 1)
  obtain ⟨BL, hBL0, hBL⟩ := exists_uniform_bound hL0b.2
  set Bc : ℝ := max BF (max 1 (BL + 2 ^ (k + 1) * (Bχ * 1)))
  obtain ⟨C, hC0, hC⟩ := compDiffBound k (Phase d) (FieldIn d) (Phase d) Bc
  -- the background field
  have hV0b : IsBoundedContDiff k (cutField G₀ hR) :=
    isBoundedContDiff_hamCutoffField (contDiff_metricHam hG₀.smooth) hR
      (isCoerciveOn_metricHam hG₀ R) k
  obtain ⟨B0, hB00, hB0⟩ := exists_uniform_bound hV0b.2
  set C' : ℝ := C * (2 ^ (k + 1) * Bχ)
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨C', B0 + C' * δ₀, δ₀, hC'0, by positivity, hδ₀, fun G hG δ hδ hGb => ?_⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hGb 0 (Nat.zero_le _) 0)
  have hδ1 : δ ≤ 1 := hδ.trans (min_le_right _ _)
  have hδl : δ ≤ l / 2 := hδ.trans (min_le_left _ _)
  -- the model identity for any cometric `δ`-close to `G₀` in `C¹`
  have key : ∀ G' : Ed d → Ed d →L[ℝ] Ed d, IsCometric G' → ∀ δ' : ℝ, δ' ≤ δ₀ →
      (∀ j ≤ 1, ∀ x, ‖iteratedFDeriv ℝ j (fun y => G' y - G₀ y) x‖ ≤ δ') →
      cutField G' hR = fun q => F (fieldIn (locG hR G') q) := by
    intro G' hG' δ' hδ' hb
    have hδ'1 : δ' ≤ 1 := hδ'.trans (min_le_right _ _)
    have hδ'l : δ' ≤ l / 2 := hδ'.trans (min_le_left _ _)
    have h0 : ∀ x, ‖G' x - G₀ x‖ ≤ δ' := fun x => by
      have := hb 0 (Nat.zero_le _) x; rwa [norm_iteratedFDeriv_zero] at this
    have h1 : ∀ x, ‖fderiv ℝ G' x - fderiv ℝ G₀ x‖ ≤ δ' := fun x => by
      have := hb 1 le_rfl x
      rw [norm_iteratedFDeriv_one, fderiv_fun_sub (hG'.smooth.differentiable (by simp) x)
        (hG₀.smooth.differentiable (by simp) x)] at this
      exact this
    refine funext (hamCutoffField_eq_fieldModelBg hG' hR hΞ hΛ (fun x hx => ?_) (fun q hq hH => ?_))
    · have hxb : x ∈ closedBall (0 : Ed d) (R + 1) := by
        simpa [mem_closedBall, dist_zero_right] using hx.le
      have e1 : ‖G₀ x‖ ≤ max (max C₁ C₂) 0 :=
        (hC₁ x hxb).trans ((le_max_left _ _).trans (le_max_left _ _))
      have e2 : ‖fderiv ℝ G₀ x‖ ≤ max (max C₁ C₂) 0 :=
        (hC₂ x hxb).trans ((le_max_right _ _).trans (le_max_left _ _))
      constructor
      · have := norm_le_norm_add_norm_sub' (G' x) (G₀ x)
        have hΛd : Λ = max (max C₁ C₂) 0 + 1 := rfl
        linarith [h0 x]
      · have := norm_le_norm_add_norm_sub' (fderiv ℝ G' x) (fderiv ℝ G₀ x)
        have hΛd : Λ = max (max C₁ C₂) 0 + 1 := rfl
        linarith [h1 x]
    · set ξ := q.2
      have hc := hcoer q.1 hq.le ξ
      have hpert : |⟪ξ, (G' q.1 - G₀ q.1) ξ⟫| ≤ δ' * ‖ξ‖ ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have := (G' q.1 - G₀ q.1).le_opNorm ξ
        calc ‖ξ‖ * ‖(G' q.1 - G₀ q.1) ξ‖ ≤ ‖ξ‖ * (‖G' q.1 - G₀ q.1‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left this (norm_nonneg _)
          _ ≤ ‖ξ‖ * (δ' * ‖ξ‖) := by gcongr; exact h0 q.1
          _ = δ' * ‖ξ‖ ^ 2 := by ring
      have hsplit : ⟪ξ, G' q.1 ξ⟫ = ⟪ξ, G₀ q.1 ξ⟫ + ⟪ξ, (G' q.1 - G₀ q.1) ξ⟫ := by
        simp [inner_sub_right]
      have hHq : metricHam G' q = 1 / 2 * ⟪ξ, G' q.1 ξ⟫ := rfl
      have hlow : l / 2 * ‖ξ‖ ^ 2 ≤ ⟪ξ, G' q.1 ξ⟫ := by
        rw [hsplit]
        have := neg_abs_le ⟪ξ, (G' q.1 - G₀ q.1) ξ⟫
        nlinarith [sq_nonneg ‖ξ‖]
      have hsq : ‖ξ‖ ^ 2 ≤ 3 / l := by
        rw [le_div_iff₀ hl]; nlinarith
      by_cases h1 : ‖ξ‖ ≤ 1
      · exact h1.trans (by simp only [Ξ]; linarith [div_pos (by norm_num : (0:ℝ) < 3) hl])
      · push Not at h1
        have : ‖ξ‖ ≤ ‖ξ‖ ^ 2 := by nlinarith
        simp only [Ξ]; linarith
  have hVG := key G hG δ hδ (fun j hj x => hGb j (by omega) x)
  have hV0 := key G₀ hG₀ 0 hδ₀.le (fun j _ x => by
    rw [show (fun y => G₀ y - G₀ y) = (0 : Ed d → Ed d →L[ℝ] Ed d) from funext fun y => by simp,
      iteratedFDeriv_zero]; simp)
  -- jet bounds
  have hLG := contDiff_locG hR hG.smooth
  have hL0 := contDiff_locG hR hG₀.smooth
  have hdiffL : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i
      (fun y => locG hR G y - locG hR G₀ y) x‖ ≤ 2 ^ (k + 1) * (Bχ * δ) := by
    intro i hi x
    rw [locG_sub]
    have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
    refine (norm_iteratedFDeriv_smul_le' ((contDiff_locBump hR).of_le hi')
      ((hG.smooth.sub hG₀.smooth).of_le hi') x (fun j hj => hBχ j (by omega) x)
      (fun j hj => hGb j (by omega) x)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
  have hLGb : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i (locG hR G) x‖ ≤
      BL + 2 ^ (k + 1) * (Bχ * 1) := by
    intro i hi x
    have hsum : locG hR G = locG hR G₀ + fun y => locG hR G y - locG hR G₀ y := by
      funext y; simp
    have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
    rw [hsum, iteratedFDeriv_add_apply (hL0.of_le hi').contDiffAt
      ((hLG.sub hL0).of_le hi').contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add (hBL i hi x) ((hdiffL i hi x).trans ?_))
    gcongr
  have hL0b' : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i (locG hR G₀) x‖ ≤
      BL + 2 ^ (k + 1) * (Bχ * 1) := fun i hi x =>
    (hBL i hi x).trans (le_add_of_nonneg_right (by positivity))
  have hjetb : ∀ L : Ed d → Ed d →L[ℝ] Ed d, ContDiff ℝ (⊤ : ℕ∞) L →
      (∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i L x‖ ≤ BL + 2 ^ (k + 1) * (Bχ * 1)) →
      ∀ i, 1 ≤ i → i ≤ k → ∀ q, ‖iteratedFDeriv ℝ i (fieldIn L) q‖ ≤ Bc := by
    intro L hL hb i hi1 hi q
    refine (norm_iteratedFDeriv_fieldIn_le' hL hi1 q).trans ?_
    refine max_le ((le_max_left _ _).trans (le_max_right _ _)) (max_le ?_ ?_)
    · exact (hb i (by omega) q.1).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hb (i + 1) (by omega) q.1).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hjet : ∀ {L : Ed d → Ed d →L[ℝ] Ed d}, ContDiff ℝ (⊤ : ℕ∞) L →
      ContDiff ℝ k (fieldIn L) := fun hL =>
    (contDiff_id.prodMk ((hL.comp contDiff_fst).prodMk
      ((hL.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp contDiff_fst))).of_le
        (by exact_mod_cast le_top)
  have hdiff : ∀ i ≤ k, ∀ q, ‖iteratedFDeriv ℝ i
      (fun q => F (fieldIn (locG hR G) q) - F (fieldIn (locG hR G₀) q)) q‖ ≤
        C * (2 ^ (k + 1) * (Bχ * δ)) :=
    hC F (fieldIn (locG hR G)) (fieldIn (locG hR G₀)) _
      ((contDiff_fieldModelBg hR hΞ hΛ).of_le (by exact_mod_cast le_top)) (hjet hLG) (hjet hL0)
      (fun j hj1 hj y => (hBF j hj y).trans (le_max_left _ _))
      (hjetb _ hLG hLGb) (hjetb _ hL0 hL0b')
      (fun i hi q => (norm_iteratedFDeriv_fieldIn_sub_le' hLG hL0 i q).trans
        (max_le (hdiffL i (by omega) q.1) (hdiffL (i + 1) (by omega) q.1)))
  have hdiff' : ∀ j ≤ k, ∀ q, ‖iteratedFDeriv ℝ j
      (fun q => cutField G hR q - cutField G₀ hR q) q‖ ≤ C' * δ := by
    intro j hj q
    rw [hVG, hV0]
    exact (hdiff j hj q).trans_eq (by simp only [C']; ring)
  refine ⟨hdiff', fun j hj q => ?_⟩
  have hsum : cutField G hR = cutField G₀ hR +
      fun q => cutField G hR q - cutField G₀ hR q := by
    funext q; simp
  have c0 : ContDiff ℝ (⊤ : ℕ∞) (cutField G₀ hR) := contDiff_cutField hG₀ hR
  have cG : ContDiff ℝ (⊤ : ℕ∞) (cutField G hR) := contDiff_cutField hG hR
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  rw [hsum, iteratedFDeriv_add_apply (c0.of_le hj').contDiffAt ((cG.sub c0).of_le hj').contDiffAt]
  refine (norm_add_le _ _).trans (add_le_add (hB0 j hj q) ((hdiff' j hj q).trans ?_))
  exact mul_le_mul_of_nonneg_left hδ hC'0

end

end MathlibExt.Analysis.Scattering.MetricFieldDifferenceBg
