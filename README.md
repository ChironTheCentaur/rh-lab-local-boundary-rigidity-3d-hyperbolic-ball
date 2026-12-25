# Local Boundary Rigidity of a Small 3D Hyperbolic Ball — Curved Background, Zero Named Hypotheses (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **local boundary rigidity for a small 3D hyperbolic ball** (curved negatively curved background, adapting Stefanov–Uhlmann 2005 *J. Amer. Math. Soc.* 18 and Burago–Ivanov 2013 *Duke Math. J.* 162) with **zero remaining auxiliary named hypotheses**:

1. **`local_boundary_rigidity_hyperbolic_ball_3d`** — For `0 < r < ρ ≤ 1/4`, `2 ≤ R`, and the shifted upper-half-space model `g₀ = e^{2μ} δ` of 3D hyperbolic space `ℍ³` (`μ(x) = -log(1 + x₀)` on `{x₀ ≥ -1/2}`), there exists `δ > 0` such that any smooth symmetric metric `g` on `ℝ³` agreeing with `g₀` outside `closedBall 0 r`, `C¹⁸`-within `δ` of `g₀⁻¹`, and sharing the boundary distance function of `g₀` on `∂(ball 0 ρ)` is isometric to `g₀` via a smooth diffeomorphism `Φ : ℝ³ ≃ₜ ℝ³` equal to the identity outside `closedBall 0 r`.
2. **`local_boundary_rigidity_hyperbolic_ball_3d_nonvacuous`** — Genuine non-trivial shear witness (`∃ x, g x ≠ g₀ x`) at the theorem's own `δ > 0`, meeting all hypotheses and producing the boundary-fixing isometry `Φ`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
