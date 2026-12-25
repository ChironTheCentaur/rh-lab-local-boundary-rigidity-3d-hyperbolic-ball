# Local Boundary & Lens Rigidity of a Small 3D Hyperbolic Ball — Curved Background, Zero Named Hypotheses (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **local boundary rigidity AND local geodesic lens rigidity for a small 3D hyperbolic ball** (adapting Stefanov–Uhlmann 2005 *J. Amer. Math. Soc.* 18, Burago–Ivanov 2013 *Duke Math. J.* 162, and Michel 1981 *Invent. Math.* 65) with **zero remaining auxiliary named hypotheses**:

1. **`local_boundary_rigidity_hyperbolic_ball_3d`** & **`_nonvacuous`** — Local boundary rigidity near the shifted upper-half-space model `g₀ = e^{2μ} δ` of `ℍ³` on `closedBall 0 ρ` (`0 < r < ρ ≤ 1/4`, `2 ≤ R`), with non-trivial shear witness `g ≠ g₀`.
2. **`local_lens_rigidity_hyperbolic_ball_3d`** & **`_nonvacuous`** — Local geodesic lens rigidity (scattering relation + travel times on `‖x‖ = ρ`) in the same curved hyperbolic setting, with non-trivial shear witness `g ≠ g₀`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
