# Multiscale Vehicle Dynamics, Aeroelastic Porpoising, and Hodge-KYP Passivity (Version 2.7, `v2.7-F1_Final`) — Lean 4.36.0 Archive

- **Preprint DOI (Live, 2026-12-28):** https://doi.org/10.5281/zenodo.25660884 (`v2.7-F1_Final`, seal `SEAL_REG_TMD13_PILLAR_IX_F1_MULTIPHYSICS_8A8E4F39B5A7`, token `tmd13-ivc:0d48b4f9ff709da1c8a50317f15b70c181e330b478e2ccc3397f2b4ecc328edd`, manifest SHA-256 `a1d52142bffb66118fd4f870eb81c3a600e852637a60361ea1399a3d505ee815`, artifact SHA-256 `5d0da090de345ae7d8d143c4ddbca9ad4486ab7ec427340186440825aa313483`)
- **Software DOI (Live, 2026-12-28):** https://doi.org/10.5281/zenodo.25715576 (`v2.7.0`) | **Lean DOI:** PENDING (assigned upon Zenodo deposit of this archive) | **TMD-Hash v13.0 Spec:** https://doi.org/10.5281/zenodo.25446698 (preprint-only)
- **Frozen Core Kernel Audit:** 128/128 `KERNEL_ONLY` in `PillarIX.*` (85 none, 2 `propext`, 0 `Quot.sound`, 41 `propext`+`Quot.sound`; 0 disallowed; 0 warnings); replayed via `lake env leanchecker PillarIX`.
- **`PillarIX.lean` SHA-256:** `2263789ce39eddcb4c1e73e3ba516ce736da936d89e147cdbbb63a743910cb4c` (frozen to match live Preprint `25660884`)
- **Standalone Addendum (`PillarIXExt.lean`):** 32/32 `KERNEL_ONLY` (2 none, 1 `propext`, 0 `Quot.sound`, 29 `propext`+`Quot.sound`; 0 disallowed; 0 warnings; SHA-256 `b697f2f72958c0c8f9d0775c6a3a30fbc6a98617793f3b3c72184a6bb02f3ce9`); replayed via `lake env leanchecker --fresh PillarIXExt`.
- **Combined Verified Total:** 160/160 `KERNEL_ONLY` (128 core `PillarIX.*` + 32 standalone `PillarIXExt`; 87 none, 3 `propext`, 0 `Quot.sound`, 70 `propext`+`Quot.sound`; Lean Foundry 34 live archives / 2,320 core / 2,456 total -> 35 archives / 2,448 core / 2,616 total upon Zenodo deposit).
- **Registry Seal File:** `pillar-ix-v2.7-registry-seal.json` (SHA-256 `517eb699613b08c4802bad716037a547c47ae3330c712e538eaa1d1e980581bd`)
- **Audit Executable:** `PillarIXAudit.lean` (SHA-256 `e940806c1a56bfc7868de155d4b458c9b8317237369edc020f058bd24ab1d450`; outputs `generated/lean-audit.json`)
- **Disjointness:** Core uses `PillarIX.{BurdetFerrandizSlip, DiracLasryTerramech, CayleySO3Morse, HopfAndHodgePH, StieltjesThermal, YawBraidArena, AkkalkotQssSlowFiber, DarbouxPitWallCorpus}.pillar_ix_t{1..8}_*`; standalone addendum uses `PillarIXExt.pillar_ix_ext_g{1..4}_*` (0 overlap with core or sibling archives).
- **Supersedes:** Pillar IX v1.0 (`10.5281/zenodo.23467501` / SW `10.5281/zenodo.23468952`), Drafts v2.1-v2.6. Software DOI `10.5281/zenodo.25715576` belongs exclusively to Pillar IX `v2.7-F1_Final`.
- **License:** CC-BY-4.0 | **Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib).

## What Is Not Proven in Lean (`LEAN-SCOPE-01`)

This archive verifies **exact finite-algebraic, cleared-denominator matrix, integer/rational-bracket, structural-induction, Lyapunov-sign, and universal discrete-inequality obligations** in zero-Mathlib Lean 4.36.0 (`KERNEL_ONLY`: `propext` and `Quot.sound` only; zero `Classical.choice`, zero `native_decide`, zero `sorry`). It does **not** formalize:

- **Continuous ODE/PDE & bifurcation analysis:** Full 5D ground-effect aeroelastic center-manifold reduction, Stuart-Landau supercritical Hopf limit-cycle existence, nonlinear Pacejka shooting, or infinite-dimensional SPDE/Kunita stochastic flows and derivations of decay rates (`lambda_10 = 4.5218 s^-1`).
- **Aerodynamics, atmospheric raytracing & tire channels:** Unsteady Venturi diffuser boundary-layer detachment, convective stall physics, full 3D airflow CFD, rain-film hydrodynamics, or probabilistic race-strategy/undercut simulations.
- **Contact mechanics, terramechanics & viscoelastic operator theory:** Infinite-dimensional Sz.-Nagy-Foias contraction dilations, Stieltjes integral convergence proofs over `C`, continuous Moreau-Yosida/Lasry-Lions resolvent theory over Hilbert spaces, Bekker-Wong/Janosi-Hanamoto soil-failure PDEs, or continuous `SO(3)`/`S^3` hybrid-system invariance.
- **Real/floating-point integration & transcendental functions:** Live 4th-order Ruth-Yoshida or 8th-order Yoshida-Neri trajectories, `Float64`/`Float32` rounding, `D106` double-double runtime traces, 480-point Fourier quadrature, or analytic proofs of `log10`, `exp`, `sqrt`, `sin`/`cos`/`tan`, `arctan`, and `pi` (Lean checks pre-scaled integer/rational brackets and cross-multiplied inequalities).
- **Hardware, runtime & browser compliance:** W3C WebGPU WGSL shader compilation (`ParticleState64`), WebGL2 3D Darboux rendering, IEEE-754 subnormal flush-to-zero (FTZ) behavior, WASM SIMD execution timing (`1.28e7 ops/s`), JS mirror throughput (`1.81-1.93e6 ops/s`), zero-GC heap instrumentation, or live WebSocket Pit-Wall networking.
- **Cryptographic & attestation hardness proofs:** Post-quantum hardness of ML-DSA-65 / ML-KEM-768, R1CS IVC soundness proofs, collision resistance of TMD-Hash v13.0, or RFC 8785 JCS seal signature verification.
- **Empirical & physical assumptions:** Experimental accuracy of Formula 1 vehicle parameters (`m`, `I_zz`, `C_L`, `k_susp`, `k_tyre`, `k_aero`), tire thermal/WLF coefficients, Lunar Shackleton St.3 & Mars Jezero regolith parameters, surveyed 17-circuit geometries (incl. Zandvoort banking and Baku altitude), or external directorate runtime telemetry (F1 Lab, AutoSwarms, TriBody, Nath Darsana, Yakthung Herding).

All excluded analytic, probabilistic, runtime, and empirical claims remain in the companion monograph (`PILLAR-IX-F1-MULTIPHYSICS-v2.7-F1_Final.tex`, DOI `10.5281/zenodo.25660884`) and Python verifier (`verify_pillar_ix.py`).

## Formalized Architecture — Frozen Core (128/128 `PillarIX.*`, `KERNEL_ONLY`)

All eight `LEAN-SCOPE-01` namespaces are housed in the single self-contained file `PillarIX.lean` (16 theorems each; aggregate axiom profile: 85 none, 2 `propext`, 0 `Quot.sound`, 41 `propext`+`Quot.sound`):

- **Namespace `t1` (`PillarIX.BurdetFerrandizSlip`):** Canonical `L_c`-regularized slip bounds (`[-1, 1]` nonneg/nonpos same-sign, `[-2, 2]` global `MATH-01` bound), `-2` and `+2` counterexamples, slip symmetry, zero-equal identity, standing-start finiteness, clamped range, non-vanishing `s_reg` & Sundman denominators, inactive bump threshold, `Delta s^4`/`Delta s^8`, `C_4` bracket, and `u_106 = 2^-106` tight bracket (16).
- **Namespace `t2` (`PillarIX.DiracLasryTerramech`):** `det C = 4`, live Dirac norm^2 `722`, universal `3x3` Dirac projector symmetry, trace `2*q^2`, `P*q = 0`, universal worklessness `<F_constr, v_tan> = 0`, diagonal idempotence `P^2 = q^2*P`, `delta_c = 0.0405`, Hermite endpoints & universal `h(s) <= 1` cubic bound, `MATH-02` slope vs resolvent & `L_F = 349,074.07`, live `F_LL(0.02)` bracket, F1/Lunar/Mars drawbar pulls, universal restitution contraction, and all 9 Jacobi eigenvalues in `(0, 1)` (16).
- **Namespace `t3` (`PillarIX.CayleySO3Morse`):** All 6 universal Cayley `SO(3)` orthogonality identities (`N^T*N = (1+||v||^2)^2*I_3`), `det N = 15^3` witness, momentum & diagonal Casimir invariance, exact 4-equilibrium count over all 8 `(+-1)^3` sign tuples, all 4 universal Morse index proofs (`0, 3, 2, 1`), `+16.41`/`+16.43` dec momentum/Casimir gains, and `S^3` `199x` anti-unwinding ratio (16).
- **Namespace `t4` (`PillarIX.HopfAndHodgePH`):** `k_struct = 560`, `k_eff = 1,134.1`, `omega_H in [40.83, 40.84)`, v1.0 baseline `28.70`, `f_porp in (6.499, 6.501) Hz`, Routh-Hurwitz unstable at `c_z = 0` & stable at `c_z = 15 kNs/m` across `tau in [0.012, 0.065] s` plus `18.5 kNs/m` margin, 4-tunnel `v_crit` & P2P ordering, universal `d_0` constant kernel, weighted edge PSD `m*(x_j-x_i)^2 >= 0`, midpoint dissipation inequality, and normalized `Q_KYP` Bareiss `[-3, 8]` (16).
- **Namespace `t5` (`PillarIX.StieltjesThermal`):** Universal diagonal KYP negativity & zero cross-defect, bottleneck LMI `-8.2144e-6` bracket, `-2*D_SZ = -2.108e-3`, `N = 4->24` error/phase/`|W(i*1)|` monotonicity, calibrated vs unpadded checks, `>88x` 4-to-24 gain, thermal stiff pole `26.67 s^-1`, Euler & Gershgorin stability, `0.75` flash heat-partition (`122.65 C`), wear-factor rows, and universal wear monotonicity & `<= 1` bound (16).
- **Namespace `t6` (`PillarIX.YawBraidArena`):** 5-speed sideslip compression (`41.9%`), linear `r_f/v_x` consistency, differential catch margin, universal Lyapunov decay & projection cancellation, `kappa_fast = 0.995488 < 1`, universal Banach contraction step, Gauss linking & separation margins, `1 MiB` / 4-`vec4` ABI / `% 16384` mask, `33.1%`@60fps (`10k`), `66.2%`@120fps / `6.62%`@60fps (`2k`), and `>7x` SIMD target ratio (16).
- **Namespace `t7` (`PillarIX.AkkalkotQssSlowFiber`):** `R_min`/banking margins, SI 2019 ISA exponent `alpha_P = 5.255786` bracket, `rho/rho_0` window, dual pressure ordering, 17-circuit counts (`16*3=48` porpoising / `153`), `v_max` ordering, 1-stop wins, unimodal undercut, 4-corner braking `92.1%`, `36.0%` fuel cut & 30s burns, universal mass-ratio monotonicity, wing delta, `PIX23-03` left BB `69.7%->76.9%` & formal `RR < 0` proof, universal wetness box `[0, 1]`, and universal sector lower bound `T_theo <= T_lap` (16).
- **Namespace `t8` (`PillarIX.DarbouxPitWallCorpus`):** Darboux `w_half/R_min = 0.1375 < 1`, `tan(22.5 deg)` bracket, `eta_v = 0.52`, `2^10 = 1024`, binary-search bound, universal ghost delta `Delta T <= 0 <-> t_p <= t_g`, universal role-partition invariance, monotonic `s_call`, 7/7 seal sums (`820+136=956`), TriBody `249`, Hodge II+IV `172`, Foundry `2,456` -> `35 / 2,448 / 2,616`, `8*16=128`, and Gates `108..114` (`7`) (16).

## Standalone Addendum (32/32 `PillarIXExt`, `KERNEL_ONLY`)

Standalone companion file `PillarIXExt.lean` extends the verification suite without modifying frozen `PillarIX.lean` (4 groups x 8 theorems; aggregate axiom profile: 2 none, 1 `propext`, 0 `Quot.sound`, 29 `propext`+`Quot.sound`):

- **Group `g1` (8):** All 6 universal off-diagonal `3x3` Dirac projector idempotence identities (`(P^2)_ij = q^2*P_ij`, completing full `3x3` `P^2 = q^2*P`), universal Hermite nonnegativity `0 <= h(s)`, and universal Hermite monotonicity `0 <= s_1 <= s_2 <= d => h(s_1) <= h(s_2)`.
- **Group `g2` (8):** All 3 Cayley `2x2` cofactor minors (`vz^2`, `vy^2`, `vx^2`), `det(vv^T + [v]_x) = ||v||^4`, full universal `SO(3)` determinant `det(N(v)) = (1+||v||^2)^3` for all `v in Z^3`, universal `3x3` orthogonal inner-product & Casimir invariance, and `N(-v) = N(v)^T` transpose symmetry.
- **Group `g3` (8):** Full 12-node circular Venturi loop telescoping Stokes closure (`sum(x_{i+1}-x_i) = 0`), 12-edge `d_0` constant kernel, full 12-edge weighted Hodge-star Laplacian PSD (`sum m_i*(x_{i+1}-x_i)^2 >= 0`), positive-weight zero-edge rigidity (`y = x`), exact Hodge residual, `dt`-scaled midpoint dissipation, negative-definite `Q_KYP`, and 8-mode Stieltjes strict positivity.
- **Group `g4` (8):** Non-negative 4-corner axle & left-vs-axle bounds (`PIX23-03`), formal `62%` bias `89.4%` (`RR < 0`) proof, universal ERS `[0, 100]` box invariance, strict fuel burn drop, wing trade transitivity, sector-best unique lower bound, and `128 + 32 = 160` (`35 / 2,448 / 2,616`) milestone.

## Reproduce & Verify

```bash
lake build PillarIX && lake env leanchecker PillarIX
lake build PillarIXExt && lake env leanchecker --fresh PillarIXExt
lake build pillar_ix_audit && lake exe pillar_ix_audit
python3 verify_pillar_ix.py
sha256sum -c SHA256SUMS --quiet && echo OK
```
# PILLAR-IX-F1-MULTIPHYSICS-Lean
