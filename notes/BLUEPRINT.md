# GPFilament blueprint (dependency map)

The two public statements are in [GPChallenge.lean](../GPChallenge.lean), which compiles with Lean 4.37.0 and Mathlib v4.37.0; the proofs there are placeholders. [GPSolution.lean](../GPSolution.lean) proves both from the library. All 105 nodes below are proved. The graph includes the analytic results cited by the paper, which are proved here or imported from verified code.

- [Paper v1](https://arxiv.org/abs/2609.13078v1) by del Pino, Juneman, Musso and Wei. The index gives the starting line of each numbered statement in `filament_dynamics_final.tex` from the [v1 source](https://arxiv.org/src/2609.13078v1).
- [Informal statements](informal-statements.tex). A and B are public. I–III are internal.
- [GLSolvability model](https://github.com/rjuneman/GLSolvability/blob/26bd99d58daeebddb83572b0abe09775420107ae/notes/BLUEPRINT.md) and [statement file](https://github.com/rjuneman/GLSolvability/blob/26bd99d58daeebddb83572b0abe09775420107ae/Challenge.lean). Identifiers prefixed by GL refer to that blueprint only.

## 1. Reading the map

`Uses` gives the mathematical prerequisites of a statement and its proof together, and in A10 also the companion result A11 on the variations of the initial curve, which the proofs for one initial curve do not need. Read a numbered node with the full hypotheses, norms and quantifiers of the cited result. Its short statement identifies the role and principal bound. For Lemma 6.2 read A2 and A3 jointly. The files group related declarations. Mathlib entries are the starting points of the search in the library. Risk is the difficulty expected before the proof. This blueprint uses the paper's notation K and V for what the note calls J and Ũ.

| Note | Paper | Node | Proposed interface |
|---|---|---|---|
| A | Theorem 1 | F9 | Public existence and joint limits |
| B | Introduction and end of §9 | F10 | Refined motion of the zero curve in A |
| I | Theorem 2 | C12 | Corrected curve in the fixed gauge |
| II | Theorem 3 | A10 | Finite approximation with construction witnesses |
| III | Theorem 4 and Lemma 8.12 | L18 | Uniform inverse estimate along those witnesses |

Run `python3 scripts/check_blueprint.py` from the project root. It checks identifiers, dependencies, coverage, reachability and proposed file imports. The order below is thematic. The checker prints a possible proof order.

## 2. Design decisions

1. Use the two declarations in `GPChallenge` as the public specification. Both results assume an admissible flow, a uniform tube radius ρ₀ for it and a degree-one profile w, with an additional natural number q in B. The proofs do not have to show that ρ₀ and w exist, but G2 and GLSolvability show that they do, so neither theorem is vacuous.
2. Use periodic lifts and real Fréchet derivatives. Parametrise curves with constant speed by s ∈ 𝕋_L, differentiate at fixed s, and record the length separately. Track the tangential mean even though the final image forgets it. Keep the core moment constant distinct from the evolution coefficient ε²Λ. A theorem on a family with parameters in a set K assumes that K is convex and has unique derivatives: on a disconnected set, smoothness within K does not bound differences.
3. Treat the actual construction as data shared by A10, L4–L18 and F2–F8. Package the finite trace of stages and recover its estimates by induction. Separate existential choices for the residual and linear theorems could give different backgrounds.
4. Keep initial family variations through order two for the differentiated centring and Jacobi identities. Separate the material derivative from differentiation at fixed Cartesian position.
5. Choose C_lin using the finite low-order estimates before choosing M. Set C₀=C_lin+1, fix m≥7, and then take M≥ceil(8m+2mC₀T+4). Thresholds may shrink after these choices. F10 proves the joint conclusion for prescribed q. Derive F9 by projection at q=1.
6. Distinguish a smooth solution from an energy-class mild solution. Establish the time integral bound before the time supremum estimate. Smooth approximation works in L¹ time. Use the same fixed-ε solution when proving persistence of higher regularity.

#### How the two public statements fit together

| Lean declaration or predicate | Proof nodes | Mathematical meaning |
|---|---|---|
| `IsAdmissibleFlow`, `IsUniformTubeRadius`, `IsOrientedNormalFrame` | D1, G1–G3 | Period L for both the reference curve and the true zeros. The radius is given, and the frame is constructed. |
| `IsVortexProfile`, `vortex`, `IsFiniteEnergySolution` | D2–D3, F4–F5 | The profile is given. Construct a smooth finite-energy solution. |
| `HasFilament` | F5–F8 | The whole of A, including winding, both uniform limits and the two-sided Hausdorff estimate. |
| `SolvesRefinedLaw` | P5, C12, F11 | Constant speed, mean-zero tangential gauge, initial position and the full normal evolution. |
| Last part of `vortex_filament_refined` | F11–F12 | Fixed δ, the exact first centre, and a uniform bound in the periodic Sobolev norm for the true graph. |
| `vortex_filament_refined` | F10 | For each q choose one family `F`, with constants C and ε₀, satisfying `HasFilament` and the refined motion law. |
| `vortex_filament` | F9 | Forget the refined clause in the proved implementation of B. |

In the implementation prove F10 first. Its proof must not invoke an independent existential solution from F9. The exact solution and first centre come from the same construction. The parameter of the zero graph is inherited from the terminal approximation. Reparametrising the zero graph independently by arclength could change the claimed norm. The radius δ in the core moment is fixed before ε varies.

## 3. Reuse of GLSolvability

| Existing material | GP entry | Point to observe |
|---|---|---|
| Profile, vortex, `linearizedOp` | D3 | Identify the basis, real pairing, origin extension and radial slope. |
| `SatisfiesOrthogonality`, GL F7 | I2, M2 | Restrict to the real moment on the matching disc. Zero extension across the boundary can lose local Hölder regularity. |
| GL Z1–Z7, T7 and H6 | M1–M3 | Check the corrected Green signs, endpoint bases, k=2 behaviour and both parity types. |
| Assembly and high modes | M4, I3, I4 | A bound for a fixed mode may depend on k. Uniform differentiated estimates and a linear choice of inverse need proof. |
| Whole-plane Theorems A and B | I3, I4 | Their existential conclusions alone do not prescribe exterior branches, polynomial weights or differentiated parameter dependence. |
| Energy form in GP §8 | M5 | Supply the del Pino–Felmer–Kowalczyk form theorem cited there. The inhomogeneous GL estimates do not identify the energy kernel. |

## 4. Paper index

| Result | Source line | Nodes |
|---|---:|---|
| Theorem 1 · Vortex filament conjecture | 224 | F9 |
| Lemma 3.1 · Solid-angle phase | 892 | P1 |
| Lemma 3.2 · Local Biot--Savart expansion | 1063 | P2 |
| Lemma 3.3 · Local expansion of the time derivative of the phase | 1129 | P3 |
| Lemma 3.4 · Uniform remainder in the translation projection | 1320 | P4 |
| Theorem 2 · Existence on the prescribed interval | 1802 | C12 |
| Lemma 4.1 · Flat remainder multiplier | 2209 | C2 |
| Lemma 4.2 · A tame periodic normal trivialisation | 2332 | C3 |
| Lemma 4.3 · Full first variation of the finite part | 2439 | C4 |
| Lemma 4.4 · Bounded remainder kernels | 2546 | C5 |
| Proposition 4.5 · The curvature-dependent logarithmic term | 2738 | C6 |
| Proposition 4.6 · Tame field bounds and logarithmic quadratic estimate | 3086 | C7 |
| Lemma 4.7 · The linear equation at an arbitrary background | 3381 | C8 |
| Proposition 4.8 · Tame inverse for the linearised curve equation | 3557 | C10 |
| Corollary 4.9 · Forced tame solution families | 4014 | C13 |
| Lemma 4.10 · Vector-area conservation | 4080 | C14 |
| Lemma 5.1 · A periodic frame and a real relative phase | 4226 | I1 |
| Lemma 5.2 · Orthogonality after core regularisation | 4499 | I2 |
| Lemma 5.3 · Planar inverse up to a matching radius | 4621 | I3 |
| Lemma 5.4 · Far-field cancellation | 5620 | I6 |
| Lemma 5.5 · A three-dimensional outer wave estimate | 5671 | W3 |
| Proposition 5.6 · First global improvement | 5780 | I7 |
| Theorem 3 · Approximation to arbitrary order | 5981 | A10 |
| Lemma 6.1 · Planar inversion with polynomial growth | 6209 | I4 |
| Lemma 6.2 · Elliptic batch | 6373 | A2, A3 |
| Lemma 6.3 · Transfer of an elliptic batch to the outer source | 6708 | A5 |
| Lemma 6.4 · One improvement cycle | 6860 | A7, A11 |
| Lemma 7.1 · Residual after a coupled outer correction | 7454 | W1 |
| Lemma 7.2 · Weighted spherical means | 7561 | W2 |
| Lemma 7.3 · Pointwise three-dimensional wave estimate | 7579 | W4 |
| Lemma 7.4 · Square-root energy growth | 7639 | W5 |
| Lemma 7.5 · Unweighted energy | 7681 | W6 |
| Proposition 7.6 · Mixed outer wave estimate | 7719 | W7 |
| Lemma 7.7 · Wave estimate with a dipole source | 7776 | W8 |
| Theorem 4 · Rescaled linear estimate about the constructed filament | 7897 | L18 |
| Lemma 8.1 · Fixed-core coercivity | 7989 | L1 |
| Lemma 8.2 · Uniform disc comparison | 8052 | L2 |
| Lemma 8.3 · Radial form bound | 8080 | L3 |
| Lemma 8.4 · Residual reserve | 8526 | L5 |
| Lemma 8.5 · Amplitude derivatives | 8623 | L6 |
| Lemma 8.6 · Regional continuity and fixed-core coercivity | 8883 | L7 |
| Lemma 8.7 · Coefficient and paired Jacobi estimates | 9478 | L10 |
| Lemma 8.8 · Connection and its derivative | 9804 | L11 |
| Lemma 8.9 · Translation blocks | 9875 | L12 |
| Lemma 8.10 · Longitudinal kernels and measurements | 10011 | L13 |
| Lemma 8.11 · Symplectic coefficient energy | 10288 | L14 |
| Lemma 8.12 · Uniform linear growth constant | 10543 | L17 |
| Corollary 9.1 · Higher-order linear estimate | 10756 | F1 |
| Proposition 9.2 · Exact solution in the rescaled variables | 10890 | F4 |

## 5. Definitions

### D1 — Curves and the refined law
- **Lean:** `GPFilament.IsAdmissibleFlow` · `GPFilament/Basic/Flow.lean`
- **Source:** Note §§1–3
- **Statement:** The definitions about curves, copied from `GPChallenge.lean`: `IsEmbeddedFamily`, `IsAdmissibleFlow`, `IsUniformTubeRadius`, `IsOrientedNormalFrame`, `IsConstantSpeedFamily`, and those from `speed` to `SolvesRefinedLaw`.
- **Uses:** none
- **Mathlib:** EuclideanSpace, ContDiffOn, fderivWithin, Filter.Tendsto, MeasureTheory.MemLp.
- **Proof sketch:** Relate injectivity on [0, L) to injectivity on 𝕋_L. Show that each curve γ(·, t) is smooth, with derivatives continuous in t up to the endpoints of I.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** low

### D2 — Gross–Pitaevskii equation
- **Lean:** `GPFilament.gpResidual` · `GPFilament/Basic/Equation.lean`
- **Source:** Note §1
- **Statement:** The definitions `IsFiniteEnergySolution` and `phaseGradient`, copied from `GPChallenge.lean`. Define also the residual S_ε(u) of note §4, and show that u solves the equation exactly when S_ε(u) = 0.
- **Uses:** none
- **Mathlib:** EuclideanSpace, ContDiffOn, fderivWithin, Filter.Tendsto, MeasureTheory.MemLp.
- **Proof sketch:** Use Mathlib's Laplacian. Show that P(u) = ∇θ where u = |u|e^{iθ} is nonzero on an open set.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** low

### D3 — Profile and vortex
- **Lean:** `GPFilament.profile_bridge` · `GPFilament/Basic/Profile.lean`
- **Source:** Note §1
- **Statement:** The definitions `IsVortexProfile` and `vortex`, copied from `GPChallenge.lean`. They are the same as in GLSolvability, so its results can be used. Obtain smoothness of W, w′(0) > 0 and differentiated radial asymptotics.
- **Uses:** none
- **Mathlib:** EuclideanSpace, ContDiffOn, fderivWithin, Filter.Tendsto, MeasureTheory.MemLp.
- **Proof sketch:** Pass between the two copies by unfolding the definitions. Derive missing high derivatives by differentiating the radial ODE away from zero. Check the extension at zero separately.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### D4 — Conclusions of Theorem 1
- **Lean:** `GPFilament.HasFilament` · `GPFilament/Basic/Limits.lean`
- **Source:** Note §2
- **Statement:** The definitions `biotSavart`, `HasDegreeOneZero`, `FilamentFamily` (with `normalSlice` and `coreError`) and `HasFilament`, copied from `GPChallenge.lean`.
- **Uses:** D1, D2, D3
- **Mathlib:** EuclideanSpace, ContDiffOn, fderivWithin, Filter.Tendsto, MeasureTheory.MemLp.
- **Proof sketch:** Restate the limits in `HasFilament` as uniform convergence. Show that the change in argument doesn't depend on the choice of α.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med


## 6. Analytic infrastructure

### S1 — Sobolev scale
- **Lean:** `GPFilament.sobolev_scale` · `GPFilament/Analysis/Sobolev.lean`
- **Source:** §§4, 6, 8
- **Statement:** On the circle and on ℝ³, the class of smooth functions with all derivatives in L², with the norms of H^m, also on time slabs. On ℝ³: H² embeds in the bounded functions, the class on a slab is complete, and functions with compact support are dense.
- **Uses:** none
- **Mathlib:** Leibniz formula, dominated convergence, uniform convergence of derivatives.
- **Proof sketch:** The completed space H¹ is needed only for the rough forcings of L18; there use Mathlib’s `BesselPotentialSpace`.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### S2 — Tame products
- **Lean:** `GPFilament.tame_products` · `GPFilament/Analysis/Calculus.lean`
- **Source:** §§4–9
- **Statement:** On ℝ³ in the class of S1: H^m is an algebra for m ≥ 3; for m ≥ 5 products are bounded with one factor in H^{m−1}; smooth functions with bounded derivatives act on H^m; the same closure properties on slabs. On the circle: tame products and compositions.
- **Uses:** S1
- **Mathlib:** Lp completeness, Fourier transform, Bochner integration, continuous linear maps.
- **Proof sketch:** Leibniz formula; put the factor with fewer derivatives in the sup norm by the embedding of H². Compositions and changes of charts on ℝ³ are proved in the nodes that use them.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### S3 — Smoothing scale
- **Lean:** `GPFilament.smoothing_scale` · `GPFilament/Analysis/Smoothing.lean`
- **Source:** §4
- **Statement:** For every finite order G build smoothing operators on the precise space-time scales of §4, with the gain and approximation bounds between even grades that differ by at most G.
- **Uses:** S1
- **Mathlib:** Lp completeness, Fourier transform, Bochner integration, continuous linear maps.
- **Proof sketch:** Use a Fourier cutoff in space. In time average forwards near 0 and backwards near T with a kernel in C_c^∞(0,1) whose moments of orders 1 to G vanish, so that no extension is needed.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### S4 — Free schrodinger
- **Lean:** `GPFilament.schrodinger_evolution` · `GPFilament/Analysis/Evolution.lean`
- **Source:** §§8–9
- **Statement:** For c > 0 and smooth coefficients a, b with bounded derivatives, icΦ_t + ΔΦ + aΦ + bΦ̄ = F with a given initial value has a unique solution in the smooth class of S1 on [0, T]. For a = b = 0, ‖Φ(t)‖_{H^m} ≤ C_m(‖Φ(0)‖_{H^m} + c⁻¹∫‖F‖_{H^m}).
- **Uses:** S1, S2
- **Mathlib:** Lp completeness, Fourier transform, Bochner integration, continuous linear maps.
- **Proof sketch:** For a = b = 0 and compact support an explicit Fourier integral; the energy estimate and completeness remove the support. Then iterate Duhamel; the differences are bounded by K(Ct)ⁿ/n! in every norm.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### S5 — Tame estimates for maps that commute with translations
- **Lean:** `GPFilament.equivariant_tame` · `GPFilament/Analysis/Equivariant.lean`
- **Source:** §4 (the tame bounds of Lemmas 4.2, 4.4, 4.7 and Proposition 4.6)
- **Statement:** A smooth map of C⁰ on the circle that commutes with translations is tame on the path spaces, together with each of its derivatives, on every compact set of base points: one factor in 𝔛^{m+2}, the others in 𝔛².
- **Uses:** S3
- **Mathlib:** Faà di Bruno formula, Arzelà–Ascoli theorem, Fréchet derivatives in spaces of continuous functions.
- **Proof sketch:** Derivatives in s and t of the image are derivatives of the map along the curve of translates. Bound them by Faà di Bruno and interpolation, with weight two for t. For derivatives of the map use homogeneity.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### S6 — Mild solutions with rough forcings
- **Lean:** `GPFilament.rough_forcing` · `GPFilament/Analysis/RoughForcing.lean`
- **Source:** Theorem 4 (last part of the proof)
- **Statement:** At fixed ε, let smooth solutions of the linear equation with zero initial value obey ‖Φ(t)‖_{H¹} ≤ A∫₀ᵗe^{K(t−s)}‖F(s)‖_{H¹}ds. Then for every F in L¹(0,T;H¹) there is a unique mild solution in C([0,T];H¹), with the same estimate up to a factor 2π from the norm of H¹. For F bounded by B it is at most 2πATe^{KT}B.
- **Uses:** S1, S4
- **Mathlib:** BesselPotentialSpace, Fourier transform on L², Bochner integration, density of simple functions, Gronwall.
- **Proof sketch:** Approximate F in L¹(H¹) by smooth forcings. S4 gives solutions, the estimate for differences makes them Cauchy in C(H¹), and Duhamel's formula passes to the limit in L². Uniqueness by Gronwall in L².
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

## 7. Geometry and topology

### G1 — Periodic frame
- **Lean:** `GPFilament.periodic_frame` · `GPFilament/Geometry/Frames.lean`
- **Source:** §1
- **Statement:** Every family of embedded closed curves, in particular every reference flow, has a smooth oriented periodic frame, including at zero curvature.
- **Uses:** D1
- **Mathlib:** inverse function theorem, compactness, real inner products and determinants.
- **Proof sketch:** Solve normal parallel transport from a time-dependent initial basis. Lift the holonomy angle along time and distribute the compensating rotation over one period.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### G2 — Uniform tube
- **Lean:** `GPFilament.uniform_tube` · `GPFilament/Geometry/Tube.lean`
- **Source:** §1
- **Statement:** Obtain a common positive radius with a unique normal foot for every point of the tube, stable under small C² perturbations of the curve.
- **Uses:** D1
- **Mathlib:** inverse function theorem, compactness, real inner products and determinants.
- **Proof sketch:** A nearest point exists and is the foot of a normal. Two feet of the same point are close in 𝕋_L by the chord–arc bound, and on a short parameter interval ⟨x − c, c′⟩ is strictly decreasing.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### G3 — Tube calculus
- **Lean:** `GPFilament.laplacian_tube` · `GPFilament/Geometry/Coordinates.lean`
- **Source:** §3
- **Statement:** Show that the normal coordinates (s, z) are smooth functions of (x, t) in the tube. Compute the metric, volume, Laplacian and fixed-space time derivative in a moving periodic tube.
- **Uses:** G1, G2, D2
- **Mathlib:** inverse function theorem, compactness, real inner products and determinants.
- **Proof sketch:** Differentiate the chart and invert its triangular frame matrix. Keep the angular connection in both horizontal derivatives.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### G4 — Positive local degree
- **Lean:** `GPFilament.positive_local_degree` · `GPFilament/Geometry/Degree.lean`
- **Source:** §9 winding
- **Statement:** A C¹ map from a neighbourhood of zero in the oriented plane vanishing there with positive Jacobian has winding one on all sufficiently small circles.
- **Uses:** D4
- **Mathlib:** inverse function theorem, compactness, real inner products and determinants.
- **Proof sketch:** Use the least expansion of the derivative to construct a nonvanishing straight homotopy. Deform the positive linear map to a rotation and prove homotopy invariance by argument lifting.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### G5 — Integral periods
- **Lean:** `GPFilament.integral_periods` · `GPFilament/Geometry/Periods.lean`
- **Source:** §3 phase input
- **Statement:** The circulation of the half-normalised Biot–Savart field along any disjoint smooth closed loop belongs to 2πℤ.
- **Uses:** D1
- **Mathlib:** inverse function theorem, compactness, real inner products and determinants.
- **Proof sketch:** Use the difference-direction map on the product torus. Compute the pullback of spherical area with the correct orientation and prove the degree integration formula. Fix the meridian sign by the straight-line integral.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high


## 8. Phase and projection

### P1 — Solid-angle phase
- **Lean:** `GPFilament.solid_angle_phase` · `GPFilament/Phase/SolidAngle.lean`
- **Source:** Lemma 3.1
- **Statement:** Off a closed curve there is a smooth unit phase e^{iφ} with φ → 0 at infinity. Its phase gradient is the half-normalised Biot–Savart field, φ is harmonic, and the derivatives in time and in the parameters are the integral (`phasetexact`). The degree one around the curve follows in I1 from P2.
- **Uses:** D4, P2, P3
- **Mathlib:** integration on intervals, dominated convergence, multivariate chain rule.
- **Proof sketch:** The integral of the field along a ray from infinity has a closed form, which is smooth where the ray misses the curve. The forms for two rays differ by the logarithmic derivative of an explicit function without zeros, so e^{iφ} does not depend on the ray. No Seifert surface is used.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### P2 — Local Biot--Savart expansion
- **Lean:** `GPFilament.biot_savart_expansion` · `GPFilament/Phase/Expansion.lean`
- **Source:** Lemma 3.2
- **Statement:** Separate the angular singularity, curvature logarithm, finite part and directional term with the differentiated remainder of Lemma 3.2, for the Biot–Savart integral and uniformly for bounded families of curves with parameters.
- **Uses:** G3, C4
- **Mathlib:** integration on intervals, dominated convergence, multivariate chain rule.
- **Proof sketch:** Split the arclength integral at a fixed distance. Subtract the tangent and quadratic jets before differentiating the near integral. Pair opposite offsets.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### P3 — Local expansion of the time derivative of the phase
- **Lean:** `GPFilament.phase_time_expansion` · `GPFilament/Phase/Expansion.lean`
- **Source:** Lemma 3.3
- **Statement:** Compute the fixed-space phase derivative including the moving angular pole and logarithmic coefficient, for the integral (`phasetexact`) and uniformly for bounded families.
- **Uses:** G3, C4
- **Mathlib:** integration on intervals, dominated convergence, multivariate chain rule.
- **Proof sketch:** Differentiate the surface flux by Stokes. In the near integral isolate the even quadratic numerator and control the odd terms by symmetry.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### P4 — Uniform remainder in the translation projection
- **Lean:** `GPFilament.first_residual` · `GPFilament/Phase/Residual.lean`
- **Source:** Lemma 3.4
- **Statement:** The exact expression of the residual of the first approximation in the tube by the first inner source and explicit terms of higher order, which I7 uses. The general formula for the residual in the tube at the scale ε. The bound of the translation moments in Lemma 3.4 is left out; it is not used later.
- **Uses:** P1, P2, P3, D3
- **Mathlib:** integration on intervals, dominated convergence, multivariate chain rule.
- **Proof sketch:** Compute the operator in the coordinates of the tube, `gpResidual_tube`. Insert the first approximation and use that the phase is harmonic and that its gradient is the Biot–Savart field.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### P5 — Moment velocity
- **Lean:** `GPFilament.moment_velocity` · `GPFilament/Phase/Projection.lean`
- **Source:** §3 end
- **Statement:** For a bounded family of curves of constant speed that move with any velocity X, the two translation moments of the first inner source on the disc of radius R_ε = δ/ε are π w(R_ε)² J times the left side of the curve equation (3.39), up to O(ε|log ε|) with all derivatives in s and in the parameters. The truncated core constant has error O(ε²Λ) from its limit (P6).
- **Uses:** P2, P6
- **Mathlib:** integration on intervals, dominated convergence, multivariate chain rule.
- **Proof sketch:** Insert P2. Evaluate the angular integrals against ∂ⱼW, integrate ww′ to obtain w(R)²/2, and integrate the remainder of P2 against ww′.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### P6 — The core constant
- **Lean:** `GPFilament.coreConstant_limit` · `GPFilament/Basic/CoreConstant.lean`
- **Source:** §3 end
- **Statement:** The integrand of the core constant is integrable on (0, ∞), and 𝔠(R) differs from its limit 𝔠₀ by at most C log R / R². In particular 𝔠_ε is bounded.
- **Uses:** D3
- **Mathlib:** Improper integrals, logarithm bounds.
- **Proof sketch:** Near zero the profile is differentiable and its derivative is bounded. At infinity w′ = O(r⁻³) and 1 − w = O(r⁻²).
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** low

## 9. Uniform inverse theorem

### N1 — Newton step
- **Lean:** `GPFilament.NashMoser.IsTameProblem.step_low` · `GPFilament/NashMoser/Step.lean`
- **Source:** §4 inverse theorem input
- **Statement:** For a map on the chosen scales with uniform smooth tame bounds and two-sided tame derivative inverse, derive one smoothed Newton step with separate low error and high increment estimates.
- **Uses:** none
- **Mathlib:** Taylor formula, summable series, completeness, interpolation inequalities to develop.
- **Proof sketch:** Solve the linear equation at the smoothed point, where the inverse is exact. The new residual is the quadratic Taylor error and the error of smoothing the new point.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### N2 — Newton convergence
- **Lean:** `GPFilament.NashMoser.newton_convergence` · `GPFilament/NashMoser/Iteration.lean`
- **Source:** §4 inverse theorem input
- **Statement:** Exhibit indices and a smoothing sequence giving a uniform positive data radius, summable increments in every fixed norm and residual tending to zero.
- **Uses:** N1
- **Mathlib:** Taylor formula, summable series, completeness, interpolation inequalities to develop.
- **Proof sketch:** Close the low and high recurrences with a rapidly increasing frequency sequence. Bootstrap higher estimates using smooth data. Track exactly which constants fix the initial smallness threshold.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### N3 — Inverse dependence
- **Lean:** `GPFilament.NashMoser.inverse_c2` · `GPFilament/NashMoser/Smooth.lean`
- **Source:** §4 inverse theorem input
- **Statement:** In a ball of grade 2, prove injectivity and the tame difference estimate of Corollary 4.9 (`inverse_dependence`). For data that are C² in a parameter in every grade, such as d + a h₁ + b h₂, prove that the solution is C² in the parameter in every grade, in the operator norm, with the derivatives given by the differentiated equations (`inverse_c2`).
- **Uses:** N2
- **Mathlib:** Taylor formula, summable series, completeness, interpolation inequalities to develop.
- **Proof sketch:** Apply the tame inverse estimate to differences with the integrated Taylor error. Interpolate to absorb the low error. Use the inverse identity for successive derivatives.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high


## 10. Corrected filament

### C1 — Constant speed chart
- **Lean:** `GPFilament.constant_speed_chart` · `GPFilament/Curve/Chart.lean`
- **Source:** §4
- **Statement:** For small normal graph components and any bounded background, the constant-speed constraint has a unique small solution (f₃, λ). It is a smooth map in C⁰ of the jet of the graph and commutes with translations.
- **Uses:** none
- **Mathlib:** Implicit function theorem, contraction principle, spaces of continuous functions, interval integrals.
- **Proof sketch:** Solve the integrated constraint by the implicit function theorem in C⁰; the solution map commutes with translations when the background is an argument, so S5 gives the tame bounds. Integrate the zero-mean part for the tangential velocity.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### C2 — Flat remainder multiplier
- **Lean:** `GPFilament.flat_multiplier` · `GPFilament/Curve/FlatSymbol.lean`
- **Source:** Lemma 4.1
- **Statement:** The flat remainder is self-adjoint with symbol (ξ+𝔞)²ρ(ℓ|ξ+𝔞|/2) and the lattice bounds of Lemma 4.1.
- **Uses:** S1
- **Mathlib:** Interval integrals, Taylor expansion, periodic functions.
- **Proof sketch:** The integrand of the flat remainder is an exact derivative in the offset h. This gives a closed form with D² and translations by ±ℓ/2, and from it the symbol, the symmetry and the order.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### C3 — A tame periodic normal trivialisation
- **Lean:** `GPFilament.tame_frame` · `GPFilament/Curve/Frame.lean`
- **Source:** Lemma 4.2
- **Statement:** An explicit smooth periodic oriented normal frame with constant connection, from a reference field that is nowhere tangent. The frame and its connection are smooth maps in C⁰ of the jet and commute with translations; with S5 this is Lemma 4.2.
- **Uses:** none
- **Mathlib:** Spaces of continuous functions, interval integrals.
- **Proof sketch:** Project the reference frame to the normal plane, then rotate by the mean-zero primitive of the connection minus its mean. The frame is periodic and the holonomy angle is a mean, so no choice of a branch is needed. S5 gives the tame bounds.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### C4 — Full first variation of the finite part
- **Lean:** `GPFilament.finite_part_variation` · `GPFilament/Curve/FinitePart.lean`
- **Source:** Lemma 4.3
- **Statement:** Compute the full derivative of the subtracted kernel, including length variation and differentiation of the normal projection.
- **Uses:** D2
- **Mathlib:** AddCircle, Fourier series, interval integrals and multilinear derivatives.
- **Proof sketch:** Write the finite part with the divided difference Q of the curve: the integrand is (G(h)−G(0))/|h| with G = Q×Q_h/|Q|³. It converges absolutely and can be differentiated under the integral.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### C5 — Bounded remainder kernels
- **Lean:** `GPFilament.OpMatrix.exists_integralOperator` · `GPFilament/Curve/Kernels.lean`
- **Source:** Lemma 4.4
- **Statement:** The operators on Fourier coefficients bounded by a summable convolution sequence form a Banach space and an algebra with tame bounds in every Sobolev norm. Multiplications, integral operators and bounded multipliers belong to it, as bounded linear maps of their coefficients in C⁰. With S5 this is Lemma 4.4.
- **Uses:** C9
- **Mathlib:** lp spaces, Fourier coefficients on AddCircle, Parseval identity.
- **Proof sketch:** Treat the operators as matrices in Fourier space, bounded by a convolution sequence. This class is an algebra with tame bounds in every real Sobolev norm.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### C6 — The curvature-dependent logarithmic term
- **Lean:** `GPFilament.curvature_log` · `GPFilament/Curve/Symbol.lean`
- **Source:** Proposition 4.5
- **Statement:** On the side of Fourier coefficients the linearised normal field is i b_n(ϑ) on y₁+iy₂ and −i b_n(−ϑ) on y₁−iy₂, plus the transport −n_Γ ∂/ℓ, plus the logarithmic term with the matrix J(kkᵀ/2 − 3|k|²I/4), plus a remainder that is a smooth function of six derivatives of the curve in C⁰ with values in the bounded operators of C5.
- **Uses:** C2, C4, C5, G3
- **Mathlib:** AddCircle, Fourier series, interval integrals and multilinear derivatives.
- **Proof sketch:** Compute the cubic chord and quadratic tangent terms jointly. Include the constant-speed lift before collecting the even kernel. Test straight and circular jets.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### C7 — Tame field bounds and logarithmic quadratic estimate
- **Lean:** `GPFilament.field_tame` · `GPFilament/Curve/Field.lean`
- **Source:** Proposition 4.6
- **Statement:** In the graph coordinates (f₁, f₂, mean of f₃) the curve equation has a reduced vector field that is a smooth map in C⁰ of the jets of the graph and the background, commutes with translations, and is uniform in ε. The jets of all small graphs over bounded backgrounds lie in a closed subset of its open domain. With S5 this is the tame estimate of Proposition 4.6 for the reduced field.
- **Uses:** C1, C4
- **Mathlib:** AddCircle, Fourier series, interval integrals and multilinear derivatives.
- **Proof sketch:** Compose the chart C1 and the finite part C4 with superpositions, means and mean-zero primitives. The tangential velocity of the gauge is the constant-speed lift of the normal velocity.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### C8 — The linear equation at an arbitrary background
- **Lean:** `GPFilament.linear_chart_equation` · `GPFilament/Curve/Evolution.lean`
- **Source:** Lemma 4.7
- **Statement:** At an arbitrary path of small graphs the linearised equation becomes, in the frame of the loop and with the mean tangential mode, a system of the form of C9 with Λ = |log ε|. The change of coordinates and the bounded part are smooth functions of the jets in C⁰ with values in the bounded operators, on an open set that has the jets of all these paths in a closed subset.
- **Uses:** C1, C3, C6, C7, C9
- **Mathlib:** AddCircle, Fourier series, interval integrals and multilinear derivatives.
- **Proof sketch:** Differentiate the moving coordinate map as well as the vector field. Retain terms proportional to the background defect.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### C9 — Linear curve energy
- **Lean:** `GPFilament.linear_curve_energy` · `GPFilament/Curve/LinearSystem.lean`
- **Source:** §4 before Prop. 4.8 and its proof
- **Statement:** The linear system of Lemma 4.7 on the side of Fourier coefficients (skew diagonal part, Hermitian transport, a logarithmic term with the factor Λ⁻¹, a bounded matrix) has a unique solution in the rapidly decreasing sequences. The loss is one derivative for every m, the constants do not depend on Λ, and the high norm of the coefficients multiplies only the low norm of the data.
- **Uses:** none
- **Mathlib:** Weighted ℓ² sums, Gronwall inequality, linear ordinary differential equations.
- **Proof sketch:** The exponent m+1−λt/Λ absorbs the logarithmic term, whose constant is the same for every m. Truncate the frequencies, use the uniform estimate, and show that the truncated solutions converge.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### C10 — Tame inverse for the linearised curve equation
- **Lean:** `GPFilament.linear_curve_inverse` · `GPFilament/Curve/Inverse.lean`
- **Source:** Proposition 4.8
- **Statement:** For each small base path the linear initial-value problem has a unique smooth solution for all data, with a fixed finite loss and constants that do not depend on ε. (Smooth dependence is in C13, for two derivatives in a parameter of the data.)
- **Uses:** C1, C8, C9, C15, C17, C18, C19, S3
- **Mathlib:** AddCircle, Fourier series, interval integrals and multilinear derivatives.
- **Proof sketch:** Apply C9 in the coordinates of C8. Take the time derivatives from the equation and absorb all logarithms at once.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### C11 — Uniform nash moser
- **Lean:** `GPFilament.uniform_nash_moser` · `GPFilament/Curve/NashMoser.lean`
- **Source:** §4 proof of Theorem 2
- **Statement:** The curve equation satisfies all hypotheses of the local inverse theorem N3 (graded spaces, two derivatives, inverse, smoothing), with one ball and constants that do not depend on ε. The inverse itself, on a common neighbourhood, is in C13.
- **Uses:** C10, C15, S3, N3
- **Mathlib:** AddCircle, Fourier series, interval integrals and multilinear derivatives.
- **Proof sketch:** Combine C10, C15 and the smoothing S3 on one low ball.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### C12 — Existence on the prescribed interval
- **Lean:** `GPFilament.corrected_curve` · `GPFilament/Curve/Corrected.lean`
- **Source:** Theorem 2
- **Statement:** Prove internal result I on the prescribed interval with the same initial parametrisation: `SolvesRefinedLaw` has a solution for small ε, it is unique, and it is O(1/|log ε|)-close to the prescribed flow in every Sobolev norm with all time derivatives.
- **Uses:** C1, C3, C7, C13, C15, C16, G1, P6
- **Mathlib:** AddCircle, Fourier series, interval integrals and multilinear derivatives.
- **Proof sketch:** The graph residual at zero is O(1/Λ) in each fixed data norm. Apply the uniform local inverse and recover the graph. Use continuation of local uniqueness for competing smooth solutions. The coefficients f₁, f₂, f₃ of the paper, with their equations and bounds, are a second theorem, `corrected_graph`.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### C13 — Forced tame solution families
- **Lean:** `GPFilament.forced_family` · `GPFilament/Curve/Corrected.lean`
- **Source:** Corollary 4.9
- **Statement:** Over a background that solves the binormal flow the residual at the origin is O(1/|log ε|) in every grade. For small forcing and initial data there is a unique solution in a fixed ball, with a tame estimate for differences; data that are C² in a parameter give solutions that are C² in it, in every grade.
- **Uses:** C10, C11, C15, N3
- **Mathlib:** AddCircle, Fourier series, interval integrals and multilinear derivatives.
- **Proof sketch:** Integrate the derivative along a segment in the common data neighbourhood. Record the extra derivative reserve for two variations.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### C14 — Vector-area conservation
- **Lean:** `GPFilament.vector_area_constant` · `GPFilament/Curve/Area.lean`
- **Source:** Lemma 4.10
- **Statement:** The corrected velocity of any loop of constant speed does not change its vector area; so the vector area of a solution of the refined law is constant.
- **Uses:** D1, C4
- **Mathlib:** AddCircle, Fourier series, interval integrals and multilinear derivatives.
- **Proof sketch:** Differentiate the periodic area integral. The tangential part drops out. Symmetrise the truncated double integral and pass to the limit including its boundary terms.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med


### C15 — Tame bounds of the curve map
- **Lean:** `GPFilament.curve_map_tame` · `GPFilament/Curve/CurveMap.lean`
- **Source:** §4 proof of Theorem 2
- **Statement:** On the graded path spaces the map z ↦ (z_t − 𝒢_ε(t, z), z(0)) has two derivatives on a ball in the lowest grade, with tame bounds; ball and constants do not depend on ε. Over a background that solves the binormal flow its value at the origin is O(1/|log ε|) in every grade.
- **Uses:** C7, S3, S5
- **Mathlib:** AddCircle, Arzelà–Ascoli, interval integrals and multilinear derivatives.
- **Proof sketch:** Apply S5 to the reduced field and its first three derivatives, on a compact set of jets inside the closed set of C7, and integrate along segments. For the value at the origin integrate in δ from δ = 0, where the field vanishes.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** medium

### C16 — Uniqueness for paths of small graphs
- **Lean:** `GPFilament.graph_path_unique` · `GPFilament/Curve/Uniqueness.lean`
- **Source:** §4 proof of Theorem 2
- **Statement:** Two smooth paths of small graphs over the same background that solve the curve equation on [0, T] and agree at time zero are equal. The smallness does not depend on T or on ε.
- **Uses:** C7, C8, C9, C18, C19, S5
- **Mathlib:** AddCircle, Fourier series, interval integrals and compactness.
- **Proof sketch:** Restart at the last time of equality. On an interval of length τ the linear estimate C9 holds after stretching time to a fixed length, and gains a factor τ. The difference of the solutions solves the equation linearised at one of them with a quadratic remainder; interpolation with the bounded higher norms absorbs the loss of derivatives, so the difference vanishes for small τ.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** medium

### C17 — Scaled estimates in time for linear systems
- **Lean:** `GPFilament.time_scaled` · `GPFilament/Curve/TimeScaled.lean`
- **Source:** Proposition 4.8, time reconstruction
- **Statement:** A solution of a linear system on the side of Fourier coefficients, of order α ≥ 2 in space, whose coefficients are at most Kμ^{2j+q} in weight 2j+q and whose space norms are at most Aμ^q, has time derivatives at most CAμ^{αj+q}. Matrices keep such bounds, and derivatives of the conjugates with translations give the bounds of the coefficients.
- **Uses:** C5
- **Mathlib:** Iterated derivatives on intervals, ℓ^p spaces, Hölder's inequality.
- **Proof sketch:** Differentiate the equation and use induction on the number of time derivatives; the weights add up exactly. The terms of a series are differentiated by uniform rapid decrease.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** medium

### C18 — Matrices along a path
- **Lean:** `GPFilament.matrix_along_path` · `GPFilament/Curve/PathMatrices.lean`
- **Source:** Lemma 4.7 and Proposition 4.8, bounds of the coefficients
- **Statement:** A smooth map of the jets of C8 with values in the matrices of C5, compatible with translations on a closed set of jets, gives along the path of z a matrix that is smooth in time. The masses of its time derivatives of weight m are at most C(1 + ‖z‖) in the grade m + 10, uniformly in ε and for z in a ball of the lowest grade. A smooth matrix path has one rapidly decreasing majorant for all times.
- **Uses:** C5, C15, C17, S5
- **Mathlib:** Arzelà–Ascoli theorem, iterated derivatives.
- **Proof sketch:** The jets of the paths and their translates lie in one compact subset of the closed set. S5 bounds the translated matrices, and C17 turns translation derivatives into masses.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** low

### C19 — Coefficients of the chart system as maps of the jet
- **Lean:** `GPFilament.chart_coefficients` · `GPFilament/Curve/ChartCoefficients.lean`
- **Source:** Lemma 4.7, coefficients of the exact linear system
- **Statement:** The transport and the logarithmic coefficient of the system of C8, the length and the total connection of the loop are smooth functions of the jets, compatible with translations.
- **Uses:** C1, C3, C5, C7, C8
- **Mathlib:** Calculus in Banach spaces, Fourier coefficients.
- **Proof sketch:** They are multiplications by functions, or numbers, that are composed of the smooth maps of C1, C3 and C7. The proof of C8 contains most of this.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** low

## 11. Planar input from GLSolvability

### M1 — Zero green
- **Lean:** `GPFilament.zero_green` · `GPFilament/Planar/Zero.lean`
- **Source:** GL Z1–Z7
- **Statement:** Mode zero of a solution that is regular at the origin and of at most linear growth. If the source has orders p − 2 and q with p ≥ 0, the phase is a constant plus a part of order p, up to a squared logarithm, and the amplitude has the order q.
- **Uses:** D3
- **Mathlib:** ODE uniqueness, interval integrals, Fourier series, real inner products.
- **Proof sketch:** Integrate the phase twice in divergence form with the coefficient rw². The amplitude solves a scalar massive equation; use the fundamental pair of GL Z5. The homogeneous solutions are excluded at both ends.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### M2 — Translation green
- **Lean:** `GPFilament.translation_green` · `GPFilament/Planar/Translation.lean`
- **Source:** GL T1–T11
- **Statement:** Mode one of such a solution is a multiple of the translation field plus a part of order p in the phase and max(q, p − 2) in the amplitude, up to a logarithm, if p ≥ 1, or if p ≥ 0 and the translation moment of the source vanishes.
- **Uses:** D3
- **Mathlib:** ODE uniqueness, interval integrals, Fourier series, real inner products.
- **Proof sketch:** Use the Green formula of GL with a symplectic basis. The coefficient of the growing algebraic field is an integral from 0; if the moment vanishes, it is an integral from r to ∞.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### M3 — Higher green
- **Lean:** `GPFilament.higher_green` · `GPFilament/Planar/Higher.lean`
- **Source:** GL H1–H8
- **Statement:** For fixed k ≥ 2 such a solution has the order p in the phase and max(q, p − 2) in the amplitude, up to a logarithm, after removal of growthCoeff times the growing algebraic field if k ≤ p. The coefficient is linear in the source.
- **Uses:** D3
- **Mathlib:** ODE uniqueness, interval integrals, Fourier series, real inner products.
- **Proof sketch:** Use the Green formula of GL. The algebraic fields have the orders ±k and ±k − 2 for phase and amplitude at infinity. Split the integral of the growing branch at r = 1. The constant depends on k.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### M4 — Uniform high tail
- **Lean:** `GPFilament.uniform_high_tail` · `GPFilament/Planar/HighTail.lean`
- **Source:** GL F6–F7 and GP §§5–6
- **Statement:** There is K such that the bounds of M3 hold for all k ≥ K and both parities with one constant, without logarithm and without a term to remove; the amplitude may cost one factor k.
- **Uses:** D3
- **Mathlib:** ODE uniqueness, interval integrals, Fourier series, real inner products.
- **Proof sketch:** After a change of sign the system is cooperative. The barriers r(1+r)^(p−1) for the phase and θ r(1+r)^(p−1) + r(1+r)^(q−1) for the amplitude, θ = 1/(1 + w(1)²r²/k), are supersolutions for large k. Compare on [δ, R] and let δ → 0, R → ∞.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### M5 — Planar kernel
- **Lean:** `GPFilament.planar_kernel` · `GPFilament/Planar/Quadratic.lean`
- **Source:** §8 planar inputs
- **Statement:** For each block of mode k ≥ 1 with radial coefficients (α, β) the planar form on a disc is a sum of three squares relative to the translation field (w/r, w′), plus a part that is at least (k − 1)² ∫(α² + β²)/r, plus an explicit boundary term. The squares vanish only on multiples of the translation field.
- **Uses:** D3
- **Mathlib:** ODE uniqueness, interval integrals, Fourier series, real inner products.
- **Proof sketch:** Multiply the mode-one system of the translation field by α²/a and β²/b (Picone). The boundary term at 0 vanishes because w/r and w′ are positive and smooth there. This is the comparison of del Pino–Felmer–Kowalczyk in the coupled form.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high


## 12. Wave equation

### W1 — Residual after a coupled outer correction
- **Lean:** `GPFilament.outer_identity` · `GPFilament/Wave/Cancellation.lean`
- **Source:** Lemma 7.1
- **Statement:** Put τ = √2 t/(εΛ), v = P(U), and let H₁, H₂ be real functions, H₂ smooth. Let a solve −a_ττ + Δa = ∂_τH₂/(√2 ε) + v·∇H₂ − ε⁻²H₁ at the point considered, and put b = ½(H₂ + √2 ε a_τ) and U⁺ = Ue^{ia−b}. Prove the formula for S_ε(U⁺) in Lemma 7.1, with its exact real and imaginary remainders; at the zeros of U in the form without division by U. I7 and A6 supply their own cutoffs in H₁ + iH₂.
- **Uses:** D2
- **Mathlib:** surface integration, Fubini, Plancherel, measure-preserving transformations.
- **Proof sketch:** Expand the exponential product, use the wave equation and the algebraic b relation together. Multiply by U before extending over its zeros.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### W2 — Weighted spherical means
- **Lean:** `GPFilament.spherical_means` · `GPFilament/Wave/Kirchhoff.lean`
- **Source:** Lemma 7.2
- **Statement:** The time integral of r times the spherical mean of ⟨x+rω⟩⁻³ is bounded by C log(2+T)/⟨x⟩.
- **Uses:** none
- **Mathlib:** surface integration, Fubini, Plancherel, measure-preserving transformations.
- **Proof sketch:** Integrate in the polar angle for x nonzero. Split near r=‖x‖ and treat ‖x‖≤1 separately.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### W3 — A three-dimensional outer wave estimate
- **Lean:** `GPFilament.weighted_wave` · `GPFilament/Wave/Outer.lean`
- **Source:** Lemma 5.5
- **Statement:** Let F be smooth on ℝ³ × [0, T] with derivatives through order m at most M(⟨x⟩⁻³ + Σ 1_{S_ν(t)}), where N sets S_ν(t) stay in a fixed ball. Then the derivatives of Kirchhoff’s solution through order m are at most C M log(2 + T)⟨x⟩⁻¹ (Lemma 5.5).
- **Uses:** W4
- **Mathlib:** surface integration, Fubini, Plancherel, measure-preserving transformations.
- **Proof sketch:** The localised parts have cubic decay as well, with a constant that depends on the ball. Apply the estimate of W4, which loses no derivative.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### W4 — Pointwise three-dimensional wave estimate
- **Lean:** `GPFilament.pointwise_wave` · `GPFilament/Wave/Pointwise.lean`
- **Source:** Lemma 7.3
- **Statement:** Let F be smooth on ℝ³ × [0, T] with all derivatives through order m + 2 at most A⟨x⟩⁻³. Then the derivatives of Kirchhoff’s solution through order m are at most C_m log(2 + T) A⟨x⟩⁻¹ (Lemma 7.3). C_m depends on m only.
- **Uses:** W2
- **Mathlib:** surface integration, Fubini, Plancherel, measure-preserving transformations.
- **Proof sketch:** Commute spatial derivatives, recover repeated time derivatives from the equation and track initial traces.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### W5 — Square-root energy growth
- **Lean:** `GPFilament.local_wave_energy` · `GPFilament/Wave/Energy.lean`
- **Source:** Lemma 7.4
- **Statement:** Under the assumptions of W4 with order m + 3, the derivatives of Kirchhoff’s solution of orders 1 to m + 1 are square integrable at each time, with squared norm at most C_m (1 + T) log(2 + T) A² (Lemma 7.4). With T = τ_ε this is the bound of the paper.
- **Uses:** W4
- **Mathlib:** surface integration, Fubini, Plancherel, measure-preserving transformations.
- **Proof sketch:** Integrate the differentiated energy identity against the pointwise bound. The time length enters the squared energy before the square root.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### W6 — Unweighted energy
- **Lean:** `GPFilament.global_wave_energy` · `GPFilament/Wave/Global.lean`
- **Source:** Lemma 7.5
- **Statement:** Let F be smooth on ℝ³ × [0, T] with all derivatives through order m + 3 in L² at each time, with norm at most A. Then the derivatives of Kirchhoff’s solution of orders 1 to m + 1 have L² norm at most C_m(1 + T)A at each time, and those of order k ≤ m − 2 are at most C_m(1 + T)A pointwise (Lemma 7.5).
- **Uses:** W4
- **Mathlib:** surface integration, Fubini, Plancherel, measure-preserving transformations.
- **Proof sketch:** Reduce to sources with compact support by the finite speed of propagation. Integrate the square root of the energy. The pointwise bound follows from the first and second derivatives in L².
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### W7 — Mixed outer wave estimate
- **Lean:** `GPFilament.mixed_wave` · `GPFilament/Wave/Mixed.lean`
- **Source:** Proposition 7.6
- **Statement:** For a source F + G with F as in W5 (bound A) and G as in W6 (bound B), the derivatives of Kirchhoff’s solution of orders 1 to m + 1 have L² norm at most C_m(√(1+T) log(2+T) A + (1+T)B), and those of order k ≤ m − 2 are bounded in the same way (Proposition 7.6). The solution depends smoothly on parameters, and the derivatives in the parameters fall on the source.
- **Uses:** W4, W5, W6
- **Mathlib:** surface integration, Fubini, Plancherel, measure-preserving transformations.
- **Proof sketch:** Linearity of Kirchhoff’s formula and W4–W6. The formula is an integral over a compact set, so parameters are allowed under the integral.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### W8 — Wave estimate with a dipole source
- **Lean:** `GPFilament.dipole_wave` · `GPFilament/Wave/Dipole.lean`
- **Source:** Lemma 7.7
- **Statement:** Let V be the Newtonian potential of a fixed smooth density η with compact support, and |c^{(b)}| ≤ A for b ≤ m + 1. For the source c(t)∂_jV the derivatives of Kirchhoff’s solution of orders 1 to m + 1 have L² norm at most C_m√(1+T)A, and those of order k ≤ m − 2 are bounded in the same way. With W7 this is Lemma 7.7.
- **Uses:** W4, W6, W7
- **Mathlib:** surface integration, Fubini, Plancherel, measure-preserving transformations.
- **Proof sketch:** For Ψ with the source cV and ψ_i = ∂_iΨ, the energy of (ψ₁, ψ₂, ψ₃) has the derivative −c∫ηΨ_t. By Newton’s theorem r times the spherical mean of V is constant for large r, so Ψ_t is bounded on the support of η. Higher derivatives fall on η or use the equation.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high


## 13. Planar inversion and first approximation

### I1 — A periodic frame and a real relative phase
- **Lean:** `GPFilament.relative_phase` · `GPFilament/Inner/RelativePhase.lean`
- **Source:** Lemma 5.1
- **Statement:** After a turn of the periodic frame by the angle −2πns/L, n an integer, the unit phase of P1 in the punctured tube is e^{iθ} e^{iΦ} with a real function Φ, periodic in s and smooth in all parameters. Φ has a limit β at the axis, and Φ − β has the explicit terms (`phasejetfirstimprovement`) with a remainder O(|z|²(1 + |log |z||)) through all derivatives.
- **Uses:** P1, P2, P3, C3, C13
- **Mathlib:** Fourier analysis, termwise differentiation, dominated convergence.
- **Proof sketch:** Integrate the field without its pole along normal rays from the axis; the remaining factor b(s, v) = e^{iβ} is a function on the curve. Lift it over the convex set ℝ × K. The increment over a period is 2πn, constant and bounded; the turn of the frame removes it.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### I2 — Orthogonality after core regularisation
- **Lean:** `GPFilament.firstCorrection_equation` · `GPFilament/Inner/LeadingProfileCorrection.lean`
- **Source:** Lemma 5.2
- **Statement:** For the leading part of the source after core regularisation, linear in the curvature k and the vector b, with a smooth radial cutoff (1 for r ≤ 7R_ε/8, 0 for r ≥ 15R_ε/16): subtract compact dual sources to obtain zero moments. The coefficients are O(‖k‖ R_ε⁻² log^p R_ε). The first correction solves the planar equation with this source for r ≤ 7R_ε/8, with separate bounds for its planar profiles. The terms of the source smaller by a factor ε stay in the residual (I8).
- **Uses:** I3, P5
- **Mathlib:** Fourier analysis, termwise differentiation, dominated convergence.
- **Proof sketch:** Normalise the two moment tests by their real Gram matrix, `solvableSource_orthogonal`. The moments of the leading part vanish on the disc by the curve equation, and the smooth cutoff changes them by O(R_ε⁻²), `leading_moments`. One planar profile for each direction of the curvature gives the correction, `firstCorrection_equation`, with the bounds `firstProfile_bounds`.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### I5 — Mode green
- **Lean:** `GPFilament.mode_green` · `GPFilament/Planar/ModeGreen.lean`
- **Source:** §5 planar inverse and §6.2
- **Statement:** For every p there are finitely many growing fields in the kernel (none if p ≤ 1) and fixed linear functionals of the source such that every solution of low growth has the orders p and max(q, p − 2) with all derivatives through order m, after removal of these fields and of a combination of iW, ∂₁W, ∂₂W. The source has the orders p − 2 and q through order 4m + 20. A source iW·ig(r) has a solution of the same form and order.
- **Uses:** D3, M1, M2, M3, M4
- **Mathlib:** Fourier analysis, termwise differentiation, dominated convergence.
- **Proof sketch:** The operator commutes with rotations, so M1–M4 bound all angular derivatives; sum the absolute values of the Fourier coefficients. Radial derivatives follow by induction from the equations, with the maximum principle for the amplitude.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### I3 — Planar inverse up to a matching radius
- **Lean:** `GPFilament.matching_inverse` · `GPFilament/Inner/Matching.lean`
- **Source:** Lemma 5.3
- **Statement:** Let 𝓛_Wφ = Δφ + (1 − |W|²)φ − 2 Re(W̄φ)W. Let χ be the radial cutoff of I2, with R for R_ε. When the two real translation moments of χh vanish, the normalised linear inverse of I4 for p = 0 solves 𝓛_Wφ = −χh on the plane, so 𝓛_Wφ = −h for r ≤ 7R/8, with φ(0) = 0 and Re ∫_{B₂} φ·conj(iW) = 0. If h satisfies (5.15) and (5.16) through order 4m + 20, then D^jφ is bounded by C C_h ℓ(R)² ℓ(r)^L (1 + r)^(−j) on the whole plane for j ≤ m. The inverse maps smooth families to smooth families and commutes with the derivatives in the parameters. Projection to the mean phase keeps all orders. A source of the orders −3, −1 without mean phase gives a correction of the orders −1, −1 up to logarithms (behind (5.36)).
- **Uses:** I4
- **Mathlib:** Fourier analysis, termwise differentiation, dominated convergence.
- **Proof sketch:** The inverse, its uniqueness and its bounds are those of I4 with p = 0; the bound on the plane excludes the growing branches. For the decay, the equation of the phase has a source of order −3 without mean, and each angular coefficient is compared with r⁻¹(K + log r)^(L+1).
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### I4 — Planar inversion with polynomial growth
- **Lean:** `GPFilament.polynomial_inverse` · `GPFilament/Planar/Inverse.lean`
- **Source:** Lemma 6.1
- **Statement:** For every p there is one linear map 𝒦 on the smooth sources with compact support with 𝓛_W𝒦h = h, 𝒦h(0) = 0 and Re∫_{B₂}𝒦h·conj(iW) = 0. If h has the orders p − 2 and q ≤ p through order 4m + 20, then 𝒦h has the orders p and max(q, p − 2) through order m, up to logarithms; for p = 0 the translation moments must vanish. Radial imaginary sources stay radial and imaginary with their order. 𝒦 maps smooth families to smooth families and commutes with the derivatives in the parameters (Lemma 6.1).
- **Uses:** I5
- **Mathlib:** Fourier analysis, termwise differentiation, dominated convergence.
- **Proof sketch:** Split radial integrals at the observation radius. Subtract growing polynomial branches mode by mode, treat resonances separately and differentiate the fixed map in the family directions.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### I6 — Far-field cancellation
- **Lean:** `GPFilament.far_field` · `GPFilament/Inner/FarField.lean`
- **Source:** Lemma 5.4
- **Statement:** For |x| ≥ 2ϱ, where the ball of radius ϱ contains the curves, the phase is real and equals −½ A·x/|x|³ up to O(|x|⁻³), A the vector area, with all derivatives and uniformly for bounded families. If A is constant along the family, the derivatives in the parameters are O(|x|⁻³); the gradient always is.
- **Uses:** P1, C14
- **Mathlib:** Fourier analysis, termwise differentiation, dominated convergence.
- **Proof sketch:** Taylor-expand the exterior flux, use area conservation (C14) on the leading coefficient and differentiate the remainder.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### I8 — Inner factor for families
- **Lean:** `GPFilament.inner_factor` · `GPFilament/Approximation/InnerFactor.lean`
- **Source:** §§5.1, 6.2
- **Statement:** For a bounded family of curves the field with the regularised phase and the first correction has in the tube the residual −iε|log ε| DW(f) up to terms of the orders ε²(r⁻², 1) in phase and amplitude, with all derivatives in the parameters; f is the difference between the actual normal velocity and that of the corrected law. The field vanishes exactly on the curve.
- **Uses:** I1, I2, F11, P2, P3, P4, A1
- **Mathlib:** calculus of derivatives, Taylor's formula.
- **Proof sketch:** The operator in the tube is `tube_operator`. Insert the exact residual of P4. The jet of I1 and the first correction cancel the order ε; the curve equation enters only through f. The residual with the first correction of I2 is proved (`inner_residual`), for slow and for radiative curves, with the rate of the phase for radiative curves, `phase_rate`. The field vanishes exactly on the curve: `innerFactor_eq_zero` and `inner_factor`.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### I7 — First global improvement
- **Lean:** `GPFilament.first_improvement` · `GPFilament/Inner/FirstApproximation.lean`
- **Source:** Proposition 5.6
- **Statement:** Construct the first global approximation for one initial curve: residual and ε times its gradient O(ε²Λ^C), the norm (5.65) without variations, the exact zero on the curve, the centred expansion, and the bounds of the outer factors and far from the curve in Proposition 5.6. The two weighted variations of the initial curve are A11.
- **Uses:** F11, I8, I3, I6, W1, W3
- **Mathlib:** Fourier analysis, termwise differentiation, dominated convergence.
- **Proof sketch:** `first_improvement`. The proofs of F10 and F9 do not use this node; Theorem 3 does, for k = 1. The field in the tube is I8. The cutoff of the wave source lies where the field is already the phase of the curve, so the source has no phase residual and no estimate on the matching annulus is needed. Estimate the exterior wave using the far cancellation. Preserve the first profile for the slow seed.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high


## 14. Finite iteration

### A1 — Symbols in the tube
- **Lean:** `GPFilament.isSymbol_iff_jets` · `GPFilament/Approximation/CalculusJets.lean`
- **Source:** §6.3
- **Statement:** The classes of functions of the parameters and of the rescaled normal variable in which each normal derivative gains a power of 1 + r (`IsSymbol`, `IsFieldSymbol`), with sums, products, compositions, derivatives and the comparison with mixed derivatives.
- **Uses:** I4
- **Mathlib:** iterated derivatives of products and compositions.
- **Proof sketch:** One norm for all mixed derivatives, taken in the variable y + (1 + r)η at η = 0.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### A2 — Elliptic batch (slow)
- **Lean:** `GPFilament.slow_batch` · `GPFilament/Approximation/Elliptic.lean`
- **Source:** Lemma 6.2
- **Statement:** From the slow hypotheses of Lemma 6.2(a) obtain a centred correction, the sum of all levels, bounded by ε² in phase and amplitude up to powers of G, and the residual powers J−3, J−1 at ε^(J+1). The bound εⁿ⟨r⟩ⁿ⁻² of level n is a step of the proof (`higher_step`).
- **Uses:** A1, I4
- **Mathlib:** natural number recursion, finite sums, asymptotic filters, real powers.
- **Proof sketch:** Induction over the level n; the change of the residual under a correction is one lemma (`profile_update`) for A2 and A3. The compact part of the moments is inverted separately.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### A3 — Elliptic batch (radiative)
- **Lean:** `GPFilament.radiative_batch` · `GPFilament/Approximation/Elliptic.lean`
- **Source:** Lemma 6.2
- **Statement:** From the radiative hypotheses of Lemma 6.2(b), with A ≤ 1, obtain a centred correction, the sum of all levels, bounded by εA in phase and by εA⟨r⟩⁻¹ in amplitude up to powers of G. At ε^(J+1)A the residual powers are J−2 and J−1. Variations are derivatives in the parameters. The bounds of the single levels are steps of the proof.
- **Uses:** A1, I4
- **Mathlib:** natural number recursion, finite sums, asymptotic filters, real powers.
- **Proof sketch:** The same induction as in A2, with one more power of r in the phase. The radial massive source is inverted first. For §8 the correction is recorded in two parts with their own orders, `radiative_batch_split`.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### A4 — Curve increment
- **Lean:** `GPFilament.curve_increment` · `GPFilament/Approximation/MotionFamily.lean`
- **Source:** §6.5
- **Statement:** Solve the curve increment, linearised at the slow curve, with zero initial displacement, for families in parameters and with derivatives in the fast time (`curve_increment`), and bound the difference from the actual velocity (`field_increment`, in `GPFilament/Approximation/Motion.lean`).
- **Uses:** C8, C9, C10, A1
- **Mathlib:** natural number recursion, finite sums, asymptotic filters, real powers.
- **Proof sketch:** `curve_increment` solves the linear equation for each parameter with the inverse of §4 and differentiates the solution in the parameters: the difference of two solution operators is the first one applied to the difference of the coefficients, with a loss of derivatives at each step. The estimate for the linear equation is proved (`linear_curve_spatial`). The difference from the actual velocity is `field_increment`, pointwise in time and for families. Apply the fixed inverse to the moment forcing. Expand the nonlinear velocity about the base and estimate its difference along a chart segment with two variations.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### A5 — Transfer of an elliptic batch to the outer source
- **Lean:** `GPFilament.source_transfer` · `GPFilament/Approximation/Transfer.lean`
- **Source:** Lemma 6.3
- **Statement:** At depth J≥m+8 the slow local and dipole source and H₂ cost ε² up to logs. The radiative tube source costs εA at level m.
- **Uses:** A2, A3, W1
- **Mathlib:** natural number recursion, finite sums, asymptotic filters, real powers.
- **Proof sketch:** The bound for a single symbol is proved (`symbol_transfer`), and so is the whole source in the tube, for slow and for radiative data (`source_transfer`). The slow source outside the tube, with its dipoles, is `slow_exterior_source`, and `slow_exterior_residual` shows that it comes from the residual of the pure phase (`GPFilament/Approximation/SlowSource.lean`). Differentiate the divided residual outside the core cutoff. Budget inverse ε factors on the inner transition and use r comparable to 1/ε on fixed physical annuli.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### A6 — Second stage
- **Lean:** `GPFilament.second_stage` · `GPFilament/Approximation/Seed.lean`
- **Source:** §6 preparation of stage two
- **Statement:** For one initial curve, construct the second stage with phase at most ε⁵ᐟ⁴ and amplitude O(ε²Λ^C), satisfying the incoming core and source bounds. The variations of the initial curve are A11.
- **Uses:** C13, I8, A2, A5, W8
- **Mathlib:** natural number recursion, finite sums, asymptotic filters, real powers.
- **Proof sketch:** Rebuild from the slow part, apply the first elliptic batch and split the dipole. The ε³ᐟ² wave bound absorbs logarithms into ε⁵ᐟ⁴. Evaluate b from H₂ and aτ. The slow part is proved (`seed_curve`): the curve with a slow forcing of size ε that removes the translation moments of the residual, and J slow corrections in its tube, all in the time t. The wave is `seed_wave` (A7). `second_stage` joins them to the first stage of the iteration: the field and its cutoff on the whole space in the time t, the first wave with α = β = 0, and all bounds of `IsStage` in the fast time.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### A7 — One improvement cycle
- **Lean:** `GPFilament.improve_stage` · `GPFilament/Approximation/Cycle.lean`
- **Source:** Lemma 6.4
- **Statement:** From a stage with a wave of size A ≤ ε^(5/4) obtain the next stage, with a wave of size ε^(1/4)A, for one initial curve and with powers of the logarithm. The curve moves by O(A), the inner corrections change by O(εA) in two parts with their own orders, and the total amplitude of the outer waves is O(ε²) up to logarithms. The bounds of the source, εA near the curve and in the dipoles and ε²A in the global part and in H₂, are steps of the proof, and so is the bound ε^(1/2)A of the next wave. The two weighted variations of the initial curve are A11.
- **Uses:** A3, A4, A5, I6, I8, W8
- **Mathlib:** natural number recursion, finite sums, asymptotic filters, real powers.
- **Proof sketch:** The operator in the tube, with the size of its coefficients, is proved (`tube_operator`). The outer factors become symbols in the tube by `pullback_symbol`; the residual in the tube after a new wave is `wave_residual`; the source outside the tube is `far_source`, for functions that are smooth on the whole space; its inputs for the phase of the curve are proved (`loopPhase_increment`, `far_phase`). The residual outside the tube after a step is exactly the one that this source describes (`far_residual`). The gluing of the source and the next wave with its bounds are proved (`next_wave`). The exact motion of the curve under the forcing of a wave, `forced_graph_motion`, and the sizes for the curve, its frame, its speed and their rates, `chart_family`, are proved; the size of the forcing and its change with the curve are proved, `forcing_increment`. The defect of a step and the slow forcing are given in the chart only; the velocity that they add to the curve, with its size and its change with the curve, is proved (`perturbed_graph_motion`, `chart_variation_family`). A cutoff around the moving curve, `tube_cutoff`, and one smooth source on the whole space, `cut_source_smooth`, are proved, and so are the bounds of this source in the tube, `cut_source_tube`, with the change to the fast time, `slab_rescale`. The outer half of one step is proved (`cycle_wave`): after a wave of the size A and a displacement of the curve, the next wave has the size ε^(1/2) A. The first wave is proved too (`seed_wave`). For the tube, the gluing of the field in the tube to the field outside and the cutoff at the core are proved (`tube_field`, `core_cutoff`); the new curve of a step, with the defect that remains, and the velocity of the curve in terms of this defect are proved (`modulation_step`, `chart_velocity`), and so is the change of the defect of the curve equation (`defect_increment`); the change of the residual under an outer factor and a further correction, and the factor A for an increment along a parameter, are proved (`dressed_residual`, `symbol_increment`), and so is the change of the residual when the curve moves (`tube_comparison`); a stage is defined (`IsStageSetting`, `IsStage`), and the step is stated with it; the uniqueness of the relative phase and of the number of turns, which joins two stages, is proved (`relative_phase_unique`). The step itself has three parts. The first, the new curve, is proved (`curve_step`). The second, the tube, is proved too (`tube_step`): the wave is inserted, the curve moves, and a batch of J inner corrections leaves a residual in the tube that is a symbol (`IsFieldSymbol`) of the size ε^(J+1) A, up to powers of the logarithm. The third, the outer region, is proved and gives the whole step (`improve_stage`).
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### A8 — Stage orders
- **Lean:** `GPFilament.stage_orders` · `GPFilament/Approximation/Orders.lean`
- **Source:** §6 completion
- **Statement:** For every number K of steps and every final order m there are orders of all stages such that each step has the derivatives it asks for, and for small ε the constants of all stages are at most one power of the logarithm and every step is admissible.
- **Uses:** A7, A6
- **Mathlib:** natural number recursion, finite sums, asymptotic filters, real powers.
- **Proof sketch:** Recursion backwards from the last stage: the order of a stage is the larger of the next order and of the order that the step to it asks for. The constants are defined by the recursion of the steps. A finite minimum of thresholds absorbs constants and logarithms. The number K for given N and M is chosen in A10.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### A9 — Stage induction
- **Lean:** `GPFilament.stage_induction` · `GPFilament/Approximation/StageInduction.lean`
- **Source:** §6 completion
- **Statement:** For one initial curve, all stages satisfy the inductive bounds with Aₖ=ε^((k+5)/4), where the stage 0 is the second approximation of the paper. The residual of a stage obeys the physical H^N bound. The variations of the initial curve are A11.
- **Uses:** A8
- **Mathlib:** natural number recursion, finite sums, asymptotic filters, real powers.
- **Proof sketch:** Induct using ε¹ᐟ²Λ^C≤ε¹ᐟ⁴. Sum low norms geometrically, count the physical derivative losses, differentiate both amplitude and phase, and use exterior energy for the unbounded region. The parts: `stage_regular`, all derivatives and the finite energy at fixed ε; `stage_induction`, all stages with one constant and the differences of successive stages; `stage_residual`, the field and the residual in the physical norms, also for derivatives in the time.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### A10 — Approximation to arbitrary order
- **Lean:** `GPFilament.arbitrary_approximation` · `GPFilament/Approximation/Approximation.lean`
- **Source:** Theorem 3
- **Statement:** Internal result II. For one initial curve `arbitrary_approximation` gives the terminal approximation with `IsConstruction`, including its finite energy, which is what §9 uses; `approximation_sequence` gives the finite sequence of approximations with the zero on every curve, the centred profiles, the comparison of the curves and the bound of the last residual. Its proof takes the first member from `first_stage`. Difference from the informal statement: the dependence on the initial curve is stated for families of initial curves, each with its own construction (A11), and not for one construction on a neighbourhood.
- **Uses:** A9, A11, I7, I6, C12, L5, L6
- **Mathlib:** natural number recursion, finite sums, asymptotic filters, real powers.
- **Proof sketch:** The part that §§8 and 9 use is `arbitrary_approximation`: for all orders N, M approximations with `IsConstruction`, with a curve within O(ε|log ε|^p) of a solution of the refined law, and with a background that has the bounds of §8; its radius and the constants of these bounds are fixed before N and M. The rest of Theorem 3 for one initial curve is `approximation_sequence` (`GPFilament/Approximation/Sequence.lean`): the finite sequence with the first approximation as its first member, constant-speed curves with the given initial curve, the zero on every curve, the exact zero set of the last stage, and the bounds (6.5)–(6.8) for every stage. The variations of the initial curve are `stage_variations_neighbourhood` (A11), for families of initial curves; F10 and F9 do not use them. The curve of the last stage and the law of the corrected curve are `terminal_curve` and `corrected_chart`, its field is `terminal_field`: the zero on the curve, the centred profile, the modulus and the gradient of the phase. The properties needed in §8 are `IsStaticBackground` and `IsRateBackground`; the velocity field is cut off at a fixed radius, chosen before the comparison radius `d`. Use the centring of every inner correction and nonvanishing exponential. Differentiate the composite zero identity. Apply a small-disc derivative bound and a separate annular modulus bound. Sum curve increments.
- **Status:** proved (28 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### A11 — Variations of the stages with the initial curve
- **Lean:** `GPFilament.stage_variations_neighbourhood` · `GPFilament/Approximation/VariationsNeighbourhood.lean`
- **Source:** Lemma 6.4
- **Statement:** For families of initial curves in a neighbourhood of a size that does not depend on ε, the approximations of Theorem 3 can be chosen smooth in the parameter of the family. With the derivatives in the parameter up to any given finite order, the fields, the centred profiles, the comparison of the curves and the first residual are bounded, and so is the last residual with up to two derivatives along a velocity field with given bounds. The parameter is dilated by ε, so each derivative contains one factor ε against the original parameter; for affine families in a chart of initial curves these are the weights in the estimates of the construction in the paper. Item 48 of `notes/ERRATA_AND_DEVIATIONS.md` says how the terminal bound without a weight follows along one family. The constants use bounds of finitely many derivatives of the initial curves; the higher derivatives of each family must be bounded too, but do not enter. Each family has its own construction. Related estimates of Proposition 5.6 and Lemma 8.4 are in `first_improvement_family` and in the bound of the last residual.
- **Uses:** A9, I7, N3, C13
- **Mathlib:** iterated derivatives within a convex set, chain rule, real powers.
- **Proof sketch:** F10 and F9 do not need this node. The theorem is `stage_variations_neighbourhood`: the bounds in the statement above, for families of initial curves in a neighbourhood whose size does not depend on `ε`, with constants that use bounds of finitely many derivatives of the initial curve. It follows from `stage_variations_uniform` by a diagonal argument; `stage_variations` is the version for curves within `O(ε)` of one curve. Each family has its own construction, while Theorem 3 has one for all initial curves nearby (item 48 of `notes/ERRATA_AND_DEVIATIONS.md`). The proof has five steps. First, families of solutions that are smooth in a parameter of any finite order (`inverse_smooth`, `curve_map_jets`, `forced_family_smooth`), with the joint smoothness in the point, the time and the parameter (`state_family_smooth`, `data_family_smooth`). Second, slow graphs with an initial graph that depends on the parameter (`solve_slow_family`, and `solve_slow_family_pull` for the dilated parameter). Third, the outer wave with a parameter (`next_wave_family`), the moving cutoffs (`moving_cutoffs_family`), the phase far from the curve (`far_phase_family`) and the source there (`far_source_family`). Fourth, one step of the iteration (`tube_step_family`, `improve_stage_family`), the curves of the first stage (`seed_curve_family_scaled`), the first stage itself (`second_stage_family_scaled`) and the first approximation of Proposition 5.6 (`first_improvement_family`), with the records in `Approximation/StageFamily.lean`. Fifth, the step from initial curves to graphs (`initial_graph_family_small`, `corrected_chart_from`), the residual in the physical norms (`stage_residual_family`), the induction over all stages (`stage_induction_family_scaled`), the curves and the profile of the stages (`terminal_stage_family`), the first approximation in the form of the final theorem (`first_stage_family`) and their assembly in `stage_variations_uniform`. The earlier versions `initial_graph_family`, `seed_curve_family`, `second_stage_family` and `stage_induction_family` are for curves within `O(ε)` of one curve. The slow state must vary by `O(ε)` with the parameter (`HasSlowVariation`), because the core has the width `ε`. The lemmas in the tube hold for parameters in a general convex set. The curves are C² in a parameter by C13, and smooth by `forced_family_smooth`. The final theorem dilates the parameter by ε, so that a derivative of order i in the new parameter contains the factor ε^i.
- **Status:** proved (28 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high


## 15. Linear stability

### L1 — Fixed-core coercivity
- **Lean:** `GPFilament.planar_coercivity` · `GPFilament/Linear/Planar.lean`
- **Source:** Lemma 8.1
- **Statement:** On each angular mode k ≥ 1 the form on a disc of radius R ≥ R₀, without the boundary term of the modulus, controls the energy norm of 𝓗_W; for k = 1 up to the square of the fixed-core measurement of the translations. The constants do not depend on R or k. The amplitude in mode zero satisfies (8.11).
- **Uses:** D3, M5
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** For fields that vanish at R the identity of M5 is a sum of squares, which controls the quotients by the translation field; outside a fixed disc the phase–amplitude density is positive; a logarithmic cutoff joins the two with a small error.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L2 — Uniform disc comparison
- **Lean:** `GPFilament.disc_coercivity` · `GPFilament/Linear/Disc.lean`
- **Source:** Lemma 8.2
- **Statement:** For a C¹ field on a disc of radius R ≥ R₀ the boundary-corrected form dominates the energy of the zero phase plus the norm of 𝓗_W of the rest of the field, up to the squares of the two fixed-core translation measurements. The constants do not depend on R.
- **Uses:** L1, S2
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** Expand the field in Fourier modes on each circle and sum the estimate of L1 by Parseval’s formula.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L3 — Radial form bound
- **Lean:** `GPFilament.radial_trace` · `GPFilament/Linear/Radial.lean`
- **Source:** Lemma 8.3
- **Statement:** For every R > 0, η > 0 and c ≥ 0: c ∫w²⟨r⟩⁻¹f² r dr ≤ η ∫w²f′² r dr + (c²/η) ∫w²f² r dr + cR w(R)² f(R)², all integrals over (0, R), for f continuous on [0, R] with finite weighted energy (Lemma 8.3).
- **Uses:** D3
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** Integrate against the derivative of rw² and use Young’s inequality without dropping the boundary value.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### L4 — Moving form
- **Lean:** `GPFilament.movingForm_deriv` · `GPFilament/Linear/Moving.lean`
- **Source:** §8 canonical coordinates
- **Statement:** The quadratic form in the moving variables, defined by its Eulerian expression (8.22), is represented by the moving operator; its derivative along a smooth path is the coefficient derivative (8.58) plus twice the form of the path and its derivative along the motion; the energy identity along the linearised equation; and the form in phase and amplitude outside a core, with a smooth cutoff.
- **Uses:** D1, S2
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** Every term of the density is a coefficient times a product of two of h, ∂_i h. Integrate by parts with bounded coefficients.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L5 — Residual reserve
- **Lean:** `GPFilament.residual_reserve` · `GPFilament/Linear/ResidualReserve.lean`
- **Source:** Lemma 8.4
- **Statement:** For one initial curve: for each number Λ and each Sobolev order the number of stages can be chosen so that the residual of the last stage and its first two derivatives along any bounded velocity field (also the zero field) are at most ε^Λ. The variations of the initial curve belong to A11.
- **Uses:** A9, L4
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** `stage_residual` bounds the derivatives in time at fixed points, each with the loss ε⁻¹. The derivatives along the field follow by the product rule. `residual_reserve`.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L6 — Amplitude derivatives
- **Lean:** `GPFilament.amplitude_time` · `GPFilament/Linear/AmplitudeTime.lean`
- **Source:** Lemma 8.5
- **Statement:** The cumulative amplitude and its first two time derivatives cost ε², ε⁵ᐟ⁴ and ε¹ᐟ⁴ up to logs in the required spatial norms and material versions. The field of the last stage has the properties of the background that the linear estimate uses (`terminal_background`).
- **Uses:** A9, L4
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** The formula for the amplitude is part of `IsOuterWave`, with its consequence for the rate of each amplitude; sum over the stages and convert τ to t at the end: `amplitude_time`. To this node belongs also what §8 uses of the last stage: the curve and the phase with two derivatives in the slow time, `stage_slow`, and `terminal_background`, which supplies `IsLiftBackground`. It has four parts, with the structures of `Linear/TubeBackground.lean` between them: the tube (`terminal_tube`), the outside (`terminal_outer`), the velocity field and the gauge (`gauge_field`), and the assembly (`lift_background`; `terminal_background`).
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L7 — Regional continuity and fixed-core coercivity
- **Lean:** `GPFilament.regional_form` · `GPFilament/Linear/Regional.lean`
- **Source:** Lemma 8.6
- **Statement:** For a background with the structure `IsStaticBackground` (the bounds (8.36) and (8.37) with constants independent of ε): the form is continuous in the auxiliary norm, and coercive in the transverse and longitudinal energies up to the fixed-core measurements and Cc²‖h‖². The longitudinal square may be kept as that of the complete field. The mass in the core costs one logarithm (`core_mass`). Without the square of the tangential derivative the form is bounded above and below by the transverse energy (`regional_estimates`).
- **Uses:** L2, L3, L4, G3
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** Sobolev outside the core with an extension that keeps constants; compare with the planar form on each normal disc; Hölder for the exterior potential.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L8 — Compare projections
- **Lean:** `GPFilament.compare_projections` · `GPFilament/Linear/Projections.lean`
- **Source:** §8 symplectic translations
- **Statement:** Construct the translation lifts from T_a = χ_R N_a V, without the adjustment (8.47), and the Gram inverses. For q=w_*+𝒯β compare c‖β‖²≤2c‖b‖²+C cΛ E_*(w_*).
- **Uses:** L7
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** The measurement of a zero phase is O(ε^{7/8}) in the norm (8.69) instead of zero. Use the core matrix for β and the symplectic pairing for b. Compute the leading matrix and logarithmic lift norm explicitly. Bound the difference on the static complement. For N_t differentiate the determinant directly, since the connection lemma (L11) comes later. The lifts are defined, and their formula in the tube, their smoothness and the symplectic pairing are proved (`lift_tube`, `lift_smooth`, `symplectic_pairing`). The Gram matrix is antisymmetric, uniformly invertible and changes slowly (`lift_gram`). Their mass and their energies are bounded (`lift_energy`). The comparison is `compare_projections`: the core matrix is a small perturbation of the planar one, the difference of the two coefficients is a pairing of the remaining field with the imaginary translations, and it costs one logarithm.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L9 — Form derivative
- **Lean:** `GPFilament.form_derivative` · `GPFilament/Linear/Derivative.lean`
- **Source:** §8 exact coefficient derivative
- **Statement:** The coefficient derivative of the form is at most a constant times the square of the auxiliary norm, without a logarithm. It holds for every field, not only on the complement, and for every background with the properties `IsRateBackground`.
- **Uses:** L7
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** The exact six terms with a cutoff are `formRate_phase`. Hold the input fixed. Group potential and transport contributions using the residual equation before estimating. Include transition and exterior regions.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L10 — Coefficient and paired Jacobi estimates
- **Lean:** `GPFilament.lift_static` · `GPFilament/Linear/StaticLift.lean`
- **Source:** Lemma 8.7
- **Statement:** The bounds of (8.71) without a derivative in time, for the form itself: without the square of the derivative along the filament, the form on the lift of a coefficient a is at most C(c‖a‖² + ε‖a‖‖a′‖), and its pairing with a field u at most Cε(‖a‖ + Λ‖a′‖) times the auxiliary norm of u. Here ‖a‖² is `coeffSq a` and ‖a′‖² is `coeffSq (ε ∂ₛa)`. The differentiated bounds of (8.71) are part of L12 (`lift_rate`).
- **Uses:** L8, L5
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** The parts: the pairing of a source with a field in the tube, `tube_pairing`, in place of the dual norm (8.69), the integrals for the sizes of the sources, `pairing_envelopes`, the exact identity for the operator on `ξ·∇V`, `jacobi_identity`, and the exact identities for a field `iVφ` with arbitrary `φ`: its derivative along the motion, `movingDeriv_phase`, `movingDeriv_coefficient`, the flux along the filament, `operator_commutator`, `flux_phase`, and the polarised coefficient derivative, `formRate_polar`. `lift_static` splits the operator on the lift, after the square along the filament is subtracted, into the residual, the motion of the frame, the motion of the lift, a spatial commutator and the drift times a′, and bounds each in phase and amplitude. The pairings of these sources in the tube give both bounds.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L11 — Connection and its derivative
- **Lean:** `GPFilament.material_connection` · `GPFilament/Linear/Connection.lean`
- **Source:** Lemma 8.8
- **Statement:** For a smooth periodic coefficient a(s) that does not depend on the time, the material connection and its derivative in time are bounded by C c ‖a‖².
- **Uses:** L10
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** Separate the core from the exterior phase-amplitude representation. Cancel the leading phase pair in the real skew pairing. The bound of the derivative is `LiftRate.connection_rate_bound` in `GPFilament/Linear/LiftRateConnectionBound.lean`; L12 uses only this bound. The lemma as a whole is `material_connection`.
- **Status:** proved (28 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L12 — Translation blocks
- **Lean:** `GPFilament.lift_rate` · `GPFilament/Linear/LiftRate.lean`
- **Source:** Lemma 8.9
- **Statement:** The coefficient derivatives (8.82) and (8.83) of the form on the lifts, with the differentiated bounds of (8.71) (`lift_rate`). The static mixed and diagonal bounds are proved with L10 (`lift_static`); the lower bound (8.81) is part of L15.
- **Uses:** L10, L11, L13
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** The two identities of the paper (lines 9914–9922) express the coefficient derivative by the Jacobi source of the lift, its derivative along the motion, and the connection. The source is split into the residual and a commutator of space and frame; the commutator into parts with a, a′ and a″. The part with a″ is integrated by parts along the filament once. Pair the parts with a and a′ in phase and amplitude with the inverse radius as weight.
- **Status:** proved (28 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L13 — Longitudinal kernels and measurements
- **Lean:** `GPFilament.symplectic_deriv` · `GPFilament/Linear/SymplecticDeriv.lean`
- **Source:** Lemma 8.10
- **Statement:** Bound the derivative of the symplectic coefficients along the filament, ‖b′‖² ≤ CΛ(K + E_*(w_*) + c(‖β‖²+‖b‖²)), and the mass and the pairings of the lifts differentiated in time (`lift_time`). The bounds of the longitudinal flux (8.87), (8.88) are part of L12: `lift_static` and `lift_rate` contain the flux paired with a′.
- **Uses:** L10, L8
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** The derivative along the filament falls on the complete field and costs √Λ; the rotation of the frame is moved to the test. Pair the tests with w_* by `tube_pairing` and with 𝒯β by Cauchy–Schwarz.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L14 — Symplectic coefficient energy
- **Lean:** `GPFilament.symplectic_energy` · `GPFilament/Linear/SymplecticEnergy.lean`
- **Source:** Lemma 8.11
- **Statement:** Along the equation with a forcing F bound c |d‖b‖²/dt| by the right side of Lemma 8.11, with only one longitudinal derivative, and √Λ ‖b‖ ‖F‖.
- **Uses:** L13, L10
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** Test the projected equation with the inverse transpose Gram matrix applied to b. Use `lift_static` for the form on the lift, `symplectic_deriv` for the derivative of the test, `lift_time` for the motion of the lift, and include the matrix derivative.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L15 — Positive form
- **Lean:** `GPFilament.positive_form` · `GPFilament/Linear/PositiveForm.lean`
- **Source:** §8 positive energy
- **Statement:** Let Q_t[q] = B_t[q] + C_tr c‖b_t(q)‖₂² + γc²‖q‖₂², where b_t(q) is the symplectic coefficient. Prove that c²‖q‖²_{H¹} ≤ C Q_t[q] and Q_t[q] ≤ C‖q‖²_{H¹}, and the strong lower bound controlling the complement, K, c‖b‖² and c²‖q‖².
- **Uses:** L10, L13, L8
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** The lower bound (8.81) is the lemma `static_diagonal_lower`; one constant g serves for C_tr and γ. Choose the translation coefficient then the mass coefficient. Absorb cΛ times the complementary energy and use the Eulerian gradient bound for the H¹ comparison.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### L16 — Forced energy
- **Lean:** `GPFilament.forced_energy` · `GPFilament/Linear/ForcedEnergy.lean`
- **Source:** §8 positive energy
- **Statement:** For smooth solutions prove Q′ ≤ C_lin ΛQ + Cc⁻¹√Q ‖F‖_{H¹}, and the integrated bound with prefactor C/c².
- **Uses:** L12, L14, L15, L9
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** The comparisons with the H¹ norm, the mass term and the pairing with the forcing are proved for the auxiliary norm and do not use the projection: `aux_comparison`, `energy_rate`. The auxiliary norm of h is not bounded by Q, only that of w_*, so the exact derivative `moving_energy` is used with the polarised bound of `positive_form`. Combine the coefficient, projected and mass derivatives. The forcing is a single Q pairing. Regularise √Q and use the integrating factor. Extend core identities by logarithmic cutoffs.
- **Status:** proved (28 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L17 — Uniform linear growth constant
- **Lean:** `GPFilament.uniform_growth` · `GPFilament/Linear/Uniformity.lean`
- **Source:** Lemma 8.12
- **Statement:** Choose C_T, C_lin and the constants of the form comparison, the traces and the forcing independently of M,N for M≥20,N≥12, uniformly on the initial-curve neighbourhoods inside one fixed low geometric neighbourhood, allowing thresholds to depend on the construction.
- **Uses:** L16, L5, L6
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** Contained in the order of the quantifiers: Λ is chosen after K, P, d and before the approximations; `terminal_background` (L6) supplies K, P, d before the orders. Fix the low coefficient record through four spatial and two material derivatives and the paired and flux records. Compare to the slow background. Absorb order-dependent errors only when accompanied by a vanishing factor.
- **Status:** proved (28 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### L18 — Rescaled linear estimate about the constructed filament
- **Lean:** `GPFilament.linear_estimate` · `GPFilament/Linear/LinearEstimate.lean`
- **Source:** Theorem 4
- **Statement:** Prove internal result III for all essentially bounded strongly measurable H¹ forcings.
- **Uses:** L16, L17, S6, A10, L5, L6
- **Mathlib:** quadratic forms over ℝ, Cauchy–Schwarz, integration by parts, Gronwall.
- **Proof sketch:** `uniform_growth` with the background structure that `arbitrary_approximation` supplies. The Lean statement has the form of the hypothesis of `filament_of_construction`: approximations of all orders with one rate Λ, fixed before the orders. L16 and L17 give the integrated estimate for smooth solutions, with A = C/c² and K = C_lin Λ. The passage from the energy inequality to `HasStageLinearBound`, the form that §9 uses, is `stage_linear_of_energy`. S6 extends it to all forcings, with existence and uniqueness. Then c^(−2) ≤ ε^(−4) and exp(C_lin Λ T) = ε^(−C_lin T).
- **Status:** proved (28 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high


## 16. Exact solution and limits

### F1 — Higher-order linear estimate
- **Lean:** `GPFilament.higher_linear` · `GPFilament/Conclusion/Higher.lean`
- **Source:** Corollary 9.1
- **Statement:** For m≥1: if smooth solutions of the linear equation with zero initial value obey an H¹ estimate with constant A≥1, and the coefficients have derivatives through order m bounded by K≥1, then they obey an H^m estimate with constant C_m K^(m−1) A^m. With A=Cε^(−4−C_lin T) and K=CΛ^C this is Corollary 9.1 for smooth forcings, with loss d=4m+mC₀T, C₀=C_lin+1.
- **Uses:** S2, S4
- **Mathlib:** contraction mapping, implicit function theorem, compact sets and uniform convergence.
- **Proof sketch:** Commute m−1 derivatives in the original X variables. Every coefficient commutator has lower solution order. Iterate the H¹ bound. The logarithms are absorbed in F4.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### F2 — Scaled residual
- **Lean:** `GPFilament.scaled_residual` · `GPFilament/Conclusion/Scaling.lean`
- **Source:** §9 contraction, lines 10874–10890
- **Statement:** For a smooth function u and V(X,t) = u(εX,t): the residual of the rescaled equation at V is S_ε(u) at εX, a derivative of order k scales in L² with ε^(k−3/2), so the norm in H^m loses at most ε^(−3/2). The smooth classes of S1 on the slab are invariant under dilation.
- **Uses:** D2, S1, F3
- **Mathlib:** contraction mapping, implicit function theorem, compact sets and uniform convergence.
- **Proof sketch:** Apply the linear change of variables and the chain rule for each derivative. The zeroth order dominates.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** low

### F3 — Nonlinear ball
- **Lean:** `GPFilament.nonlinear_ball` · `GPFilament/Conclusion/Contraction.lean`
- **Source:** §9 contraction
- **Statement:** Let m≥4, V smooth with bounded derivatives, those through order m bounded by K≥1, with rescaled residual R, ‖R‖_{H^m}≤r, and let the linear equation about V obey an H^m estimate with constant A≥1. If ρ≤1, 2Ar≤ρ and C_m K A ρ≤1, there is a smooth Φ with zero initial value and ‖Φ‖_{H^m}≤ρ on [0, T] such that V+Φ solves the rescaled equation exactly.
- **Uses:** S2, S4
- **Mathlib:** contraction mapping, implicit function theorem, compact sets and uniform convergence.
- **Proof sketch:** Iterate h ↦ 𝒯(−R − 𝒩_V(h)) in the smooth class, 𝒩_V(h) = −2 Re(V̄h)h − |h|²V − |h|²h. In H^m the iterates stay in the ball and contract by 1/2. Higher norms at fixed ε by induction with the energy estimate of the free equation, then time derivatives from the equation.
- **Status:** proved (26 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### F4 — Exact solution in the rescaled variables
- **Lean:** `GPFilament.exact_solution` · `GPFilament/Conclusion/Exact.lean`
- **Source:** Proposition 9.2
- **Statement:** For approximations with the properties `IsConstruction` (`GPFilament/Conclusion/Construction.lean`) and the H¹ estimate `HasStageLinearBound` of the linear equation: for every k and A, if the orders N and M are large, there is for small ε a smooth exact solution of finite energy with the initial value of U on [0, T], and the difference has k derivatives in space of size ε^A.
- **Uses:** F1, F2, F3, F5
- **Mathlib:** contraction mapping, implicit function theorem, compact sets and uniform convergence.
- **Proof sketch:** Apply F1 and F3 to V(X, t) = U(εX, t) with the constants of L18 and F2, m = max(4, k+2), ρ a high power of ε. The logarithms are absorbed by powers of ε.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### F5 — Finite energy
- **Lean:** `GPFilament.finite_energy` · `GPFilament/Conclusion/PhysicalEnergy.lean`
- **Source:** §9 return
- **Statement:** If u is bounded and smooth with ∇u and 1 − |u|² in L², and η is in the smooth Sobolev class, then u + η has the same property. The energy of the approximation itself is part of A10.
- **Uses:** S1
- **Mathlib:** contraction mapping, implicit function theorem, compact sets and uniform convergence.
- **Proof sketch:** Expand 1 − |u + η|². The approximation: on the exterior combine the square-integrable phase gradient (I6), the bounded H¹ amplitude and the far expansion; on the bounded tube use smoothness.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### F6 — Unique zero graph
- **Lean:** `GPFilament.zero_curve` · `GPFilament/Conclusion/Zeros.lean`
- **Source:** §9 return
- **Statement:** For approximations with the properties `IsConstruction` (`GPFilament/Conclusion/Construction.lean`), a perturbation whose derivatives through order p+1 are at most ε^(p+2) leaves exactly one closed curve of zeros in the whole space. It is embedded and differs from the centre by O(ε²) in Cᵖ.
- **Uses:** G2, D3
- **Mathlib:** contraction mapping, implicit function theorem, compact sets and uniform convergence.
- **Proof sketch:** After phase removal compare the derivative with w′(0)I and use the contraction for families (`zero_family`). The lower bound of the modulus excludes other zeros.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### F7 — True frame limit
- **Lean:** `GPFilament.true_frame_limit` · `GPFilament/Conclusion/Profile.lean`
- **Source:** §9 return
- **Statement:** For approximations with the properties `IsConstruction` (`GPFilament/Conclusion/Construction.lean`) and a zero curve C ε²-close to the centre in C¹: an oriented normal frame along the zero curve, the C¹ limit of the profile in this frame, and degree one.
- **Uses:** D4, D3, G4
- **Mathlib:** contraction mapping, implicit function theorem, compact sets and uniform convergence.
- **Proof sketch:** Project and orthonormalise the old frame. Compare the two parametrised normal planes in space, with two derivatives of U. The Jacobian at the zero tends to the positive one of W.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### F8 — Current limit
- **Lean:** `GPFilament.current_limit` · `GPFilament/Conclusion/Exterior.lean`
- **Source:** §9 return
- **Statement:** For approximations with the properties `IsConstruction` (`GPFilament/Conclusion/Construction.lean`) and a small perturbation: on each compact set away from the reference trace the modulus tends to one and the phase gradient to B⁰, uniformly.
- **Uses:** P1, D4
- **Mathlib:** contraction mapping, implicit function theorem, compact sets and uniform convergence.
- **Proof sketch:** A uniform spatial gap by compactness; the Biot–Savart field is continuous in the curve in C¹; divide only after the lower bound of the modulus.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### F11 — Intrinsic equation in the fixed parameter
- **Lean:** `GPFilament.corrected_in_parameter` · `GPFilament/Conclusion/Parameter.lean`
- **Source:** Equations (1.4), (4.1)–(4.2) and note §3
- **Statement:** For a family of constant speed λ, the finite part 𝒩 in the fixed parameter is the integral (1.4) of the paper over arclength σ = λs, and that integral exists. A solution of `SolvesRefinedLaw` satisfies the curve equation (3.39), `curveDefect = 0`, in every oriented normal frame, with the same profile and matching radius as in P5.
- **Uses:** P5, C4, C12, G2
- **Mathlib:** change of variables for interval integrals, periodic lifts, real derivatives.
- **Proof sketch:** The integrand in arclength is periodic, so centre the interval at σ and put σ′ = λ(s + h). Then dℓ = λ|h| and dσ′ = λ dh, and λ cancels in both terms. For the equation, multiply the normal part of the law by |log ε| and split log(ℓ/ε) into |log ε| + log ℓ.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### F12 — Material Sobolev displacement
- **Lean:** `GPFilament.zero_graph_sobolev` · `GPFilament/Conclusion/Displacement.lean`
- **Source:** Last paragraph of §9, Theorem 3 and note §6
- **Statement:** For q fixed: the bound in `sobolevNorm L q` on the difference between the zero curve and the first centre, from the pointwise bound of F6 with p = max(q, 1) and the sum of the curve increments of A10.
- **Uses:** S2
- **Mathlib:** iteratedDeriv, interval integrals, triangle inequality for finite products of L² spaces.
- **Proof sketch:** Triangle inequality and monotonicity in the order. The two errors stay distinct until this step.
- **Status:** proved (27 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** high

### F10 — Refined motion of the true zero curve
- **Lean:** `GPFilament.vortex_filament_refined` · `GPFilament/Conclusion/Refinement.lean`
- **Source:** Introduction, end of §9 and Target B
- **Statement:** Prove the complete joint statement of `GPChallenge.vortex_filament_refined` with the same GP solution, zero curve, frame, phase and thresholds in both clauses.
- **Uses:** A10, L18, F4, F5, F6, F7, F8, F11, F12
- **Mathlib:** classical choice, filters, finite minima of positive bounds.
- **Proof sketch:** All conclusions follow from `IsConstruction` for all orders and `HasStageLinearBound` (`filament_of_construction`). L18 supplies the hypotheses, with the approximations of A10. Of A10 only `arbitrary_approximation`, the proved part for one initial curve, is used; the variations of the initial curve (A11) are not. Fix q first, set p=max(q,1), m≥7 with m>p+3/2 and N≥max(m,p,12) with reserves. Choose ρ₁ ≤ ρ₀ small enough for the construction, and δ < ρ₁/2. The construction gives the conclusions of A with ρ₁ in place of ρ₀. The set of (x, t) with ρ₁/2 ≤ dist(x, Γ⁰_t) ≤ ρ₀/2 is compact and contains no point of the curves, so by property (3) of A, u_ε has no zeros there once ε₀ is small enough. Use the order choice in §2. Take one common threshold for the construction and both conclusions. Select witnesses once per ε before quantifying compact sets or core radii. The comparison constants may depend on q. Uniqueness of all GP solutions is unnecessary.
- **Status:** proved (28 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** med

### F9 — Vortex filament conjecture
- **Lean:** `GPFilament.vortex_filament` · `GPFilament/Conclusion/Main.lean`
- **Source:** Theorem 1
- **Statement:** Prove `GPChallenge.vortex_filament` for every admissible flow, uniform tube radius and degree-one profile.
- **Uses:** F10
- **Mathlib:** existential elimination and conjunction projection.
- **Proof sketch:** Apply the implemented F10 with q=1 and retain its first conjunct with the same witnesses. Do not import a placeholder theorem as a proof.
- **Status:** proved (28 Dec 2026; axioms `propext`, `Classical.choice`, `Quot.sound`) · **Risk:** low

