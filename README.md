# The vortex filament conjecture for the Gross–Pitaevskii equation in Lean 4

[![Build the statements](https://github.com/rjuneman/GPFilament/actions/workflows/build-project.yml/badge.svg?branch=main)](https://github.com/rjuneman/GPFilament/actions/workflows/build-project.yml)
[![Comparator](https://github.com/rjuneman/GPFilament/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/rjuneman/GPFilament/actions/workflows/comparator.yml)

This repository is a [Lean 4](https://lean-lang.org) formalisation of

> M. del Pino, R. Juneman, M. Musso, J. Wei, *On the vortex filament conjecture for the Gross–Pitaevskii equation*,
> [arXiv:2609.13078v1](https://arxiv.org/abs/2609.13078v1).

In particular, the repository formalises the construction of smooth Gross–Pitaevskii solutions whose degree-one vortex
filaments follow a given binormal flow, together with a refined law for the filament motion. The formal statements of
both results are contained in [`GPChallenge.lean`](GPChallenge.lean), which imports only Mathlib. The proofs are in the
library [`GPFilament/`](GPFilament); [`GPSolution.lean`](GPSolution.lean) uses it to prove both theorems exactly as
stated in `GPChallenge.lean`.

The proofs are complete: nothing is left as `sorry`, and nothing is assumed beyond Lean's three standard axioms
(`propext`, `Classical.choice` and `Quot.sound`). Apart from Mathlib, the only import is
[GLSolvability](https://github.com/rjuneman/GLSolvability), an earlier formalisation whose results are fully proved in
the same sense.

**Author:** Rowan Juneman.

## The results

- `vortex_filament` (Theorem 1 of the paper): given a smooth embedded closed binormal flow on a finite time interval,
  there are smooth finite-energy solutions of the three-dimensional Gross–Pitaevskii equation whose degree-one vortex
  filaments converge to the prescribed flow.
- `vortex_filament_refined`: for any integer q ≥ 0, the solutions can be chosen so that their filaments follow a
  corrected binormal flow up to an error O(ε |log ε|^b) in the Sobolev space H^q.

## Background and formal statements

### The problem

For a small parameter ε > 0, we consider the three-dimensional Gross–Pitaevskii equation

    i |log ε| ∂ₜu + Δu + ε⁻² (1 − |u|²) u = 0,   x ∈ ℝ³,  0 ≤ t ≤ T,

for a complex-valued function u(x, t). This equation is a model for superfluids and Bose–Einstein condensates. A vortex
filament is a curve along which u vanishes and around which its phase has nonzero degree. The vortex filament conjecture
predicts that, as ε → 0, a filament moves to leading order by the binormal flow

    ∂ₜγ = ∂ₛγ × ∂ₛₛγ,   |∂ₛγ| = 1,

as long as it remains smooth and separated from other filaments.

The paper proves one form of this conjecture. Given a smooth binormal flow of embedded closed curves on [0, T], it
constructs solutions with a single filament of degree one, which converges uniformly to the given flow as ε → 0. At
distances of order ε from the filament, the solution is close, up to a phase factor, to the degree-one Ginzburg–Landau
vortex W = w(r) e^{iθ} in the plane normal to the filament. This vortex solves

    ΔW + (1 − |W|²) W = 0  in ℝ²,   w(0) = 0,   w(r) → 1  (r → ∞).

### Results from GLSolvability

The vortex W and its linearised operator

    L_W[φ] = Δφ + (1 − |W|²) φ − 2 Re(W̄ φ) W

are treated in [GLSolvability](https://github.com/rjuneman/GLSolvability), which proves:

- **Existence and uniqueness** of the profile w, and w(r) > 0 for r > 0, so that W vanishes only at the origin.
- **Nondegeneracy:** every bounded solution of L\_W[φ] = 0 is a real linear combination of iW, ∂\_{x₁}W and ∂\_{x₂}W.
- **Solvability** of L\_W[φ] = h in weighted norms, with and without orthogonality conditions on h (del Pino, Juneman and
  Musso, [arXiv:2410.12646](https://arxiv.org/abs/2410.12646)).

The present proof uses GLSolvability to construct the solution near the filament, where L\_W is the leading part of the
linearised equation in the normal planes.

### The statements in Lean

These are the two theorems of [`GPChallenge.lean`](GPChallenge.lean), preceded by the two definitions that contain the
conclusions of Theorem 1: `FilamentFamily` lists the objects that are constructed, and `HasFilament` their properties.
All are verbatim except for shortened docstrings. The file contains every definition the statements use. The proofs are
left as `sorry` there; [`GPSolution.lean`](GPSolution.lean) repeats the file with the proofs.

```lean
/-- The objects constructed in Theorem 1 for each `ε`: the solution `u_ε(x, t)`, the filament
`γ_ε(s, t)`, the normal frame `(e₁(s, t), e₂(s, t))` along it and the phase `β_ε(s, t)`. -/
structure FilamentFamily where
  u : ℝ → ℝ³ → ℝ → ℂ
  γ : ℝ → ℝ → ℝ → ℝ³
  e₁ : ℝ → ℝ → ℝ → ℝ³
  e₂ : ℝ → ℝ → ℝ → ℝ³
  β : ℝ → ℝ → ℝ → ℝ

/-- The conclusions of Theorem 1 for the family `F`. -/
structure HasFilament (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (ρ₀ : ℝ) (w : ℝ → ℝ) (C ε₀ : ℝ)
    (F : FilamentFamily) : Prop where
  solution : ∀ ε ∈ Ioo 0 ε₀, IsFiniteEnergySolution ε T (F.u ε)
  embedded : ∀ ε ∈ Ioo 0 ε₀, IsEmbeddedFamily L T (F.γ ε)
  frame : ∀ ε ∈ Ioo 0 ε₀, IsOrientedNormalFrame L T (F.γ ε) (F.e₁ ε) (F.e₂ ε)
  periodic_phase : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, Function.Periodic (F.β ε · t) L
  zero_set : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T,
    {x : ℝ³ | Metric.infDist x (range (γ₀ · t)) < ρ₀ / 2 ∧ F.u ε x t = 0} = range (F.γ ε · t)
  hausdorffDist_le : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T,
    Metric.hausdorffDist (range (F.γ ε · t)) (range (γ₀ · t)) ≤ C / |Real.log ε|
  degree : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, ∀ s : ℝ, HasDegreeOneZero (F.normalSlice ε s t)
  core_limit : ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ t ∈ Icc 0 T, ∀ s : ℝ, ∀ y : ℝ², ‖y‖ ≤ R →
      ‖F.coreError w ε s t y‖ + ‖fderiv ℝ (F.coreError w ε s t) y‖ < η
  exterior_limit : ∀ D : Set (ℝ³ × ℝ), IsCompact D →
    (∀ p ∈ D, p.2 ∈ Icc 0 T ∧ p.1 ∉ range (γ₀ · p.2)) → ∀ η : ℝ, 0 < η →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ D, F.u ε p.1 p.2 ≠ 0 ∧ |‖F.u ε p.1 p.2‖ - 1|
      + ‖phaseGradient (F.u ε · p.2) p.1 - biotSavart L γ₀ p.1 p.2‖ < η

/-- **Theorem 1** of the paper. -/
theorem vortex_filament (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (hγ₀ : IsAdmissibleFlow L T γ₀)
    (ρ₀ : ℝ) (hρ₀ : IsUniformTubeRadius L T γ₀ ρ₀) (w : ℝ → ℝ) (hw : IsVortexProfile w) :
    ∃ (C ε₀ : ℝ) (F : FilamentFamily), 0 < C ∧ 0 < ε₀ ∧ ε₀ < Real.exp (-2) ∧
      HasFilament L T γ₀ ρ₀ w C ε₀ F

/-- **The refined motion law** of the paper. -/
theorem vortex_filament_refined (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (hγ₀ : IsAdmissibleFlow L T γ₀)
    (ρ₀ : ℝ) (hρ₀ : IsUniformTubeRadius L T γ₀ ρ₀) (w : ℝ → ℝ) (hw : IsVortexProfile w) (q : ℕ) :
    ∃ (C ε₀ : ℝ) (F : FilamentFamily), 0 < C ∧ 0 < ε₀ ∧ ε₀ < Real.exp (-2) ∧
      HasFilament L T γ₀ ρ₀ w C ε₀ F ∧
      ∃ (δ Cq bq : ℝ) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ),
        0 < δ ∧ δ < ρ₀ / 2 ∧ 0 < Cq ∧ 0 ≤ bq ∧ ∀ ε ∈ Ioo 0 ε₀,
          SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧
          ∀ t ∈ Icc 0 T,
            sobolevNorm L q (fun s ↦ F.γ ε s t - γ₁ ε s t) ≤ Cq * ε * |Real.log ε| ^ bq
```

Here `ℝ²` and `ℝ³` are `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`, and:

- `IsAdmissibleFlow L T γ₀`: γ₀ is a smooth family of embedded closed curves of length L > 0, parametrised by arclength,
  that moves by the binormal flow for 0 ≤ t ≤ T, with T > 0.
- `IsUniformTubeRadius L T γ₀ ρ₀`: at each time, every point within distance ρ₀ of the curve has a unique orthogonal
  projection onto it. Every admissible flow has such a radius, which is proved in the library.
- `IsVortexProfile w`: w is the profile of the degree-one vortex.
- `HasFilament L T γ₀ ρ₀ w C ε₀ F`: for 0 < ε < ε₀, u_ε is a smooth finite-energy solution and γ_ε a smooth family of
  embedded closed curves. Within distance ρ₀/2 of γ₀, the zeros of u_ε are exactly the points of γ_ε, they have degree
  one, and the Hausdorff distance between γ_ε and γ₀ is at most C/|log ε|. As ε → 0, u_ε converges to the vortex W near
  γ_ε, after rescaling by ε and up to the phase factor e^{iβ_ε}. Away from γ₀, |u_ε| converges to 1 and the phase
  gradient of u_ε to the Biot–Savart field of γ₀.
- `F.normalSlice ε s t` is u_ε on the normal plane at γ_ε(s, t), in the coordinates given by e₁ and e₂.
  `F.coreError w ε s t` is the difference between this function, rescaled by ε, and e^{iβ_ε(s, t)} W.
- `SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε)`: the curve γ₁ starts at the initial curve of γ₀ and moves by the binormal
  flow with explicit corrections of relative order 1/|log ε|. The function a is a tangential velocity that keeps the
  parametrisation at constant speed.
- `sobolevNorm L q` is the norm of the Sobolev space H^q for functions of period L.

### How the statements relate to the paper

- `vortex_filament` is Theorem 1 of the paper. It holds for every tube radius ρ₀ and every profile w with the properties
  above. Such a radius always exists, and w exists and is unique.
- `vortex_filament_refined` states as a theorem the refined motion law that the paper gives in its introduction and at
  the end of Section 9.
- The other three theorems of the paper are proved in the library: Theorem 2 (`corrected_curve`), Theorem 3
  (`arbitrary_approximation`) and Theorem 4 (`linear_estimate_mild`). Theorem 3 differs in one respect: the paper has one
  construction that depends smoothly on the initial curve, for all initial curves near a given one. Here this dependence
  is proved for families of initial curves (`stage_variations_neighbourhood`), and each family has its own construction.
  The main results do not use it.
- The formalisation found three errors in the paper, two in proofs and one in an estimate of Lemma 5.4. None of them
  affects Theorems 1–4 or the refined motion law.

[`notes/ERRATA_AND_DEVIATIONS.md`](notes/ERRATA_AND_DEVIATIONS.md) gives the details.

## Files

- [`GPChallenge.lean`](GPChallenge.lean): the two statements and every definition they use. It imports only Mathlib.
- [`GPSolution.lean`](GPSolution.lean): the same definitions and statements, with each theorem proved from the library.
- [`GPFilament/`](GPFilament): the library with the proofs. It has 1,692 files and about 297,000 lines of Lean, including
  comments and blank lines. The proofs of the two main results use declarations from 1,435 of these files, with about
  253,000 lines. The other files prove further parts of the paper, mainly how the approximations of Theorem 3 depend on
  the initial curve.
- [`GPSignatures.lean`](GPSignatures.lean): the main statement of each step of the proof.
- [`notes/informal-statements.tex`](notes/informal-statements.tex): the same statements in ordinary mathematical
  language, with the main results used to prove them.
- [`notes/BLUEPRINT.md`](notes/BLUEPRINT.md): the plan of the proof, in 105 steps. The Lean proofs of the two main
  results use the main statements of 84 of these steps; the other 21 are proved as well, because they are part of the
  paper.
- [`notes/ERRATA_AND_DEVIATIONS.md`](notes/ERRATA_AND_DEVIATIONS.md): errors found in the paper, and where the
  formalisation differs from it.

## How to verify

You need git and [elan](https://github.com/leanprover/elan), which installs the Lean version pinned in
[`lean-toolchain`](lean-toolchain) (v4.37.0). In a clone of this repository:

```bash
lake exe cache get                              # download Mathlib's prebuilt files (Mathlib v4.37.0)
lake build                                      # build GPChallenge.lean, the two statements
lake build GPFilament GPSignatures GPSolution   # build the library and the proofs: Lean checks every proof
```

`lake build` prints two `declaration uses 'sorry'` warnings, one for each theorem of `GPChallenge.lean`; this is by
design. The third command should print no warnings. It compiles GLSolvability and this library from source, which took
about an hour on a GitHub runner with 4 cores and 16 GB of memory. With Mathlib, the compiled files take about 18 GB of
disk space.

To check the proofs, run the following on Linux, with Bash, Python 3 and the GNU command-line tools:

```bash
./scripts/check_axioms.sh
```

It checks that every declaration of `GPFilament`, `GPSignatures` and `GPSolution`, with everything it uses, depends only
on Lean's three standard axioms; in particular, no proof uses `sorry`. It also checks that `GPSolution.lean` proves both
theorems. The expected report is

```text
OK: 34992 declarations in 1692 modules use only [Quot.sound,
 Classical.choice,
 propext]; 105 proved nodes have a signature
```

where the nodes are the steps of the [blueprint](notes/BLUEPRINT.md). Then

```bash
./scripts/check_statements.sh
```

checks that the library and `GPSolution.lean` agree with `GPChallenge.lean`, term by term, and that `GPChallenge.lean`
matches its recorded SHA-256 hash ([`GPChallenge.lean.sha256`](GPChallenge.lean.sha256)).

On every change, continuous integration checks this hash and the structure of the blueprint, and builds
`GPChallenge.lean` ([workflow](.github/workflows/build-project.yml)). It does not build the proofs; the comparator does.

### Comparator

[`GPSolution.lean`](GPSolution.lean) repeats the definitions and statements of [`GPChallenge.lean`](GPChallenge.lean),
imports the library, and proves each theorem from it. Lean's comparator (`lake comparator`, part of Lean since v4.35.0),
configured by [`comparator.json`](comparator.json), checks that the two files state the same theorems about the same
definitions, that the proofs use only the standard axioms, and that the Lean kernel accepts them.

**What has been run.** The comparator runs in a separate workflow, [`comparator.yml`](.github/workflows/comparator.yml),
started by hand. With Lean and Mathlib v4.37.0 it passed on 29 Dec 2026
([run 52489797613](https://github.com/rjuneman/GPFilament/actions/runs/52489797613), commit `bbd3a77`). On a fresh GitHub
runner, on which nothing of this project had been compiled, `lake comparator` built both files in its bubblewrap sandbox,
compiling the library from scratch. It confirmed that the two theorems prove the statements of `GPChallenge.lean`, use
only `propext`, `Quot.sound` and `Classical.choice`, and are accepted by the Lean kernel. The whole run took about 75
minutes. Only Lean's own kernel was used, not the additional checkers of `--paranoid`. The downloaded Mathlib cache is
trusted.

## How this was made

The first drafts of the statements and the blueprint were written by OpenAI Codex. The author then revised them with
Claude, approving each change. Most of the Lean proofs were written by OpenAI Codex and reviewed by Claude, and the rest
were written by Claude.

## License

This repository is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
