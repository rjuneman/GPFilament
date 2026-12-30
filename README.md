# The vortex filament conjecture for the Gross–Pitaevskii equation in Lean 4

[![Build the statements](https://github.com/rjuneman/GPFilament/actions/workflows/build-project.yml/badge.svg?branch=main)](https://github.com/rjuneman/GPFilament/actions/workflows/build-project.yml)
[![Comparator](https://github.com/rjuneman/GPFilament/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/rjuneman/GPFilament/actions/workflows/comparator.yml)

This repository is a [Lean 4](https://lean-lang.org) formalisation of

> M. del Pino, R. Juneman, M. Musso, J. Wei, *On the vortex filament conjecture for the Gross–Pitaevskii equation*,
> [arXiv:2609.13078v1](https://arxiv.org/abs/2609.13078v1).

The main results are stated without proof in [`GPChallenge.lean`](GPChallenge.lean), which imports only Mathlib;
[`GPSolution.lean`](GPSolution.lean) proves them exactly as stated there, using the library [`GPFilament/`](GPFilament).

The proofs are complete: nothing is left as `sorry`, and nothing is assumed beyond Lean's three standard axioms
(`propext`, `Classical.choice` and `Quot.sound`). Apart from Mathlib, the only import is
[GLSolvability](https://github.com/rjuneman/GLSolvability), an earlier formalisation whose results are fully proved in
the same sense.

**Author:** Rowan Juneman.

## The results

- `vortex_filament` (Theorem 1 of the paper): given a smooth embedded closed binormal flow on a finite time interval,
  there are smooth finite-energy solutions of the three-dimensional Gross–Pitaevskii equation whose degree-one vortex
  filaments converge uniformly to the prescribed flow.
- `vortex_filament_refined`: for any integer $q \ge 0$, the solutions can be chosen so that their filaments follow a
  corrected binormal flow up to an error $O(\varepsilon |\log \varepsilon|^b)$ in the Sobolev space $H^q$.

## Background and formal statements

### The mathematical problem

For a small parameter $\varepsilon > 0$, we consider the three-dimensional Gross–Pitaevskii equation

$$
i \thinspace |\log \varepsilon| \thinspace \partial_t u + \Delta u + \varepsilon^{-2} (1 - |u|^2) u = 0, \qquad x \in \mathbb{R}^3, \quad 0 \le t \le T.
$$

This equation is a model for superfluids, in which $|u|^2$ is the density of the fluid and the phase gradient of $u$ is proportional to the velocity. The velocity is irrotational wherever $u \ne 0$, and the vorticity is concentrated on *vortex filaments*: curves along which $u$ vanishes and around which its phase has non-zero winding number (degree). A central problem in the analysis of the Gross–Pitaevskii equation is the *vortex filament conjecture*, namely the prediction that, as $\varepsilon \to 0$ and on the time scale fixed by $|\log \varepsilon|$, the motion of a filament reduces to the binormal curvature flow

$$
\partial_t \gamma = \partial_s \gamma \times \partial_{ss} \gamma, \qquad |\partial_s \gamma| = 1,
$$

for as long as the curve remains smooth and free of self-intersections.

The paper establishes a constructive form of this conjecture for general filament geometries. Given any smooth binormal flow of embedded closed curves on $[0, T]$, the authors construct smooth finite-energy solutions carrying a single degree-one vortex filament that converges uniformly to the prescribed flow as $\varepsilon \to 0$. At distances of order $\varepsilon$ from the filament, the solution is modelled in each normal plane on the planar degree-one Ginzburg–Landau vortex $W(y) = w(r)e^{i\theta}$ satisfying

$$
\Delta W + (1 - |W|^2) W = 0 \quad \text{in } \mathbb{R}^2, \qquad w(0) = 0, \qquad w(r) \to 1 \enspace (r \to \infty).
$$

Away from the filament, $|u| \to 1$ and the phase gradient converges to the Biot–Savart field of the limiting curve. The construction also yields a refined modulation law describing $O(|\log \varepsilon|^{-1})$ corrections to the filament motion.

### Formal statements in Lean

Below are the two core structures of [`GPChallenge.lean`](GPChallenge.lean)—`FilamentFamily` (the constructed objects) and `HasFilament` (the conclusions of Theorem 1)—followed by the two main theorems, reproduced verbatim apart from shortened docstrings:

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

Here `ℝ²` and `ℝ³` abbreviate `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.

**Hypotheses.**
- `IsAdmissibleFlow L T γ₀`: $\gamma_0$ is a smooth family of embedded closed curves of length $L > 0$, parametrised by arclength, solving the binormal flow on $[0, T]$ with $T > 0$.
- `IsUniformTubeRadius L T γ₀ ρ₀`: at every time $t \in [0, T]$, each point within distance $\rho_0$ of $\gamma_0(\cdot, t)$ has a unique orthogonal projection onto the curve.
- `IsVortexProfile w`: $w$ is the radial profile of the degree-one planar Ginzburg–Landau vortex.

To keep [`GPChallenge.lean`](GPChallenge.lean) independent of the proof library and `GLSolvability`, both `ρ₀` and `w` are passed as hypotheses rather than constructed in the statement file. Neither assumption is vacuous: existence of a uniform tubular radius for every admissible flow is proved in `GPFilament`, and existence and uniqueness of `w` are proved in `GLSolvability`.

**Conclusions.**
The structure `HasFilament` asserts the following, the first two points for every $0 < \varepsilon < \varepsilon_0$ and the last two in the limit $\varepsilon \to 0$:
- `u ε` is a smooth finite-energy solution of Gross–Pitaevskii (`solution`), `γ ε` is a smooth family of embedded closed curves (`embedded`) equipped with an oriented orthonormal normal frame `(e₁ ε, e₂ ε)` (`frame`), and `β ε` is an $L$-periodic phase along the filament (`periodic_phase`).
- Within distance $\rho_0 / 2$ of $\gamma_0(\cdot, t)$, the zero set of `u ε (·, t)` is precisely the curve `γ ε (·, t)` (`zero_set`), its Hausdorff distance to $\gamma_0(\cdot, t)$ is at most $C / |\log \varepsilon|$ (`hausdorffDist_le`), and each normal slice `F.normalSlice ε s t` (the restriction of $u_\varepsilon$ to the normal plane at $\gamma_\varepsilon(s, t)$ spanned by $e_1, e_2$) has a degree-one zero at the origin (`degree`).
- Near the filament (`core_limit`), the $\varepsilon$-rescaled normal slice converges in $C^1$ on balls of any radius $R > 0$ to $e^{i \beta_\varepsilon(s, t)} W$, uniformly in $s$ and $t$, measured by `F.coreError`.
- Away from the limiting filament (`exterior_limit`), on every compact subset $D \subset \mathbb{R}^3 \times [0, T]$ disjoint from $\gamma_0$, $u_\varepsilon$ is non-vanishing for small $\varepsilon$, $|u_\varepsilon| \to 1$, and its phase gradient converges uniformly to the Biot–Savart field of $\gamma_0$.

In `vortex_filament_refined`, `SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε)` states that $\gamma_1(\varepsilon)$ starts from $\gamma_0(\cdot, 0)$ and evolves by the binormal flow with explicit corrections of relative order $|\log \varepsilon|^{-1}$, with tangential velocity $a(\varepsilon)$ maintaining constant-speed parametrisation. The bound in `sobolevNorm L q` (the $H^q$ norm for $L$-periodic functions) then pins $\gamma_\varepsilon$ to $\gamma_1(\varepsilon)$ up to $O(\varepsilon |\log \varepsilon|^{b_q})$.

### Relation to the paper and `GLSolvability`

- **Main results:** `vortex_filament` formalises Theorem 1 of the paper, and `vortex_filament_refined` packages as a standalone theorem the refined modulation law stated in the introduction and at the end of Section 9.
- **Intermediate theorems:** Theorems 2, 3, and 4 of the paper are all proved in the library as `corrected_curve`, `arbitrary_approximation`, and `linear_estimate_mild`. Theorem 3 differs in one respect: the paper builds a single approximation depending smoothly on all initial curves in a neighbourhood of a given one, whereas the formalisation proves smooth dependence along families of initial curves (`stage_variations_neighbourhood`), with a construction for each family. Neither main theorem depends on this part of Theorem 3.
- **Dependency on `GLSolvability`:** Near the filament, the leading part of the linearised equation in the normal planes is governed by the linearised Ginzburg–Landau operator $L_W[\phi] = \Delta \phi + (1 - |W|^2)\phi - 2 \mathop{\mathrm{Re}}(\overline{W}\phi) \thinspace W$. The external library [GLSolvability](https://github.com/rjuneman/GLSolvability) proves the existence and uniqueness of $w$, its positivity for $r > 0$, the nondegeneracy of $L_W$ (its bounded kernel is spanned over $\mathbb{R}$ by $iW$, $\partial_{x_1} W$, and $\partial_{x_2} W$), and, formalising [arXiv:2410.12646](https://arxiv.org/abs/2410.12646) (del Pino, Juneman, Musso), the solvability of the linearised equation in weighted spaces with and without orthogonality conditions.
- **Errata found during formalisation:** The formalisation uncovered three minor errors in the paper: two sign errors in proofs, and an estimate in Lemma 5.4 stated without the range of $x$ in which it holds. None affects Theorems 1–4 or the refined motion law. See [`notes/ERRATA_AND_DEVIATIONS.md`](notes/ERRATA_AND_DEVIATIONS.md) for details.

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
- [`notes/BLUEPRINT.md`](notes/BLUEPRINT.md): the blueprint of the proof, in 105 steps, drafted before the proofs and
  revised while they were written. The Lean proofs of the two main results use the main statements of 84 of these steps;
  the other 21 are proved as well, because they are part of the paper.
- [`notes/ERRATA_AND_DEVIATIONS.md`](notes/ERRATA_AND_DEVIATIONS.md): errors found in the paper, and where the
  formalisation differs from it.
- [`formalization.yaml`](formalization.yaml): a summary of the project, its sources and its status in a standard
  machine-readable format.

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
minutes. Only Lean's own kernel was used, not the additional checkers of `--paranoid`. 

## How this formalisation was made

The formalisation was carried out by AI coding agents under the author's direction.

**Statements and blueprint.** The first draft of the blueprint was written by OpenAI Codex (`gpt-6.3-astra`, medium
reasoning effort). This was then revised by Claude Code, which also wrote the formal statements in `GPChallenge.lean`.
The author approved both before work on the proofs began.

**Proofs.** Claude Code (`claude-opus-5-6`, extra high reasoning effort) orchestrated the work. It formulated the Lean
statements for the steps of the blueprint, divided the work into about 200 written assignments, checked and integrated
the results, and committed each step. The assignments were carried out by three OpenAI Codex workers (`gpt-6.2-sol`, at
low, medium and high reasoning effort), with the hardest proofs going to the highest effort. A typical assignment gave
the relevant passage of the paper, the Lean statements to be proved, which the worker was not allowed to change, and the
results that could be used. The Codex workers wrote most of the proofs, and Claude wrote the rest. Claude reviewed the
workers' proofs, and the workers in turn reviewed plans, statements and proofs written by Claude.

**Decisions of the author.** The formalisation follows the proof in the paper as closely as possible. Repairs to that
proof and changes of its argument were submitted to the author for approval, and are recorded in
[`notes/ERRATA_AND_DEVIATIONS.md`](notes/ERRATA_AND_DEVIATIONS.md).

Several aspects of the process draw on Scott Armstrong's talk slides “Agentic workflows for math research in late 2026”
and “A Beginner’s Guide on How to Autoformalize Mathematics in Lean” by Lukas Liehr, David Muñoz-Lahoz, and Mitchell A.
Taylor.

## License

This repository is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
