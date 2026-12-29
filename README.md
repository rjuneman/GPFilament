# The vortex filament conjecture for the Gross–Pitaevskii equation in Lean 4

This repository is a [Lean 4](https://lean-lang.org) formalisation of

> M. del Pino, R. Juneman, M. Musso, J. Wei, *On the vortex filament conjecture for the Gross–Pitaevskii equation*,
> [arXiv:2609.13078v1](https://arxiv.org/abs/2609.13078v1).

**Author:** Rowan Juneman.

**Status.** Both main results are proved. [`GPSolution.lean`](GPSolution.lean) repeats
[`GPChallenge.lean`](GPChallenge.lean) with the proofs, which come from the library `GPFilament`; in `GPChallenge.lean`
itself, which only states the results, the proofs stay `sorry`. All 105 steps of the [blueprint](notes/BLUEPRINT.md) are
proved. Where the formalisation differs from the paper is recorded in
[`notes/ERRATA_AND_DEVIATIONS.md`](notes/ERRATA_AND_DEVIATIONS.md). In particular, the approximations of Theorem 3 of
the paper depend smoothly on the initial curve along families of initial curves, each family with its own construction;
the paper has one construction for all initial curves nearby. The main results do not need this dependence.

## The results

- `vortex_filament` (Theorem 1 of the paper): given a smooth embedded closed binormal flow on a finite time interval,
  there are smooth finite-energy solutions of the three-dimensional Gross–Pitaevskii equation whose vortex filaments
  converge to it.
- `vortex_filament_refined`: for any integer q ≥ 0, the solutions can be chosen so that their filaments follow a
  corrected binormal flow up to an error O(ε |log ε|^b) in the Sobolev space H^q.

## Files

- [`GPChallenge.lean`](GPChallenge.lean): the two statements and every definition they use. It imports only Mathlib.
- [`GPSolution.lean`](GPSolution.lean): the same definitions and statements, with proofs.
- [`GPFilament/`](GPFilament): the library with the proofs. [`GPSignatures.lean`](GPSignatures.lean) repeats the main
  statement of each step.
- [`notes/informal-statements.tex`](notes/informal-statements.tex): the same statements in ordinary mathematical
  language, with the main results used to prove them.
- [`notes/BLUEPRINT.md`](notes/BLUEPRINT.md): the plan of the proof, in 105 steps. The Lean proofs of the two main
  results use the main statements of 84 of these steps; the other 21 are proved as well, because they are part of the
  paper.
- [`notes/ERRATA_AND_DEVIATIONS.md`](notes/ERRATA_AND_DEVIATIONS.md): errors found in the paper, and where the
  formalisation differs from it.

The proof uses [GLSolvability](https://github.com/rjuneman/GLSolvability), which proves the existence, uniqueness
and nondegeneracy of the degree-one vortex.

## How to check the statements

With git and [elan](https://github.com/leanprover/elan) installed, run `lake exe cache get` and then `lake build`. The
only warnings should be two `declaration uses 'sorry'`, one for each theorem.

## How to check the proofs

On Linux, with Bash, Python 3 and the GNU command-line tools, run
`lake build GPFilament GPSignatures GPChallenge GPSolution`, then `scripts/check_statements.sh` and
`scripts/check_axioms.sh`. The first script compares the library and `GPSolution.lean` with `GPChallenge.lean`, term by
term. The second checks that every declaration of `GPFilament`, `GPSignatures` and `GPSolution`, with everything it uses,
depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

[`comparator.json`](comparator.json) is the configuration for Lean's own comparator (`lake comparator`), an independent check
of the two theorems. The workflow [`comparator.yml`](.github/workflows/comparator.yml) runs it on GitHub
when it is started by hand.

## How this was made

The first drafts of the statements and the blueprint were written by OpenAI Codex. The author then revised them with
Claude, approving each change. Most of the Lean proofs were written by OpenAI Codex and reviewed by Claude, and the rest
were written by Claude.
