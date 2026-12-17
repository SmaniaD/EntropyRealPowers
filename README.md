# Monotonicity of entropy and density of hyperbolicity for real critical orders

[![Verify](https://github.com/SmaniaD/EntropyRealPowers/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/SmaniaD/EntropyRealPowers/actions/workflows/verify.yml)

**Daniel Smania** · December 16, 2026

* [**Read the manuscript (PDF)**](docs/pdf/entropy-and-hyperbolicity-real-powers.pdf) · [LaTeX source](docs/entropy-and-hyperbolicity-real-powers.tex)
* [**Read the guide to the four Lean statements (PDF)**](docs/pdf/reading-the-lean-statements.pdf) · [LaTeX source](docs/reading-the-lean-statements.tex)

This repository contains the analytic proof and its formalization in Lean 4 with Mathlib.
For a fixed real number $\ell>1$ we study
$f_c(x)=|x|^\ell+c$. The parameter is the critical value $c$.
The entropy on bounded orbits is nonincreasing as $c$ increases, and
the hyperbolic parameters form an open dense subset of the real line.

## AI disclaimer

I used artificial intelligence extensively in the discovery of the mathematical arguments,
the writing of the manuscript and the construction of the Lean proofs. Apart from my
edits to this disclaimer and to the section on the use of AI, I did not write a single
line of this paper, including its proofs. I wrote no part of the Lean formalization.

My own contribution consisted primarily in formulating the mathematical questions, suggesting
approaches, critically examining intermediate arguments and directing the research.
I also took particular care to make the bibliography as comprehensive as possible,
covering both earlier results and work on related problems. I personally
checked the four formal statements in [`Statements.lean`](EntropyRealPowers/Statements.lean)
against Theorems 1.1–1.4. I take full responsibility for the contents of this paper and the
accompanying Lean repository at <https://github.com/SmaniaD/EntropyRealPowers>.

I have not read the entire analytic proof. I read only the argument that reduces
the two main results to Theorem 5.2, which I regard as the heart of the
proof. The methods used to prove this theorem are fairly elementary, but the induction
in Parts 3–5 is intricate and difficult for a human reader
to follow. I therefore had all 70 numbered results in this paper stated and proved in Lean.
We can only hope that someone will eventually find a more illuminating proof of Theorem 5.2.

This paper contains complete analytic proofs of both main results. I believe,
however, that human readers will find it most useful as a companion to the formal
proofs in the Lean repository. It describes the strategy of the proof and explains
how both results follow from Theorem 5.2. A [detailed account of the use of AI](docs/entropy-and-hyperbolicity-real-powers.tex#L7566)
begins on page 115.

## Where to start

Start with [Statements.lean](EntropyRealPowers/Statements.lean) to
read the four introductory theorems with all the definitions written
out. This file imports only Mathlib. The
[reading guide](docs/pdf/reading-the-lean-statements.pdf)
explains each of the four statements line by line, with examples.
Its appendix pairs each theorem from the paper with its full Lean declaration.
[StatementProofs.lean](EntropyRealPowers/StatementProofs.lean) proves
those exact propositions from the analytic and dynamical estimates.
[Main.lean](EntropyRealPowers/Main.lean) gives the two main results
in the notation of the proof. The [proof index](ProofIndex.md) places all 70 numbered
statements of the manuscript beside the corresponding Lean declarations.
Each row links to the relevant lines in both sources.
The [guide to the historical introduction](HistoricalIndex.md)
covers the additional calculations, including the determinant formula
and the infinite series for parameter derivatives.

## Citation and licenses

To cite the paper or its formalization, use the metadata in [CITATION.cff](CITATION.cff).

Daniel Smania. [*Monotonicity of entropy and density of hyperbolicity for $|x|^\ell+c$ with real critical order $\ell>1$*](docs/pdf/entropy-and-hyperbolicity-real-powers.pdf).
Manuscript, December 16, 2026.

* The Lean code, including the excerpts in the reading guide, is licensed under the [Apache License 2.0](LICENSE).
* Manuscript ([LaTeX source](docs/entropy-and-hyperbolicity-real-powers.tex) and [PDF](docs/pdf/entropy-and-hyperbolicity-real-powers.pdf)) — © 2026 Daniel Smania. All rights reserved.

## Automated verification and PDFs

The [PDFs](docs/pdf/) and [LaTeX sources](docs/) are part of the repository.
For reports on a particular commit, open its successful
[Verify run](https://github.com/SmaniaD/EntropyRealPowers/actions/workflows/verify.yml).
GitHub Actions retains two artifacts for 14 days. The `documents` artifact
contains the PDFs built during that run. The `verification` artifact contains
the axiom report and the result of the kernel check. Both names include the
commit hash.

[GitHub Actions](.github/workflows/verify.yml) runs on pushes to `main`,
version tags beginning with `v`, pull requests and manual runs.
One job builds the proofs from source and runs both checks below.
It fetches compiled dependencies from the Mathlib cache and fails
if the build changes any tracked file. A separate job typesets the
paper and the guide and checks the final logs for unresolved references,
duplicate labels and missing characters. It also checks for Type 3
fonts, checks that the four LaTeX statements and condition (1.5) match the
manuscript, and compares the four Lean statements extracted from the PDF appendix
with the Lean source, ignoring differences in spacing. The workflow
has read-only access to the repository and never pushes a change.

To compile and check both PDFs locally, run `bash scripts/build-docs.sh` from
the repository root. The results are in `build/`. To refresh the copies in
`docs/pdf/` after editing either source, run `bash scripts/build-docs.sh --update-pdfs`
and commit the updated PDFs with the sources.

The build requires
latexmk, pdfLaTeX, LuaLaTeX, the full CM-Super font collection,
Libertinus, DejaVu Sans Mono and the Poppler tools `pdffonts` and
`pdftotext`.
The workflow lists the packages used on Ubuntu.

## Build and check

The project uses Lean `v4.37.0` and Mathlib `v4.37.0` at commit
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The toolchain and the
dependency revisions are recorded in [lean-toolchain](lean-toolchain),
[lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json).
With Elan installed, run the following commands from the repository root.

```sh
bash scripts/fetch-mathlib.sh
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env lean --run Replay.lean
```

The first command asks Mathlib for the modules imported by the
library and their dependencies. Skip this step if they are already available.
The second command builds the library and treats warnings as errors.
The [audit](Audit.lean) imports the resulting library,
prints the axioms of the main theorems and checks every declaration in
the project. It fails on an axiom outside `propext`, `Classical.choice`
and `Quot.sound`. It also checks that the main import includes every
library module and that the theorem links in the index refer to the
declared modules. It compares every numbered Lean excerpt in the reading
guide with the corresponding lines of the four statements, both in the
explanations and in the uninterrupted copies at the end.
The manuscript is required. The audit also checks the number,
title and position of each result against the manuscript.
The guides below explain the mathematical correspondence.

### Checking the declarations again with the kernel

For an additional check, run `lake env lean --run Replay.lean` after
`lake build`. [Replay.lean](Replay.lean) reads the compiled files as
data. It starts from an environment containing only the external imports
and adds the project declarations in dependency order. It uses
`Lean.Kernel.Environment.replay`, the same Lean kernel operation as
`leanchecker`. Loading the external imports once allows the whole
library to be checked in a single session.

A theorem generated in two files is counted once if the complete
declarations agree, including the proofs. Lean generates separate
executable versions of some recursive definitions and constructor indices.
The checker keeps each logical definition and excludes its executable
companion from the environment used for proofs. For a constructor index
it also checks the exact implementation that reads the constructor tag.
It reports both counts. This is a second pass with Lean's own kernel.

### Link check after edits to the manuscript

The audit is read-only by default. When a change in paragraph length
moves the results to different lines, the following command updates
just the TeX line numbers in [ProofIndex.md](ProofIndex.md).

```sh
REAL_POWERS_REFRESH_LINKS=1 lake env lean Audit.lean
```

Run this from the package directory after building the library. The audit
reads the manuscript from `docs/` and checks the titles, numbers and order
of the statements and all the Lean links before writing.
If a theorem has changed, compare its hypotheses and conclusions with the
Lean declaration. The line check does not compare mathematical meanings.

## Reading the statements independently

The [LaTeX source of the guide](docs/reading-the-lean-statements.tex)
contains the code excerpts and can be compiled on its own. Run LuaLaTeX
twice to resolve the references and table of contents. Pages 2–3 explain
the entropy and lap count, pages 4–6 attraction and expansion, pages
7–8 the two derivatives in the transversality formula, and pages
9–11 the choice of the moving preimage. Pages 12–15 each show one theorem
as stated in the paper, followed by its notation and the complete Lean
declaration. The equations keep their numbers from the paper. Links in
the footers lead from the commentary to the corresponding theorem, and
each appendix page links back to the explanation.

To work with any one of the four blocks on its own, start a new Lean file
in this package with these lines and paste the block below them.

```lean
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Dynamics.TopologicalEntropy.Subset
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Function Set Filter Topology
noncomputable section
```

For example, after pasting the last block, `#print Theorem1_4` displays
the whole proposition. The namespace prefix `RealPowers.Statements` is
needed only when using the definitions in the original module.

[GuideExamples.lean](EntropyRealPowers/GuideExamples.lean) verifies the
two laps at $c=0$, the two quadratic escape examples and both derivatives
at $c=-1$. It also proves that arbitrarily small admissible distances
can be chosen at arbitrarily large depths and that the speed estimate
implies $s'(c_0)<0$.

To check the syntax and types of all four propositions before building the
proofs, run `lake env lean EntropyRealPowers/Statements.lean` after fetching
the Mathlib cache. Each proposition includes the hypothesis on the order
and all its quantifiers. It is possible to read the definitions in Lean
without importing any of the proof modules. The audit checks both the
imports and the types of the proofs, including the independence of
`StatementProofs.lean` from `Main.lean`.

```lean
import EntropyRealPowers.Statements

#print RealPowers.Statements.Theorem1_1
#print RealPowers.Statements.Theorem1_2
```

The following examples check that the proofs have precisely these types.
The proofs use the return estimates and the entropy and density arguments
directly. Neither of these two imports requires `EntropyRealPowers.Main`.

```lean
import EntropyRealPowers.StatementProofs

open RealPowers.Statements

example : Theorem1_1 := monotonicity
example : Theorem1_2 := hyperbolicity
example : Theorem1_3 := transversality
example : Theorem1_4 := speed
```

## Using the results

```lean
import EntropyRealPowers

open RealPowers Set

example {ℓ c₁ c₂ : ℝ} (hℓ : 1 < ℓ) (hc : c₁ < c₂) :
    entropy ℓ c₂ ≤ entropy ℓ c₁ :=
  entropy_antitone hℓ hc.le

example {ℓ : ℝ} (hℓ : 1 < ℓ) :
    Dense {c : Icc (-aStar ℓ) (cPlus ℓ) | AttractingParameter ℓ c} :=
  (density_of_hyperbolicity hℓ).attracting_dense

example {ℓ : ℝ} (hℓ : 1 < ℓ) :
    IsOpen {c | Hyperbolic ℓ c} ∧ Dense {c | Hyperbolic ℓ c} :=
  hyperbolic_open_dense hℓ
```

Both main results take only the hypothesis `hℓ : 1 < ℓ`. The exponent
has type `ℝ` throughout. To inspect a bundled statement, use `#print`
on its predicate, for example `#print RealPowers.DensityOfHyperbolicity`.

| Result | Where to start | What the statement includes |
| --- | --- | --- |
| Theorem 1.1 | [`monotonicity_of_entropy`](EntropyRealPowers/Main.lean) | The whole parameter line, the two constant ranges and the comparison of each lap count |
| Theorem 1.2 | [`density_of_hyperbolicity`](EntropyRealPowers/Main.lean), [`DensityOfHyperbolicity`](EntropyRealPowers/Density.lean) | Relative openness and density of attraction, openness and density including escape, and both uniform expansion estimates |
| Theorem 1.3 | [`transversality_at_period`](EntropyRealPowers/CriticalPeriod.lean) | Nonzero denominators, the full polynomial inequality on $[0,1]$ and the parameter derivative ratio |
| Theorem 1.4 | [`preimage_speed_at_parameter`](EntropyRealPowers/MovingPreimage.lean), [`speed_of_preimages`](EntropyRealPowers/AnalyticResults.lean) | Arbitrarily small distances and the bound for every admissible preimage, including any continuous representative of its local continuation |

## Which function is differentiated?

The pair $(s_0,d)$ at $c_0$ specifies the branch. The predicate
[`Preimage ℓ c₀ s₀ d`](EntropyRealPowers/Orbit.lean) is exactly (1.5).
The original point is $x_0=s_0+c_0$. Its first visit to zero occurs at
time $d-1$. We record its signs before that visit and keep them fixed.
The last line below shows the distance as a function of the new parameter.

```lean
import EntropyRealPowers.MovingPreimage

open RealPowers
variable (ℓ c₀ s₀ c : ℝ) (d : ℕ)
#check movingDistance ℓ c₀ s₀ d c
```

In $s(c)=x(c)-c$, only the final argument of `movingDistance` varies. The theorem
[`Statements.speed`](EntropyRealPowers/StatementProofs.lean) gives the
existence, uniqueness and estimate in a single statement.
[`Preimage.distance_spec`](EntropyRealPowers/MovingPreimage.lean)
gives the initial value, analyticity, persistence of the strict
inequalities and the equation of the inverse branch.
`Continues.distance_eq` proves equality on a neighborhood for every
other continuous choice through the same point. This is the local
uniqueness used in Theorem 1.4.

## Reading the proof

* [The sign and the induction](InductionIndex.md) explains the two
  coordinates, the return sums, the first meeting and the simultaneous
  induction on the length and the period.
* [Entropy and laps](EntropyIndex.md) follows the preimages through a
  change of parameter. It connects the separated-set definition with
  Mathlib's `Dynamics.coverEntropy`. The value on the empty set is zero.
* [Attraction, expansion and return sums](DensityIndex.md) explains the
  exceptional parameters, the quotient at a change of return time and
  the case of a positive suffix.
* [Comparison of inverse branches](ComparisonIndex.md) covers the
  tangent and chord estimates, the partner of a negative cycle, the
  three multiplier ranges and the distortion along a chain.
* [The last meeting](LastIndex.md) explains why a chain with minimal
  last period would have to admit a further splitting.

For concrete calculations, [ShortOrbits.lean](EntropyRealPowers/ShortOrbits.lean)
proves uniqueness of the distance at depths one and two, gives the two
limits at the collision at $c=-1$, and computes the period-three polynomial.
[ReturnExamples.lean](EntropyRealPowers/ReturnExamples.lean) identifies
the minima in the four-step example of Section 7 and exhibits the common
factor of the two-turn quotient from Section 8.
[Quadratic.lean](EntropyRealPowers/Quadratic.lean) and
[FiveSteps.lean](EntropyRealPowers/FiveSteps.lean) construct the
five-step example of Section 9 and locate its first meeting.
[SignedExamples.lean](EntropyRealPowers/SignedExamples.lean) computes
the signed inverse and the partner for a quadratic fixed point.
[LogRemainder.lean](EntropyRealPowers/LogRemainder.lean) gives the six-term
bound used for checking numerical constants by hand.

The library is organized by mathematical dependencies. A theorem with
an explicit input from a later section isolates one implication of the
proof. [Induction.lean](EntropyRealPowers/Induction.lean),
[AnalyticResults.lean](EntropyRealPowers/AnalyticResults.lean) and
[Main.lean](EntropyRealPowers/Main.lean) supply those inputs in sequence.
