# Formalization progress

Started 8 September 2026. Mode: VERIFICATION of the frozen manuscript.

The scope is the finite simple graph theorems in `paper/main.tex`. Vertex sets
may be empty; roots may be disconnected or contain triangles. The only extra
hypotheses are the explicitly named cubic triangle-free equality case.

## Headline obligations

| Declaration in Challenge | Manuscript result | Lean proof status |
|---|---|---|
| `Tuza.lineGraph_satisfiesTuza` | Theorem 1.1: every finite simple line graph | Proved; transitive axiom audit passed |
| `Tuza.totalGraph_satisfiesTuza` | Theorem 1.2: every finite simple total graph | Proved; transitive axiom audit passed |
| `Tuza.lineGraph_factor_sharp` | Sharp factor two, witnessed by a four-leaf star | Proved by kernel reduction of the explicit finite witness |
| `Tuza.cubic_triangleFree_total_parameters` | Corollary 1.3: τ = ν = 5n/2 | Proved; transitive axiom audit passed |

All four advertised proofs now compile. `scripts/CheckReady.lean` passes and
finds only `propext`, `Classical.choice` and `Quot.sound` in each headline.
The expanded [42-theorem axiom audit](completion-axiom-audit-2026-09-08.txt)
also passed. The [statement audit](statement-audit.md) describes the precise
scope, empty/disconnected cases and the shared-definition trust boundary.
Palomar's external Comparator check and both Lean and NanoDa replay passed for
all four declarations at submitted commit `82f6bb5195653b60ee05ad5c662faf4d3bae7667`.
The subsequent Challenge-rendering check failed before editorial review.
See [the submission record](palomar-submission.md) for the evidence and blocker.

The 11 September manuscript revision follows the actual proof constructions.
Its [proof alignment audit](proof-alignment-2026-09-11.md) includes the exact
finite certificates, the total-cover arithmetic and the cubic Hall argument.
The former orientation refinement is preserved separately as informal work.
The September retry also ended in a rendering failure; it is not active.

## Publication review, 8 October 2026

The current manuscript retains the four exact headline claims. A skeptical
proof pass accepted the paper's arguments, including the odd Eulerian seam,
total-cover arithmetic, Hall assignment and all 328 finite-base triangles.
The literature pass found no earlier full-scope headline statement, but added
explicit Guruswami/Hanaka--Kobayashi--Sone coloring attribution and direct
Sebő-via-Munaro credit for the finite bases. This is not novelty certification.

Lean and Mathlib now both use 4.35.0-rc4, with Mathlib pinned at
`1f414401f69059aa7eead47b53ee40bd38455eeb`. All committed Lean sources use
the module system. Incidence-finset repairs in three proof modules adapt implicit
arguments; they do not alter the proof constructions. Audit scripts import
the defining modules' proof bodies explicitly so theorem-kind checks remain
meaningful under the new module system.

Validation passed: the 1,333-job project build, separate Challenge build,
four-target readiness check, 42-theorem axiom audit, exact exported-statement
comparison using Lake's comparison and axiom routines, fresh Lean replay and
NanoDa replay. The copied definition bodies remain identical. The 9-page PDF
has been rebuilt and visually reviewed. See the
[publication audit](publication-review-2026-10-08.md) for evidence and limits.

The [new reusable full-preflight workflow](../.github/workflows/palomar-preflight.yml)
passed on published commit `33a75de51646668b1058c8d505e0b8d0d16bead4` with
no errors or warnings. After the author approved the exact submission tuple,
Palomar accepted intake `137519rx0911` at 16:37:52 UTC on 8 October.
[Registry verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/37810306541)
passed. All three subsequent Challenge-rendering attempts failed at the
`literate` stage; the submission entered `verification-error` at 18:38:29 UTC
on 8 October, confirmed by the authenticated status API on 9 October.
No review or registration was produced. The failure matches the open
[Lean 4.35.0-rc4 renderer issue](https://github.com/PalomarRegistry/PalomarSubmission/issues/161),
but its underlying import error has not been reproduced for this repository.
No registration consent has been given. The
[submission history](palomar-submission.md) records the current intake.

## Dependency plan

1. Freeze finite triangle, edge-packing and edge-cover semantics; prove that
   explicit compatible witnesses imply the numerical inequality and that any
   packing is no larger than any cover.
2. Define total graphs, retain Mathlib's line graphs, prove unique wedge
   ownership and the complete triangle classifications.
3. Formalize complete-graph packing constructions and their even-order slack.
   Arithmetic identities alone do not discharge this obligation.
4. Construct the balanced edge coloring, including the single odd Eulerian
   seam per connected component. Prove all parity and component facts.
5. Combine local witnesses into genuine disjoint global packings and covers;
   prove the three seam-repair branches and the two headline inequalities.
6. Prove cubic equality and sharpness. The cubic proof and revised manuscript
   use Hall's theorem and an incident-edge assignment. The historical general
   orientation refinement is now a separate informal note outside this paper.
7. Compare the exact Challenge/Solution declarations, replay the proofs, audit
   source alignment, complete the Palomar review process and obtain the
   author's decision on registration.

The initial milestone has a standalone project with compiled finite-graph
definitions, certificate lemmas, graph operators, the unrestricted line-graph
triangle classification, unique wedge ownership, clique parity identities,
the monochromatic-edge triangle cover and the sharpness witness. Fixed
representation checks cover `K_4`, the empty total graph, a single-edge total
graph and the line graph of a triangle. Every remaining universal proof is
initially listed above rather than replaced by a stub theorem in Solution.
The completion campaign has now supplied the previously missing proofs.

Total-graph bridge construction, forced bridge identification for two original
vertices and the incidence-triangle construction also compile.

## Validation of the initial milestone

- `lake build`: passed for all implemented modules and Solution.
- `lake build Challenge`: passed with exactly four deliberate statement-hole
  warnings. Those declarations are not imported by Solution.
- `lake env lean scripts/Audit.lean`: 24 named proofs passed the axiom check;
  only `propext`, `Classical.choice` and `Quot.sound` were found. The
  [recorded output](axiom-audit-2026-09-08.txt) identifies each checked theorem.
- `lake env lean scripts/CheckReady.lean`: correctly failed on the two universal
  inequalities and cubic equality, while accepting the sharpness proof. See
  [the readiness output](readiness-check-2026-09-08.txt).
- Metadata passed the upstream v0.4 JSON schema. The copied Challenge
  definitions, four target declarations, statement size and absence of
  Challenge imports/proof holes in the implementation were checked.
- Copied manuscript, bibliography and PDF hashes match the frozen source.

These initial checks are historical; the earlier failed readiness output
documents the scaffold at the initial commit. The completion build and
four-target readiness/axiom checks now pass. Subsequent Palomar intake,
dependency repair and external verification status are recorded in
[the submission history](palomar-submission.md).

## Trust boundary

Ordinary Lean compilation checks proof terms using its kernel. Tactics are
proposal tools. Challenge holes have no evidential status. No claim of
Comparator or NanoDa replay is made until those tools have actually passed.
Statement alignment and novelty remain distinct from kernel checking.

The parent conjecture's closure status is unchanged by packaging or by proving
proper-special-class results. This project certifies the manuscript's scope.

## Performance

Use the installed Lean release and existing Mathlib cache. Initial whole-Mathlib
import dependency scanning was too broad; imports were narrowed to graph,
finite-set and required tactic modules. No exhaustive graph search is used;
the finite clique induction bases are checked from explicit certificates.
Build only changed modules during
development, then check the small standalone project at an integration point.
The first narrowed definition build took 89 seconds; subsequent changed-module
builds generally took about 12–29 seconds. The finite clique certificates use
an explicitly bounded list decider, avoiding enumeration over every subset
of the ambient vertex type; see [the clique verification note](clique-verification.md).
Whole-machine physical RAM stayed below 25 GiB in the recorded completion
samples, within the 54 GiB limit. Local dependency-cache reuse is ignored build state;
the tracked manifest contains public Git URLs and full commit pins.
