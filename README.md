# Optimal Competitive Ratios for Preemptive Online Scheduling with Bounded Processing Times and Variable Machine Availability

**Hexagon preprint** · [hexagon:2612.03023v1](https://hexagonmath.org/2612.03023v1) · [PDF](https://hexagonmath.org/pdf/2612.03023v1) · 16 December 2026

[Repository PDF](paper/manuscript.pdf) · [LaTeX](paper/manuscript.tex) · [Principal theorem](formal/Ratio.lean) · [Verification guide](formal/README.md) · [Finite certificates](computational/README.md)

All jobs are known at time zero. At each integer time the scheduler learns how many identical machines are available for the next slot, with no advance notice of later changes. How much does knowing the future help when the objective is total completion time?

**For positive integer lengths at most D, the optimal competitive ratio is exactly D.** The supremum ranges over arbitrary finite job sets and machine counts. The answer is the same for deterministic scheduling and for randomized scheduling against an oblivious adversary, with either whole-slot service or arbitrary real-time preemption and migration.

Running the longest remaining jobs for one slot achieves the upper bound. Two inputs with identical opening capacities force the lower bound even with only lengths 1 and D. No uniform constant works without a length bound. The [research record](PROVENANCE.md) describes the connection to Schwarz's two-length construction and the limits of the priority search.

## Reproduce

With Lean's Elan toolchain manager and Git installed, run from the repository root in a shell with network access for the initial dependency fetch.

    cd formal
    lake exe cache get
    lake build

The [locked dependencies](formal/lake-manifest.json) accompany Lean 4.36.0. The [formal guide](formal/README.md) also gives the tested direct replay from a compiled cache. The main result is `OnlineScheduling.scheduling`. The [axiom reports](verification/axioms.txt) and [audit record](verification/correspondence-audit.md) describe its scope.

In a separate shell from the repository root, check the seven deterministic whole-slot games with Python 3.10 or later.

    cd computational
    python check.py
    python -m unittest -v test_within_slot

The [computational guide](computational/README.md) covers policy synthesis, minimax enumeration and interpretation. No finite game is an assumption of the general theorem.

## What was checked

Lean verified the central theorem and the identified corollaries within the documented model. Two independently reviewed arguments remain in prose. One translates measurable job-service sets to and from labeled machine assignments. The other relates real online algorithms to the formal policy classes. The manual bound and the Lean bound use different explicit constants for the same one-sided order. The finite-game software and the manuscript as a whole are outside the Lean claim.

The [proof snapshot](https://github.com/michaelhaislip/online-scheduling/tree/35382e888e4a9617c6da425492f8417f206d2f1f) identifies the exact sources cited in the manuscript.

## Attribution and reuse

Michael Haislip initiated and coordinated the investigation and controls publication decisions. OpenAI Codex and Anthropic Claude contributed to discovery, proofs, review, formalization, verification and writing. The [contribution statement](CONTRIBUTIONS.md) distinguishes the roles. The reviews were AI-assisted and do not constitute human peer review.

See [CITATION.cff](CITATION.cff) and [BibTeX](citation.bib). The [license allocation](LICENSE) is CC BY 4.0 for the manuscript, documentation and original data, MIT for code and Lean sources, and CC0 for original factual metadata. External materials retain their own terms.
