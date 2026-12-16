# Provenance of the scheduling result

## Development on 16 December 2026

1. The investigation began with the online availability problem in Ulrich M. Schwarz's 2010 dissertation. The original deterministic whole-slot minimax search considered the two-length family and the earlier example of Diedrich and Schwarz. An independent implementation produced matching online policies and adversarial strategies. The [computational supplement](computational/README.md) retains these programs and witnesses.
2. An initial integral-slot argument used longest-first residual dominance to bound total completion time and extended the two-length construction to a general integer D. The next revision allowed arbitrary preemption. It replaced the count of completed short jobs by total short-job service and used an upper bound on the offline recovery cost. [Analytical review records](verification/analytical-reviews.md) explain the changes and correct two statements in the first review.
3. Formal verification proceeded through residual dominance, the upper bound, the deterministic lower bound, the randomized lower bound and the combined theorem with corollaries. An independent AI-assisted rebuild and [correspondence audit](verification/correspondence-audit.md) reported no substantive discrepancies. This was not external human peer review.
4. The publication transfer isolated scheduling materials, committed a dependency lock and mechanically renamed the Lean package and namespace. It preserved proof text modulo naming and line endings. The [publication proof snapshot](https://github.com/michaelhaislip/online-scheduling/commit/35382e888e4a9617c6da425492f8417f206d2f1f) contains the replayed sources, dependency revisions, certificates and review summaries. The manuscript uses those files. The computational regression test's introductory comment now refers to the manuscript.

## Historical scope

The [2007 paper](https://doi.org/10.1007/978-3-540-74466-5_23) gives the 8/7 example. The [2009 survey](https://doi.org/10.1007/978-3-642-02094-0_3), Theorem 3 on printed page 55, states the lower bound of two. Its reference 61 is the unpublished *Scheduling algorithms for random machine profiles* by U. M. Schwarz and F. Diedrich. That manuscript could not be examined. [Schwarz's dissertation](https://nbn-resolving.org/urn:nbn:de:gbv:8-diss-51473), Theorem 2.2.1, gives the two-pattern construction used here at D = 2.

The residual argument draws on established variable-profile and makespan work, including Liu and Sanlaville, Albers and Schmidt, and Schwarz. The examined literature did not supply the matching general result under the stated assumptions. No claim of first discovery is made. See [bibliographic records](paper/references.bib).

Public review files are edited accounts. Personal labels, local file locations and unrelated investigations have been omitted. The earlier research history remains separately preserved. No earlier exploratory repository or private correspondence is needed to check the released proofs.
