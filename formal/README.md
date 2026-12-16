# Lean verification of the exact scheduling ratio

The [paper](../paper/manuscript.pdf) gives the analytical argument. The main result is **OnlineScheduling.scheduling** in [Ratio.lean](Ratio.lean). For every positive integer D and every probability space, all four optimal competitive values equal D. The two service models are measurable preemptive execution and whole slots. Each has a deterministic and a randomized value. The input is fixed independently of the random draw.

[Unbounded.lean](Unbounded.lean) proves that no finite uniform factor works for unrestricted positive integer lengths, even allowing a fixed additive constant. [Rate.lean](Rate.lean) gives the optional one-sided finite-family estimate.

| Milestone | Status | Scope |
|---|---|---|
| A | Fully verified | Existence of a legal LRPT selection, fractional comparison and profile induction |
| B | Fully verified | Actual LRPT completion times, stronger weighted comparison, infimum bound and real-time witness |
| C | Fully verified | Two inputs, common prefix, fractional tail inequalities, explicit offline schedules and failure of every deterministic ratio below D with any fixed additive constant |
| D | Fully verified | Arbitrary probability spaces, extended costs, expectation inequality and a fixed losing input for any proposed ratio below D with a fixed additive constant |
| E | Fully verified | Ratio.lean proves all four values. Unbounded.lean rules out a uniform constant with arbitrary additive allowance. |

## Reproduction

Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 are pinned. From formal/ with Elan and Git available, use the normal Lake setup on a fresh machine.

    lake exe cache get
    lake build

To print the reports even if build products are cached, run these after the build.

    lake env lean Profile.lean
    lake env lean Upper.lean
    lake env lean Witness.lean
    lake env lean Tail.lean
    lake env lean Family.lean
    lake env lean Offline.lean
    lake env lean Lower.lean
    lake env lean Expectation.lean
    lake env lean Randomized.lean
    lake env lean Service.lean
    lake env lean Ratio.lean
    lake env lean Unbounded.lean
    lake env lean Rate.lean

The local verification reused a precompiled Mathlib checkout at the pinned revision. The following direct replay was tested on Windows with that toolchain's bin directory on PATH. Set $pkg to the absolute .lake/packages directory containing mathlib and its compiled dependencies. This route requires no network or writes to the shared checkout.

    $out = New-Item -Type Directory -Path ".lake/replay-$([guid]::NewGuid())"
    $env:LEAN_PATH = ((Get-ChildItem $pkg -Directory | ForEach-Object { "$($_.FullName)\.lake\build\lib\lean" }) -join ';') + ';' + $out.FullName
    foreach ($module in 'Profile','Upper','Witness','Tail','Family','Offline','Lower','Expectation','Randomized','Service','Ratio','Unbounded','Rate') {
      lean -o "$out/$module.olean" "$module.lean"
      if ($LASTEXITCODE -ne 0) { throw $module }
    }

All 13 direct invocations exited successfully in order with a fresh output directory. The publication replay used pinned local dependencies. A separate AI-assisted audit rebuilt the original formalization from source before the namespace change. [axioms.txt](../verification/axioms.txt) records all 73 axiom reports. Every entry uses only propext, Classical.choice and Quot.sound, the standard principles of propositional extensionality, choice and quotient soundness. No project axioms or proof placeholders are used. Classical choice picks a fixed legal set for each state and capacity. This is an existence proof, not executable scheduler code.

## Formal correspondence

Names below are in namespace OnlineScheduling, with results concerning one input in OnlineScheduling.Input.

* [Profile.lean](Profile.lean) uses Fin n for arbitrary finite labeled jobs. Picks requires positive residuals, a capacity limit, and full use with longest-first priority whenever an active job is omitted. canPick constructs such a set by induction, adding a greatest remaining candidate. step removes one unit from each selected job. Slot bounds every real service increment and its sum. fractional is equation (1), including both branches of the maximum. dropLevel proves the exact integer decrement above a threshold when all selected jobs exceed it. lrpt proves equality by separating whether an unselected job exceeds the threshold. dominance uses monotonicity of max and subtraction in the induction step.
* [Upper.lean](Upper.lean) takes positive integer sizes at most D, all present at zero, and capacities between one and m. Inputs may have any finite n and m. Allowing n = 0 as well is harmless. online proves equal residuals before slot t for equal capacity histories strictly before t. The selection uses only those residuals and current capacity. remaining and doneBy bound termination by total initial work W. active characterizes the first zero residual. counting and count_le identify the sum of completions with the sum of boundary counts up to W and bound counts by work.
* sampling proves the residual charge for any finite horizon by peeling off one sample and reducing remaining time by one. This avoids floor arithmetic for the comparator. strong and factor prove the two inequalities for sampled observations. observe derives those observations from continuous trajectories, including the last fractional sample via the speed bound. continuousStrong gives sum C(LRPT) at most sum p_j C_j(S). upper uses the defining lower-bound property of the real infimum. competitive applies it to **any nonempty subset** of the trajectory class. No minimizing schedule is assumed.
* [Witness.lean](Witness.lean) proves legal selection and constructs a real LRPT path. piece linearly decreases precisely the selected residuals at rate one. endpoint and localPath ensure agreement at shared boundaries. slope proves global monotonicity and unit speed. witness verifies capacity on every subinterval of a slot and the exact zero set for each job. offlineBound uses this witness for nonemptiness and proves the D bound against the infimum over all trajectories.

## Why the model suffices

Trajectory specifies nonnegative residual functions of real time with the prescribed initial work, nonincreasing and 1-Lipschitz on nonnegative time. The total decrease on each within-slot interval is at most its duration times available capacity. Each residual is zero exactly from its stated real completion time onward. The comparator is unrestricted by online information. Only finite completions need be compared since the LRPT witness is finite.

The earlier trajectory lemmas use a relaxation. For any physical schedule, integrating each job's zero-or-one running indicator gives the per-job bound. Summing gives the capacity bound because at most c jobs run simultaneously. The relaxation can allow fractional sharing. Milestone E explicitly restricts trajectories on both sides of the ratio using [Service.lean](Service.lean).

The preemptive predicate requires a measurable set of busy times per job in each slot. At every time at most c jobs are active. On every half-open subinterval the residual decrease must equal the Lebesgue measure of that job's busy times there. The whole predicate requires a constant rate of zero or one per job throughout a slot. Lean checks inclusion of whole in preemptive, and verifies whole-slot service for the online witness and both offline plans.

The interpretation in terms of labeled machines is a mathematical correspondence outside Lean. A physical schedule gives the busy sets above. Conversely, assign active jobs in increasing index order to distinct available machines. The active set has finitely many possible values per slot, each on a measurable set of times by finite intersections and complements. This assignment therefore remains measurable, and free migration makes changes harmless. No conversion of arbitrary relaxed trajectories to physical schedules is assumed.

## Deterministic lower bound

[Lower.lean](Lower.lean) contains the principal statements. For every positive integer D, real R < D, real b and deterministic rule at D, deterministicOpt gives a nonempty finite input I with

    total(rule(I)) > R * opt(I) + b.

Here opt is the infimum over all modeled trajectories. The more general deterministicLower proves the same claim for any offline class containing the two explicit schedules on each adversarial pair. This additional statement matters because a lower bound against a relaxed infimum alone could be too weak for physical schedules. The two schedules run contiguous whole slots and use no more than the available capacity. Their inclusion in the physical offline class follows by assigning each active job to a distinct available machine in each slot. As for the upper bound, this last interpretation uses no formal machine labels.

* [Family.lean](Family.lean) defines Rule over all finite sizes with D fixed. Its causal field requires equal boundary residuals for equal known job data, machine count and past capacities. This is necessary for a deterministic no-lookahead policy. It can allow extra information within slots if the boundary states still agree. Proving impossibility in this larger class suffices. A policy that fails to finish on an input already fails any finite guarantee there. The formal domain includes the empty job set, which can always be handled by the empty trajectory. The counterexample is explicitly nonempty. The slotwise definition in Lower.lean checks the LRPT witness against the same Rule fields.
* Family uses T = D - 1, k positive, and a finite equivalence labeling k long jobs and T batches of k unit jobs. The machine count is the known capacity ceiling Dk. On B it need not be reached. The prefix is [0,T), then A has one full slot and a serial tail while B goes straight to a serial tail. common proves equality of the two boundary states at T.
* [Tail.lean](Tail.lean) proves the two area estimates by finite sums. interval telescopes the slot capacities and serial adds the last fractional slot. For weights 0 ≤ wᵢ ≤ min(L, residualᵢ(a)), all jobs completing by Cᵢ have combined weight at most Cᵢ when one machine remains from a onward. Take the service interval ending at max(a,Cᵢ) to cover earlier completions too. Charge each ordered pair's product to the later completion. Allowing ties to count twice gives (Σwᵢ)² ≤ 2Σᵢ wᵢ Σⱼ₍Cⱼ≤Cᵢ₎ wⱼ ≤ 2L Σᵢ Cᵢ.
* shortWork identifies P = Dk − Y, where Y sums residuals at T capped at one per job. lowerA uses the prefix capacity and the one-unit limit per job in the recovery slot to leave at least P work. It applies tail with weights equal to residuals at D and L = D. lowerB uses the capped residuals at T and L = 1. This proves (2) and (3) for real preemption times, including idling.
* [Offline.lean](Offline.lean) constructs trajectories from integer start times and durations. Each job runs at full speed on a single contiguous interval. loadA and loadB check concurrency. planA starts long jobs at zero and short jobs at T. planB runs the T batches first, then long job i at T + Di for i starting at zero. costA and costB evaluate the sums. Only the costs of the witnesses are equalities. optA and optB are inequalities.
* In Lower.lean, combine completes the square. For any w ≥ 0 the two costs satisfy w(Dk)² ≤ (w+1)(2wD costA + 2 costB), using the shared prefix. For 0 ≤ R < D choose w = (R+1)/(D−R). Substituting the two hypothetical guarantees with the offline witness costs would leave a gap Dk² − Lk − E ≤ 0 with fixed coefficients L,E. large_instance chooses a natural k > max(1,L+|E|) and proves the opposite strictly. This replaces the limit argument with an explicit finite contradiction. fixed_pair chooses k before the rule. The losing branch can depend on the deterministic rule. Negative R is handled by comparison with zero. Expectation.lean integrates this inequality over the tape law.

## Randomized lower bound

[Randomized.lean](Randomized.lean) proves randomizedLower for any offline class admitting the two feasible schedules, and randomizedOpt for the full trajectory infimum. For every positive integer D, real R < D, real b and randomized rule g, some fixed nonempty input I satisfies

    E[cost(g,I)] > max(0, R * OPT(I) + b).

The maximum comes from converting the threshold with ENNReal.ofReal. For a negative threshold this is stronger than required. The expectation uses Mathlib's nonnegative Lebesgue integral, so it may be infinite.

### Information and probability

[Expectation.lean](Expectation.lean) accepts any probability space. A tape is one sample from that space, shared across counterfactual inputs. Only the cost on each fixed input must be almost everywhere measurable. A completed run supplies a trajectory. An unfinished run has cost infinity. The rule need not terminate almost surely or have a finite moment. No discrete support, independence between runs, or measurability of a distribution on the space of all policies is assumed.

RandomRule.causal compares residuals at boundary t for two inputs with identical job data, machine count and capacities on slots strictly before t. It applies almost surely when both runs complete. This is a necessary condition, so the class may include more rules than physical online algorithms. The null set may depend on the input pair and t. No simultaneous intersection over all inputs is used.

* fromHistory derives that condition when the boundary state is obtained from job data, machine count, the finite revealed history and tape. A scheduler can use new coins adaptively because the tape can contain its entire random source. Current capacity affects service starting at t, never the residual on arrival at t. Internal state need not be observable. The formal adapter takes agreement with the scheduler's boundary observations as its interface, without formalizing machine-level executions.
* onTape embeds tape-indexed deterministic rules with measurable costs. pureCost checks that a constant rule retains its original cost in expectation.

### Why one input loses in expectation

For fixed k and w ≥ 0, combinePair in [Lower.lean](Lower.lean) needs only the common boundary state of two trajectories. With α = (w+1)w(2D) and β = 2(w+1), tapeBound proves almost surely

    w(Dk)² ≤ α cost(A) + β cost(B).

For w positive, a failed run makes the right side infinite. At w zero the left side vanishes. expectedBound integrates the inequality using monotonicity and additivity. This avoids needing separate measurability or moment bounds for the intermediate prefix statistic. The inequality holds with both costs replaced by their expectations.

expectedGap and randomPair then use the same finite k and w from large_instance as in Milestone C. Both expected guarantees together would contradict the integrated inequality. The order is important. D, R and b determine the candidate pair before the probability law or algorithm is supplied. Given the algorithm and its law, one of these inputs violates the expected guarantee. The branch choice never uses a sampled tape. A disjunction of pointwise failures alone would not prove this. The offline comparison and the extension to negative constants use compare_plan and nonnegative truncation.

## Combining the bounds

### Exact values

[Ratio.lean](Ratio.lean) defines worst as the extended nonnegative supremum of the cost divided by benchmark over all positive job counts and all inputs at the specified D. Machine count and availability range over the data of Input. benchmark is the real infimum of completion costs for the chosen offline class. benchmark_pos proves that this denominator is positive since each nonempty instance has a job requiring at least one unit. The LRPT witness ensures a finite feasible cost. Using extended values for the ratios allows unbounded suprema.

detValue and randValue take infima over rules satisfying Legal and RandomLegal respectively. These predicates require the chosen service model and agreement of the full residual path during a slot for identical job data, machine count and capacity histories through that slot. For random rules this comparison is almost sure for each fixed input pair, on completed runs. Failed runs already cost infinity, so a positive failure probability on any input precludes a finite guarantee. Deterministic rules that fail on any input likewise cannot improve the finite optimum. lrptLegal proves full-slot agreement from the online recurrence and current capacity. pureLegal lifts a deterministic policy to any tape law.

For any schedule class containing all whole-slot schedules, worst_le_iff converts a proposed finite upper bound into pointwise cost inequalities. lrptUpper supplies the upper bound. For detLower and randLower, a supremum strictly below D would admit a finite real number R strictly between the supremum and D. The corresponding lower theorem at additive constant zero contradicts that pointwise bound. exactDet and exactRand take infima. scheduling specializes them to both explicit service classes. The statement holds for every choice of tape law, so choosing that law as part of the algorithm cannot change the value.

### Unrestricted lengths

In [Unbounded.lean](Unbounded.lean), noUniformConstant chooses a positive integer D above a proposed factor R. For any real additive allowance b, every rule at that D fails on some nonempty input. unboundedDet and unboundedRand negate uniform guarantees even if the rule and, in the random case, the entire probability space can be chosen anew for each D. An algorithm for unrestricted integer lengths could be restricted to each such D simply by ignoring the announced bound. Both whole_covers and preemptive_covers discharge the class assumption.

### One-sided rate

[Rate.lean](Rate.lean) uses the same pair with w = √k. For every k ≥ 1, quantitative bounds the larger of the two expected ratios from below by

    max(0, D − C(D)/√k),   C(D) = D + 2(2D³ + D² + 2D) + 1.

rateGap proves the finite algebraic contradiction for nonnegative proposed thresholds and ratePositive checks the coefficient. The deterministic statement follows by pureCost. This is an alternative explicit coefficient for the reviewed order estimate. It does not assert a matching gap or formalize the manuscript's particular positive-part numerator.
