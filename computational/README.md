# Finite deterministic scheduling games

These are whole-slot games. All jobs are present at zero, current capacity ranges from one to the machine count, preemption is free at boundaries, and the deterministic scheduler sees no future capacity. Each balanced case has 2k machines, k unit jobs and k jobs of length two. The first row is the separate example of Diedrich and Schwarz (2007).

| Unit jobs | Two-unit jobs | Machines | Two-pattern lower bound | Exact game value |
|---:|---:|---:|---:|---:|
|1|2|3|—|8/7|
|2|2|4|11/10|9/8|
|3|3|6|13/12|23/20|
|4|4|8|8/7|19/16|
|5|5|10|23/20|17/14|
|6|6|12|7/6|31/25|
|7|7|14|17/14|88/71|

The fourth column evaluates the two patterns from Schwarz (2010), Corollary 2.2.8. A larger exact value reflects the adversary's additional continuations. These numbers do not establish the general theorem or fractional finite-instance values. The value drops by 1/1775 from k = 6 to k = 7.

## Check the archived strategies first

Run from this directory with Python 3.10 or later and assertions enabled. No external packages are needed.

    python check.py
    python -m unittest -v test_within_slot

Compare the first command with [the recorded output](../verification/certificate-check.txt). Each line gives the two job counts, numerator and denominator, then the minimum signed gap, a tight capacity path and its online and offline costs. The first command checks seven pairs of witnesses. The second runs four separate grid and regression checks used during the analytical revision. Neither is a Lean proof.

[proofs.json](proofs.json) contains one policy and one adversarial tree per case. Starting in row zero, column c−1 supplies the number of new long jobs to start and the next row. Fill remaining capacity with jobs having one unit left. Row −1 terminates. A lower node consists of capacity and children ordered by increasing long starts. A null leaf receives full capacity forever.

For a target p/q the checker tests q times the online cost minus p times the offline cost. For the upper bound it follows the policy against every capacity and every offline action, maximizing this difference. For the lower bound it follows the tree against every online response and optimizes offline separately on the resulting sequence. Both extremal gaps must be zero. The checker enumerates subsets of labeled jobs before merging permutations.

Non-idling suffices. Simulate an idling policy virtually, serve its chosen jobs still unfinished in reality, then fill free machines with other unfinished jobs. Each real residual stays at most its virtual counterpart. The argument works offline too. Positive capacity then bounds the number of slots by initial work. After online completion, full recovery minimizes the offline denominator.

## Optional regeneration

In a scratch copy of this directory, run the following commands. The first replaces proofs.json.

    python synthesize.py
    python check.py
    python game.py 7
    python policies.py 6
    python -c "from policies import worst; print([worst('HALF',k,k,2*k) for k in (7,8,9)])"

The synthesizer checks the seven prescribed targets using differences of costs and offline prefix costs normalized to their minimum. The original game solver instead computes exact ratios directly by minimax. It keeps the cheapest prefix for each pair of residual counts. Its final larger cases can take substantial time.

The original outputs results_k56.txt, results_k7.txt and half_k7_9.txt include historical elapsed times. These are not controlled benchmarks. The policy script compares shortest-first, longest-first and a split rule. For the latter the archived values at k = 7, 8, 9 are 23/16, 47/32 and 109/73. The additional heuristic values are not certified optimal ratios.
