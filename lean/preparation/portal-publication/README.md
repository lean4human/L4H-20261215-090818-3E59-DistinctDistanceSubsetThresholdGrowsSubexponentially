# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s conjecture on the subexponential threshold for distinct-distance subsets

## Original statement

    For every fixed integer $n\ge 3$, does $\lim_{d\to\infty} f_d(n)^{1/d}=1$? Equivalently, for each such $n$, is $\log_2 f_d(n)=o(d)$ as the dimension $d$ tends to infinity?

## Source or original work

    Paul Erdős, On Some Problems of Elementary and Combinatorial Geometry, Section 3, printed page 104 (1975).

## Definitions and assumptions

    Count the Euclidean distance of each unordered pair of distinct points. All distances in a set of $n$ points are distinct when these $\binom{n}{2}$ pairs have pairwise different distances. For integers $d\ge 1$ and $n\ge 3$, let $f_d(n)$ be the least integer $m\ge n$ such that every $m$-point subset of $\mathbb{R}^d$ contains an $n$-point subset with all distances distinct.
