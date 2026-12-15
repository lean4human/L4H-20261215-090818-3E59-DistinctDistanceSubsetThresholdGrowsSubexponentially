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

## Source attribution

Authors: Paul Erdős

Location: Section 3, printed page 104, the closing sentence of the discussion of the distinct-distance threshold.

Erdős and Straus gave the earlier exponential bound reported by Erdős. Howe, Huffman, Kohlmeyer and Kruer gave a positive answer with an AI-assisted written argument and Lean formalization. Marcus Buffett submitted an adaptation of their code to Left to Solve.

Previous manuscript commit: `5a44abb279cc878f64c9507bc47f2ea5f828a723`

## 中文题名

埃尔德什关于距离全异子集的次指数阈值猜想

## 中文题面

对每个固定整数 $n\ge 3$，是否有 $\lim_{d\to\infty} f_d(n)^{1/d}=1$？等价地，对每个这样的 $n$，当维数 $d$ 趋于无穷时，是否有 $\log_2 f_d(n)=o(d)$？

## 中文假设

对每个由两个不同点组成的无序点对，取它们的欧氏距离。若 $n$ 个点的 $\binom{n}{2}$ 个点对所给出的距离两两不同，则称这组点的距离全异。对整数 $d\ge 1$ 和 $n\ge 3$，令 $f_d(n)$ 为满足下述性质的最小整数 $m\ge n$：$\mathbb{R}^d$ 的每个 $m$ 点集都包含一个距离全异的 $n$ 点子集。

## 中文来源说明

Paul Erdős，《初等与组合几何中的一些问题》，1975 年，第 3 节，印刷第 104 页。

## Mathematical value

The proposition fixes the subset size before the dimension varies and makes the least forcing size explicit.

## 中文价值说明

命题先固定所求子集的大小，再令维数趋于无穷，并明确要求所用的阈值确为最小点数。
