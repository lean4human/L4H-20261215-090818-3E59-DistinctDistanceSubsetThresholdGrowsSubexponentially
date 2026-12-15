-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer.
-- Adapted from E1088/Final.lean at d164b380cc372d2a446a2b2f81a9d47b9d709292 for Lean4Human 3E59.
-- https://github.com/H0W4RD-dev/erdos-1088-lean/blob/d164b380cc372d2a446a2b2f81a9d47b9d709292/E1088/Final.lean
-- Distributed under the Apache License, Version 2.0, in the topic repository LICENSE.
-- Copyright 2025–2026 The Formal Conjectures Authors for the theorem statement.
-- https://github.com/google-deepmind/formal-conjectures/blob/c77fdd446d23539302aa73bcfae4a9fa962b8382/FormalConjectures/ErdosProblems/1088.lean

import E1088.Assembly

/-!
# The target statement `Erdos1088.erdos_1088` (verbatim from formal-conjectures c77fdd44)

Proved from `E1088.halving_step` (E1088/Assembly.lean). The upstream project records its kernel audit in logs/axioms_13.log.
-/

open Filter

namespace Erdos1088


-- BEGIN VERBATIM erdos_1088 statement (upstream 1088.lean; proof replaced)
/--
Let $f_d(n)$ be the minimal $m$ such that any set of $m$ points in $\mathbb{R}^d$ contains a set of
$n$ points for which any two determined distances are distinct. Erdős Problem 1088 asks to
estimate $f_d(n)$. In particular, is it true that, for every fixed $n \geq 3$,
$$
f_d(n) = 2^{o(d)}
$$
as $d \to \infty$?

The little-$o$ condition is stated after taking the base-$2$ logarithm.
-/
theorem erdos_1088 :
    ∀ n ≥ 3,
      (fun d : ℕ ↦ Real.logb 2 (f d n : ℝ)) =o[atTop] (fun d : ℕ ↦ (d : ℝ)) := by
-- END VERBATIM erdos_1088 statement
  exact E1088.erdos_1088_of_halving E1088.halving_step

end Erdos1088
