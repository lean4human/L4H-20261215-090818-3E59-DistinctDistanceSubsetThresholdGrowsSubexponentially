-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2025–2026 The Formal Conjectures Authors.
-- Copyright 2026 Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer.
-- Apache License, Version 2.0. The host repository LICENSE contains the license text.
-- https://github.com/H0W4RD-dev/erdos-1088-lean/blob/d164b380cc372d2a446a2b2f81a9d47b9d709292/LICENSE
-- Derived from Howe et al., E1088/Statement/Erdos1088.lean, by spelling out the space and card operations.
-- https://github.com/H0W4RD-dev/erdos-1088-lean/blob/d164b380cc372d2a446a2b2f81a9d47b9d709292/E1088/Statement/Erdos1088.lean
-- https://github.com/google-deepmind/formal-conjectures/blob/c77fdd446d23539302aa73bcfae4a9fa962b8382/FormalConjecturesForMathlib/Geometry/Metric.lean
-- https://github.com/google-deepmind/formal-conjectures/blob/c77fdd446d23539302aa73bcfae4a9fa962b8382/FormalConjectures/ErdosProblems/1088.lean

import Mathlib

variable {X : Type*} [MetricSpace X]

noncomputable def distanceSet (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun pair => dist pair.1 pair.2

noncomputable def distinctDistances (points : Finset X) : ℕ :=
  (distanceSet points).card

namespace Erdos1088

variable {d : ℕ}

def PairwiseDistancesDistinct (A : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  distinctDistances A = Nat.choose A.card 2

def HasSubsetWithDistinctDistances (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ A : Finset (EuclideanSpace ℝ (Fin d)), A ⊆ S ∧ A.card = n ∧ PairwiseDistancesDistinct A

def cardSet (d n : ℕ) : Set ℕ :=
  {m | n ≤ m ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
    S.card = m → HasSubsetWithDistinctDistances n S}

noncomputable def f (d n : ℕ) : ℕ := sInf (cardSet d n)

end Erdos1088
