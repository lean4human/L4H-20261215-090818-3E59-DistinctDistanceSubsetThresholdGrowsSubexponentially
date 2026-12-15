-- SPDX-License-Identifier: CC-BY-4.0
-- The upstream proof is by Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer.
-- https://github.com/H0W4RD-dev/erdos-1088-lean/blob/d164b380cc372d2a446a2b2f81a9d47b9d709292/E1088/Final.lean

import Target
import E1088.Final
import DistinctDistanceThresholdBridge

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  change ∀ n : ℕ, 3 ≤ n →
    ∃ f : ℕ → ℕ,
      (∀ d : ℕ, 1 ≤ d → IsLeast (DistinctDistanceThresholdBridge.thresholds d n) (f d)) ∧
      Asymptotics.IsLittleO Filter.atTop
        (fun d : ℕ => Real.logb 2 (f d : ℝ)) (fun d : ℕ => (d : ℝ))
  intro n hn
  exact (DistinctDistanceThresholdBridge.threshold_growth_iff n).mpr
    ⟨fun d _ => E1088.cardSet_nonempty_of_halving (E1088.halving_step n hn) d,
      Erdos1088.erdos_1088 n hn⟩
