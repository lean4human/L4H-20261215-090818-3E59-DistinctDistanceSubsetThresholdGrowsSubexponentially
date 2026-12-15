-- SPDX-License-Identifier: CC-BY-4.0
-- https://creativecommons.org/licenses/by/4.0/
-- Original bridge for Lean4Human 3E59, source revision 8a72b5d58abaa1c28c20e255f2d7ee6e3e364b75.
-- https://github.com/lean4human/L4H-20261215-090818-3E59-DistinctDistanceSubsetThresholdGrowsSubexponentially/blob/8a72b5d58abaa1c28c20e255f2d7ee6e3e364b75/lean/targets/proposition/Target.lean

import E1088.Statement.Erdos1088

namespace DistinctDistanceThresholdBridge

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem distanceCount_eq {X : Type*} [MetricSpace X] (A : Finset X) :
    ({r : ℝ | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = r} : Set ℝ).ncard =
      distinctDistances A := by
  have hset :
      ({r : ℝ | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = r} : Set ℝ) =
        (↑(distanceSet A) : Set ℝ) := by
    ext r
    change (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = r) ↔ r ∈ distanceSet A
    rw [distanceSet, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, y, hy, hne, hr⟩
      exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, hr⟩
    · rintro ⟨⟨x, y⟩, hxy, hr⟩
      obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
      exact ⟨x, hx, y, hy, hne, hr⟩
  rw [hset, Set.ncard_coe_finset, distinctDistances]

def thresholds (d n : ℕ) : Set ℕ :=
  {m | n ≤ m ∧ ∀ S : Finset (Point d), S.card = m →
    ∃ A : Finset (Point d), A ⊆ S ∧ A.card = n ∧
      ({r : ℝ | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = r} : Set ℝ).ncard =
        Nat.choose n 2}

theorem thresholds_eq (d n : ℕ) : thresholds d n = Erdos1088.cardSet d n := by
  apply Set.ext
  intro m
  simp only [thresholds, Erdos1088.cardSet, Set.mem_ofPred_eq,
    Erdos1088.HasSubsetWithDistinctDistances, Erdos1088.PairwiseDistancesDistinct, distanceCount_eq]
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun S hS => ?_⟩
    obtain ⟨A, hAS, hA, hdist⟩ := h S hS
    refine ⟨A, hAS, hA, ?_⟩
    simpa only [hA] using hdist
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun S hS => ?_⟩
    obtain ⟨A, hAS, hA, hdist⟩ := h S hS
    refine ⟨A, hAS, hA, ?_⟩
    simpa only [hA] using hdist

theorem isLeast_iff {d n m : ℕ} :
    IsLeast (thresholds d n) m ↔
      (Erdos1088.cardSet d n).Nonempty ∧ m = Erdos1088.f d n := by
  rw [thresholds_eq, Erdos1088.f]
  constructor
  · intro h
    have hne : (Erdos1088.cardSet d n).Nonempty := ⟨m, h.1⟩
    exact ⟨hne, h.unique (isLeast_csInf hne)⟩
  · rintro ⟨hne, rfl⟩
    exact isLeast_csInf hne

theorem threshold_growth_iff (n : ℕ) :
    (∃ f : ℕ → ℕ, (∀ d : ℕ, 1 ≤ d → IsLeast (thresholds d n) (f d)) ∧
      Asymptotics.IsLittleO Filter.atTop
        (fun d : ℕ => Real.logb 2 (f d : ℝ)) (fun d : ℕ => (d : ℝ))) ↔
    ((∀ d : ℕ, 1 ≤ d → (Erdos1088.cardSet d n).Nonempty) ∧
      Asymptotics.IsLittleO Filter.atTop
        (fun d : ℕ => Real.logb 2 (Erdos1088.f d n : ℝ)) (fun d : ℕ => (d : ℝ))) := by
  constructor
  · rintro ⟨f, hleast, hgrowth⟩
    have bridge (d : ℕ) (hd : 1 ≤ d) :=
      isLeast_iff.mp (hleast d hd)
    refine ⟨fun d hd => (bridge d hd).1, hgrowth.congr' ?_ Filter.EventuallyEq.rfl⟩
    exact (Filter.eventually_ge_atTop (1 : ℕ)).mono fun d hd =>
      congrArg (fun m : ℕ => Real.logb 2 (m : ℝ)) (bridge d hd).2
  · rintro ⟨hne, hgrowth⟩
    exact ⟨fun d => Erdos1088.f d n,
      fun d hd => isLeast_iff.mpr ⟨hne d hd, rfl⟩, hgrowth⟩

end DistinctDistanceThresholdBridge
