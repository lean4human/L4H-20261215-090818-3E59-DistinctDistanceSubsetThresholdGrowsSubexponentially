import Mathlib

def wishpool_target_prop : Prop := (
let Point := fun d : ℕ => EuclideanSpace ℝ (Fin d)
let distanceCount := fun (d : ℕ) (A : Finset (Point d)) =>
  ({r : ℝ | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = r} : Set ℝ).ncard
let thresholds := fun (d n : ℕ) =>
  {m : ℕ | n ≤ m ∧ ∀ S : Finset (Point d), S.card = m →
    ∃ A : Finset (Point d), A ⊆ S ∧ A.card = n ∧ distanceCount d A = Nat.choose n 2}
∀ n : ℕ, 3 ≤ n →
  ∃ f : ℕ → ℕ,
    (∀ d : ℕ, 1 ≤ d → IsLeast (thresholds d n) (f d)) ∧
    Asymptotics.IsLittleO Filter.atTop
      (fun d : ℕ => Real.logb 2 (f d : ℝ)) (fun d : ℕ => (d : ℝ))
)
