-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer.
-- Adapted from E1088/CoreFinal.lean at d164b380cc372d2a446a2b2f81a9d47b9d709292 for Lean4Human 3E59.
-- https://github.com/H0W4RD-dev/erdos-1088-lean/blob/d164b380cc372d2a446a2b2f81a9d47b9d709292/E1088/CoreFinal.lean
-- Distributed under the Apache License, Version 2.0, in the topic repository LICENSE.

import E1088.CoreStep5
import E1088.Rplus

/-!
# The Core Lemma (manuscript Theorem 8.2), assembled from Steps 0–5

Constants (cf. manuscript Section 8, "Constants" and Lemma 8.3): with `E = D + 2`,
`K = E^{k_c}`, `G = Γ' K`,
`ε = 1/(3072 G)`, `δ₁ = 1/(512 G)`, and, for `w ∈ {w₁, w₂}` and an index `j`,
`θ_w(j) = |C_j| / (32 Γ' E^{k₄(w)}) + σ` (the paper uses `max` instead of `+`).
-/


open Finset

namespace E1088

variable {d : ℕ}

theorem choose_two_le_sq' (m : ℕ) : m.choose 2 ≤ m * m := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem quad_le_six_pow (n : ℕ) (hn : 5 ≤ n) : n ^ 2 + 7 * n + 1 ≤ 6 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ 6 k]
      nlinarith

theorem kc_le_kstar (n r : ℕ) (hn : 5 ≤ n) (hr : r ≤ n) : kc n r ≤ kstar n := by
  have h0 : kc n r ≤ 3 * n ^ 2 + 7 * n + 1 := by
    show (n - 2) + (n - 2).choose 2 + (n - 4 - r) + 1 + r +
      ((n - 2) + (n - 2).choose 2 + (n - 4 - r) + 2 * r + r.choose 2) ≤ 3 * n ^ 2 + 7 * n + 1
    have h1 := choose_two_le_sq' (n - 2)
    have h2 := choose_two_le_sq' r
    have h3 : (n - 2) * (n - 2) ≤ n * n := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    have h4 : r * r ≤ n * n := Nat.mul_le_mul hr hr
    have h6 : n ^ 2 = n * n := sq n
    rw [h6]
    generalize (n - 2).choose 2 = C1 at *
    generalize r.choose 2 = C2 at *
    generalize (n - 2) * (n - 2) = P at *
    generalize r * r = R at *
    generalize n * n = Z at *
    omega
  have := quad_le_six_pow n hn
  unfold kstar
  omega

/-- The numerical side conditions of Steps 3 and 4. -/
theorem params34 (E Γ' σ δ Cj K : ℝ) (a b r n : ℕ) (hE : 1 ≤ E) (hΓ : 1 ≤ Γ') (hσ : 0 ≤ σ)
    (hK : E ^ (a + b) ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (512 * Γ' * K)) (hrn : r + 1 ≤ n)
    (hM : 32 * K * Γ' * n * σ ≤ Cj) :
    σ ≤ Cj / (32 * Γ' * E ^ b) + σ ∧
      16 * E ^ a * (δ * Cj) ≤ Cj / (32 * Γ' * E ^ b) + σ ∧
      16 * E ^ b * (Γ' * (Cj / (32 * Γ' * E ^ b) + σ + r * σ)) ≤ Cj := by
  have hEa : 1 ≤ E ^ a := one_le_pow₀ hE
  have hEb : 1 ≤ E ^ b := one_le_pow₀ hE
  have hab : E ^ a * E ^ b ≤ K := by rw [← pow_add]; exact hK
  have hK1 : 1 ≤ K := le_trans (by nlinarith) hab
  have hEbK : E ^ b ≤ K := le_trans (by nlinarith) hab
  have hn1 : (r : ℝ) + 1 ≤ n := by exact_mod_cast hrn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hKσ : 0 ≤ 32 * K * Γ' * n * σ := by
    have : (0 : ℝ) ≤ n := by linarith
    positivity
  have hCj : 0 ≤ Cj := hKσ.trans hM
  have hpos : 0 < 32 * Γ' * E ^ b := by positivity
  refine ⟨by have := div_nonneg hCj hpos.le; linarith, ?_, ?_⟩
  · have h1 : δ * Cj ≤ Cj / (512 * Γ' * K) := by
      calc δ * Cj ≤ 1 / (512 * Γ' * K) * Cj := mul_le_mul_of_nonneg_right hδ hCj
        _ = Cj / (512 * Γ' * K) := by ring
    have h2 : 16 * E ^ a * (Cj / (512 * Γ' * K)) ≤ Cj / (32 * Γ' * E ^ b) := by
      rw [show 16 * E ^ a * (Cj / (512 * Γ' * K)) = 16 * E ^ a * Cj / (512 * Γ' * K) by ring,
        div_le_div_iff₀ (by positivity) hpos]
      have := mul_le_mul_of_nonneg_left hab (show 0 ≤ 512 * Γ' * Cj by positivity)
      nlinarith
    have h3 : 16 * E ^ a * (δ * Cj) ≤ 16 * E ^ a * (Cj / (512 * Γ' * K)) := by gcongr
    linarith
  · have h1 : 16 * E ^ b * (Γ' * (Cj / (32 * Γ' * E ^ b))) = Cj / 2 := by
      field_simp; ring
    have h2 : 16 * E ^ b * (Γ' * (σ + r * σ)) ≤ Cj / 2 := by
      have e1 : 16 * E ^ b * (Γ' * (σ + r * σ)) = 16 * E ^ b * Γ' * ((r + 1) * σ) := by ring
      have e2 : (r + 1 : ℝ) * σ ≤ n * σ := mul_le_mul_of_nonneg_right hn1 hσ
      have e3 : 16 * E ^ b * Γ' * ((r + 1) * σ) ≤ 16 * K * Γ' * (n * σ) := by
        have : 0 ≤ (r + 1 : ℝ) * σ := by positivity
        calc 16 * E ^ b * Γ' * ((r + 1) * σ) ≤ 16 * K * Γ' * ((r + 1) * σ) := by gcongr
          _ ≤ 16 * K * Γ' * (n * σ) := by gcongr
      nlinarith
    have : 16 * E ^ b * (Γ' * (Cj / (32 * Γ' * E ^ b) + σ + r * σ)) =
        16 * E ^ b * (Γ' * (Cj / (32 * Γ' * E ^ b))) + 16 * E ^ b * (Γ' * (σ + r * σ)) := by ring
    linarith

/-- `μ = LRcost(k_G, D+2) h ≤ σ`. -/
theorem mu_le_sigma (n D h : ℕ) (σ : ℝ) (hσ : smin n D h ≤ σ) :
    LRcost (kG n) (D + 2) * h ≤ σ := by
  have h1 := LRcost_mono (D + 2) (kG_le_kstar n)
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have h2 : LRcost (kG n) (D + 2) * h ≤ LRcost (kstar n) (D + 2) * h :=
    mul_le_mul_of_nonneg_right h1 h0
  have h3 : LRcost (kstar n) (D + 2) * h ≤ smin n D h := by
    unfold smin
    have e1 : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
    have e2 := one_le_LRcost (kstar n) (D + 2)
    have a1 : LRcost (kstar n) (D + 2) * h ≤ LRcost (kstar n) (D + 2) * (h + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a2 : LRcost (kstar n) (D + 2) * (h + 1) ≤ 4 ^ (n + 1) * (LRcost (kstar n) (D + 2) * (h + 1)) :=
      le_mul_of_one_le_left (by positivity) e1
    linarith [show 4 ^ (n + 1) * LRcost (kstar n) (D + 2) * ((h : ℝ) + 1) =
      4 ^ (n + 1) * (LRcost (kstar n) (D + 2) * (h + 1)) by ring]
  linarith

open Classical in
private theorem core_cross_labels_bound {d r : ℕ}
    {X S W B : Finset (EuclideanSpace ℝ (Fin d))} {σ : ℝ}
    {I : Finset ℕ} {C : ℕ → Finset (EuclideanSpace ℝ (Fin d))}
    {β : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {l m : ℕ}
    (hc : Config X S W r σ) (hσ0 : 0 ≤ σ) (hF : RainbowFamily S W B I C β)
    (hl : l ∈ I) (hm : m ∈ I) :
    (((C l ×ˢ C m).filter fun q => ∃ s ∈ S, ∃ s' ∈ S, dist q.1 s = dist q.2 s').card : ℝ) ≤
      r * (r * σ) * (C m).card := by
  set Pi := (C l ×ˢ C m).filter (fun q => ∃ s ∈ S, ∃ s' ∈ S, dist q.1 s = dist q.2 s') with hPi
  set Bm : ℝ := ((C m).card : ℝ) with hBm
  have hcount : Pi.card = ∑ a2 ∈ C m,
      ((C l).filter fun a1 => ∃ s ∈ S, ∃ s' ∈ S, dist a1 s = dist a2 s').card := by
    rw [hPi, card_filter, sum_product_right]
    exact sum_congr rfl fun a2 _ => (card_filter _ _).symm
  have hper : ∀ a2 ∈ C m, ((((C l).filter fun a1 =>
      ∃ s ∈ S, ∃ s' ∈ S, dist a1 s = dist a2 s').card : ℕ) : ℝ) ≤ r * (r * σ) := by
    intro a2 ha2
    have hpos : ∀ t ∈ S.image (dist a2), 0 < t := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
      exact dist_pos.2 fun e => (hF.F4 m hm a2 ha2).1 (mem_union_left _ (e ▸ hs))
    have hsub : ((C l).filter fun a1 => ∃ s ∈ S, ∃ s' ∈ S, dist a1 s = dist a2 s') ⊆
        S.biUnion fun s => W.filter fun x => dist x s ∈ S.image (dist a2) := by
      intro a1 ha1
      obtain ⟨ha1C, s, hs, s', hs', he⟩ := mem_filter.1 ha1
      exact mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨(hF.Cne l hl).2 ha1C,
        mem_image.2 ⟨s', hs', he.symm⟩⟩⟩
    have h1 := removal_bound hc (S.image (dist a2)) hpos
    have h2 : ((S.image (dist a2)).card : ℝ) ≤ r := by
      rw [← hc.card]; exact_mod_cast card_image_le
    have h3 : (r : ℝ) * ((S.image (dist a2)).card * σ) ≤ r * (r * σ) := by gcongr
    exact (by exact_mod_cast card_le_card hsub : (_ : ℝ) ≤ _).trans (h1.trans h3)
  rw [hcount]; push_cast
  calc ∑ a2 ∈ C m, ((((C l).filter fun a1 => ∃ s ∈ S, ∃ s' ∈ S, dist a1 s = dist a2 s').card : ℕ) : ℝ)
      ≤ ∑ _a2 ∈ C m, (r * (r * σ)) := sum_le_sum hper
    _ = r * (r * σ) * Bm := by rw [sum_const, nsmul_eq_mul, hBm]; ring

private theorem core_exception_budget (n : ℕ) (μg σ G M0 ε δ1 : ℝ)
    (hn : 5 ≤ n) (hGpos : 0 < G) (hσ0 : 0 ≤ σ) (hM0pos : 0 < M0)
    (hM0G : M0 = 2 ^ 20 * 4 ^ n * n ^ 2 * G ^ 2 * σ)
    (hbase : 2 ^ 20 * (n ^ 2 * G * σ) ≤ M0)
    (hεM : ε * M0 = M0 / (3072 * G)) (hδ1def : δ1 = 1 / (512 * G))
    (hμ0 : 0 ≤ μg) (hμ : μg ≤ σ) :
    2 * 4 ^ (n - 2) * μg / (ε * M0) + 3 * n ^ 2 * σ / M0 ≤ δ1 := by
  have hn1 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (4 : ℝ) ^ n = 16 * 4 ^ (n - 2) := by
    rw [show n = (n - 2) + 2 by omega, pow_add]; norm_num; ring_nf
  have h4' : (0 : ℝ) ≤ 4 ^ (n - 2) := by positivity
  have t1 : 2 * 4 ^ (n - 2) * μg / (ε * M0) ≤ 1 / (1024 * G) := by
    rw [hεM, div_div_eq_mul_div, div_le_div_iff₀ hM0pos (by positivity), hM0G, h4]
    generalize hFg : (4 : ℝ) ^ (n - 2) = F4 at h4' ⊢
    have e1 : (1 : ℝ) ≤ n ^ 2 := by nlinarith
    have e2 : F4 * μg * G ^ 2 ≤ F4 * σ * G ^ 2 := by
      have : 0 ≤ F4 * G ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hμ this
      linarith [show F4 * G ^ 2 * μg = F4 * μg * G ^ 2 by ring,
        show F4 * G ^ 2 * σ = F4 * σ * G ^ 2 by ring]
    have e3 : F4 * σ * G ^ 2 ≤ F4 * σ * G ^ 2 * n ^ 2 := by
      have : 0 ≤ F4 * σ * G ^ 2 := by positivity
      exact le_mul_of_one_le_right this e1
    have l : 2 * F4 * μg * (3072 * G) * (1024 * G) = 6291456 * (F4 * μg * G ^ 2) := by ring
    have r : 1 * (2 ^ 20 * (16 * F4) * n ^ 2 * G ^ 2 * σ) = 16777216 * (F4 * σ * G ^ 2 * n ^ 2) := by
      ring
    rw [l, r]
    have : 0 ≤ F4 * σ * G ^ 2 := by positivity
    linarith
  have t2 : 3 * n ^ 2 * σ / M0 ≤ 1 / (1024 * G) := by
    rw [div_le_div_iff₀ hM0pos (by positivity)]
    linarith [show 3 * (n : ℝ) ^ 2 * σ * (1024 * G) = 3072 * ((n : ℝ) ^ 2 * G * σ) by ring]
  have : 1 / (1024 * G) + 1 / (1024 * G) = δ1 := by rw [hδ1def]; field_simp; ring
  linarith

private theorem core_width_sum_le (n p w1 w2 : ℕ) (hn : 5 ≤ n) (hp : p ≤ n)
    (hw1 : w1 = (n - 2) + (n - 2).choose 2 + p)
    (hw2 : w2 = (n - 2).choose 2 + p) :
    (w1 + w2 + 2 : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by
  have hchoose : (n - 2).choose 2 ≤ n * n :=
    (choose_two_le_sq' (n - 2)).trans (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  have hlinear : 5 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hnat : w1 + w2 + 2 ≤ 3 * n ^ 2 := by
    rw [hw1, hw2, pow_two]
    omega
  have hreal : ((w1 + w2 + 2 : ℕ) : ℝ) ≤ ((3 * n ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  exact hreal

open Classical in
private theorem core_pair_finset_sum_bound {α : Type*} (J : Finset ℕ) (V P : Finset α)
    (hVP : V ⊆ P) (Good Cov : ℕ → α → Prop) (k : ℕ)
    (hpair : ∀ q ∈ V, k ≤ (J.filter fun j => Good j q).card + (J.filter fun j => Cov j q).card)
    (a b : ℝ)
    (hGood : ∀ j ∈ J, ((P.filter (Good j)).card : ℝ) ≤ a)
    (hCov : ∀ j ∈ J, ((P.filter (Cov j)).card : ℝ) ≤ b) :
    (k : ℝ) * V.card ≤ (J.card : ℝ) * (a + b) := by
  have hcount : k * V.card ≤ ∑ j ∈ J, ((P.filter (Good j)).card + (P.filter (Cov j)).card) := by
    calc
      k * V.card = ∑ _q ∈ V, k := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ V, ((J.filter fun j => Good j q).card + (J.filter fun j => Cov j q).card) :=
        sum_le_sum hpair
      _ = ∑ j ∈ J, ((V.filter (Good j)).card + (V.filter (Cov j)).card) := by
        simp only [card_filter, sum_add_distrib]
        rw [sum_comm, sum_comm (s := V) (t := J)]
      _ ≤ _ := sum_le_sum fun j _ =>
        add_le_add (card_le_card (filter_subset_filter _ hVP))
          (card_le_card (filter_subset_filter _ hVP))
  calc
    (k : ℝ) * V.card ≤ ∑ j ∈ J, (((P.filter (Good j)).card : ℝ) + (P.filter (Cov j)).card) := by
      exact_mod_cast hcount
    _ ≤ ∑ _j ∈ J, (a + b) := sum_le_sum fun j hj => add_le_add (hGood j hj) (hCov j hj)
    _ = (J.card : ℝ) * (a + b) := by rw [sum_const, nsmul_eq_mul]

-- Share the predicate's decision instance across the rectangle proofs.
private noncomputable def core_rectangle_filter {α : Type*} (P : Finset α)
    (p : α → Prop) : Finset α :=
  @Finset.filter α p (fun q => Classical.propDecidable (p q)) P

private theorem core_rectangle_mem_filter {α : Type*} {P : Finset α}
    {p : α → Prop} {q : α} :
    q ∈ core_rectangle_filter P p ↔ q ∈ P ∧ p q :=
  @Finset.mem_filter α p (fun x => Classical.propDecidable (p x)) P q

private theorem core_filter_eq_rectangle_filter {α : Type*} {P : Finset α}
    {p : α → Prop} {dec : DecidablePred p} :
    @Finset.filter α p dec P = core_rectangle_filter P p :=
  @Finset.filter_congr_decidable α P p dec (fun q => Classical.propDecidable (p q))

open Classical in
private theorem core_rectangle_labels (n : ℕ)
    (S B : Finset (EuclideanSpace ℝ (Fin d)))
    (P : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (β : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (l m : ℕ)
    (hSB : Disjoint S B) (hsize : S.card + B.card ≤ n - 2) :
    ∃ Val : EuclideanSpace ℝ (Fin d) → Finset ℝ,
      (∀ a2, (Val a2).card ≤ (n - 2) + (n - 2).choose 2 + B.card) ∧
      (core_rectangle_filter P fun q => ‖q.1 - q.2‖ ^ (2 : ℕ) ∉ Val q.2 ∧
        ∀ s ∈ S, ‖q.1 - q.2‖ ^ (2 : ℕ) ≠ ‖q.1 - s‖ ^ (2 : ℕ)) ⊆
        (core_rectangle_filter P fun q =>
          (∀ s ∈ S, ∀ s' ∈ S, dist q.1 s ≠ dist q.2 s') ∧
            dist q.1 q.2 ∉ Ty S B β l m q.1 q.2) ∪
          (core_rectangle_filter P fun q => ∃ s ∈ S, ∃ s' ∈ S, dist q.1 s = dist q.2 s') := by
  let Val : EuclideanSpace ℝ (Fin d) → Finset ℝ := fun a2 =>
    (dists (S ∪ B) ∪ B.image (β l) ∪ B.image (β m) ∪ S.image (dist a2)).image (· ^ 2)
  refine ⟨Val, ?_, ?_⟩
  · intro a2
    refine card_image_le.trans ?_
    have e1 := card_union_le (dists (S ∪ B) ∪ B.image (β l) ∪ B.image (β m)) (S.image (dist a2))
    have e2 := card_union_le (dists (S ∪ B) ∪ B.image (β l)) (B.image (β m))
    have e3 := card_union_le (dists (S ∪ B)) (B.image (β l))
    have e4 := card_dists_le (S ∪ B)
    rw [card_union_of_disjoint hSB] at e4
    have e5 := Nat.choose_le_choose 2 hsize
    have e6 := card_image_le (s := B) (f := β l)
    have e7 := card_image_le (s := B) (f := β m)
    have e8 := card_image_le (s := S) (f := dist a2)
    omega
  · intro q hq
    obtain ⟨hqp, hv, hps⟩ := core_rectangle_mem_filter.mp hq
    have hTy : dist q.1 q.2 ∉ Ty S B β l m q.1 q.2 := by
      intro hT
      simp only [Ty, mem_union] at hT
      rcases hT with (((h1 | h1) | h1) | h1) | h1
      · exact hv (mem_image.2 ⟨_, by simp only [mem_union]; exact Or.inl (Or.inl (Or.inl h1)),
          by rw [dist_eq_norm]⟩)
      · exact hv (mem_image.2 ⟨_, by simp only [mem_union]; exact Or.inl (Or.inl (Or.inr h1)),
          by rw [dist_eq_norm]⟩)
      · exact hv (mem_image.2 ⟨_, by simp only [mem_union]; exact Or.inl (Or.inr h1),
          by rw [dist_eq_norm]⟩)
      · obtain ⟨s, hs, hse⟩ := mem_image.1 h1
        exact hps s hs (by rw [← dist_eq_norm, ← dist_eq_norm, hse])
      · exact hv (mem_image.2 ⟨_, by simp only [mem_union]; exact Or.inr h1,
          by rw [dist_eq_norm]⟩)
    by_cases hPi : ∃ s ∈ S, ∃ s' ∈ S, dist q.1 s = dist q.2 s'
    · refine mem_union_right _ ?_
      exact core_rectangle_mem_filter.mpr ⟨hqp, hPi⟩
    · push Not at hPi
      refine mem_union_left _ ?_
      exact core_rectangle_mem_filter.mpr ⟨hqp, hPi, hTy⟩

private theorem core_rectangle_budget (n r : ℕ) (σ Γ' K M0 e A Bm width v pi bad pow : ℝ)
    (hn : (1 : ℝ) ≤ n) (hrn : (r : ℝ) ≤ n) (hσ : 0 ≤ σ) (hΓ : 1 ≤ Γ') (hK : 0 ≤ K)
    (hM0 : 0 ≤ M0) (he : e ≤ σ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ Bm) (hA : M0 ≤ A) (hB : M0 ≤ Bm)
    (hwidth0 : 0 ≤ width) (hwidth : width ≤ 3 * (n : ℝ) ^ 2)
    (hv : 6 * v ≤ 10 * (2 * e * A + width * e * Bm)) (hpi : pi ≤ r * (r * σ) * Bm)
    (hbad0 : 0 ≤ bad) (hbad : bad ≤ v + pi) (hpow : pow ≤ K)
    (hbase : 2 ^ 20 * ((n : ℝ) ^ 2 * (Γ' * K) * σ) ≤ M0) :
    16 * pow * bad ≤ A * Bm := by
  have hrSq : (r : ℝ) * r ≤ (n : ℝ) * n :=
    mul_le_mul hrn hrn (Nat.cast_nonneg r) (Nat.cast_nonneg n)
  have hnSq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn
  have heA : e * A ≤ σ * A := mul_le_mul_of_nonneg_right he hA0
  have hσA : 1 * σ * A ≤ (n : ℝ) ^ 2 * σ * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnSq hσ) hA0
  have hwB : width * e * Bm ≤ 3 * (n : ℝ) ^ 2 * σ * Bm :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left he hwidth0).trans (mul_le_mul_of_nonneg_right hwidth hσ)) hB0
  have hrB : (r : ℝ) * r * σ * Bm ≤ (n : ℝ) * n * σ * Bm :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrSq hσ) hB0
  have hAA : 0 ≤ (n : ℝ) ^ 2 * σ * A := by positivity
  have hBB : 0 ≤ (n : ℝ) ^ 2 * σ * Bm := by positivity
  have hsum : 6 * (v + pi) ≤ 56 * (n : ℝ) ^ 2 * σ * (A + Bm) := by
    linarith only [hv, hpi, heA, hσA, hwB, hrB, hAA, hBB]
  have hterm : 0 ≤ K * (n : ℝ) ^ 2 * σ := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hΓ hterm
  have hKbig : 16 * K * (56 * (n : ℝ) ^ 2 * σ) ≤ 3 * M0 := by
    linarith only [hterm, hscaled, hbase, hM0]
  have hcoef : 0 ≤ 16 * K := by positivity
  calc
    16 * pow * bad ≤ 16 * K * bad :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hbad0
    _ ≤ 16 * K * (v + pi) := mul_le_mul_of_nonneg_left hbad hcoef
    _ ≤ 16 * K * (56 * (n : ℝ) ^ 2 * σ * (A + Bm) / 6) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsum]) hcoef
    _ = 16 * K * (56 * (n : ℝ) ^ 2 * σ) * (A + Bm) / 6 := by ring
    _ ≤ 3 * M0 * (A + Bm) / 6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKbig (add_nonneg hA0 hB0)) (by norm_num)
    _ = M0 * (A + Bm) / 2 := by ring
    _ ≤ A * Bm := by
      linarith only [mul_nonneg hA0 (sub_nonneg.2 hB), mul_nonneg hB0 (sub_nonneg.2 hA)]

open Classical in
/-- **Core Lemma** (manuscript Theorem 8.2), proved. -/
theorem core_lemma_proved (n : ℕ) (hn : 5 ≤ n) (d D h r : ℕ) (hr : r ≤ n - 5) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : Ambient n D h X) (S W : Finset (EuclideanSpace ℝ (Fin d))) (σ Γ' : ℝ) (hc : Config X S W r σ)
    (hσ : smin n D h ≤ σ) (hΓ' : 1 ≤ Γ') (hHR : HRholds S W σ Γ')
    (B : Finset (EuclideanSpace ℝ (Fin d))) (I : Finset ℕ) (C : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (β : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hF : RainbowFamily S W B I C β) (hBX : B ⊆ X) (hB : B.card = n - 4 - r) (hI : 12 ≤ I.card)
    (hM : ∀ k ∈ I, 2 ^ 20 * 4 ^ n * n ^ 2 * Γ' ^ 2 * ((D + 2 : ℕ) : ℝ) ^ (2 * kc n r) * σ ≤
      (C k).card) : False := by
  obtain ⟨I', hI'sub, hI'c⟩ := exists_subset_card_eq hI
  have hF' := hF.restrict hI'sub
  have cc : CoreCtx n D h r X S W σ Γ' B I' C β := ⟨hn, hr, hX, hc, hσ, hΓ', hHR, hF', hBX, hB⟩
  obtain ⟨l, hl, m, hm, hlm⟩ := one_lt_card.1 (by omega : 1 < I'.card)
  -- constants
  set E : ℝ := ((D + 2 : ℕ) : ℝ) with hEdef
  have hE1 : 1 ≤ E := by rw [hEdef]; exact_mod_cast (by omega : 1 ≤ D + 2)
  set K : ℝ := E ^ kc n r with hKdef
  have hK1 : 1 ≤ K := one_le_pow₀ hE1
  have hK0 : 0 ≤ K := by linarith only [hK1]
  set p := n - 4 - r with hp
  set w1 := (n - 2) + (n - 2).choose 2 + p with hw1
  set w2 := (n - 2).choose 2 + p with hw2
  have hkc : kc n r = (w1 + 1 + r) + (w1 + r + r.choose 2 + r) := by
    simp only [kc]; omega
  have hkst := kc_le_kstar n r hn (by omega)
  have hσ1 : 1 ≤ σ := (one_le_smin n D h).trans hσ
  have hσ0 : (0 : ℝ) ≤ σ := by linarith only [hσ1]
  let e := 2 * LRcost (kstar n) (D + 2) * h
  have heσ : e < σ := lt_of_lt_of_le (e_lt_smin n D h) hσ
  set G := Γ' * K with hGdef
  have hG1 : 1 ≤ G := by
    rw [hGdef]
    exact hK1.trans (le_mul_of_one_le_left hK0 hΓ')
  have hGpos : 0 < G := by linarith only [hG1]
  set M0 := 2 ^ 20 * 4 ^ n * n ^ 2 * Γ' ^ 2 * E ^ (2 * kc n r) * σ with hM0def
  have hn1 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hnOne : (1 : ℝ) ≤ n := by linarith only [hn1]
  have hM0G : M0 = 2 ^ 20 * 4 ^ n * n ^ 2 * G ^ 2 * σ := by
    rw [hM0def, hGdef, hKdef, pow_mul, mul_pow]; ring
  have h4n : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hbase : 2 ^ 20 * ((n : ℝ) ^ 2 * G * σ) ≤ M0 := by
    rw [hM0G]
    have e1 : G ≤ G ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right hGpos.le hG1
    have e2 : G ≤ 4 ^ n * G ^ 2 := le_trans e1 (le_mul_of_one_le_left (by positivity) h4n)
    have e3 : (0 : ℝ) ≤ 2 ^ 20 * (n : ℝ) ^ 2 * σ := by positivity
    have := mul_le_mul_of_nonneg_left e2 e3
    linarith only [this]
  have hnG : (0 : ℝ) ≤ (n : ℝ) ^ 2 * G * σ := by positivity
  have hσM : σ ≤ M0 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * G :=
      hG1.trans (le_mul_of_one_le_left hGpos.le (one_le_pow₀ hnOne))
    have := mul_le_mul_of_nonneg_right h1 hσ0
    linarith only [this, hbase, hnG]
  have hM0pos : 0 < M0 := (zero_lt_one.trans_le hσ1).trans_le hσM
  have hMk : ∀ k ∈ I', M0 ≤ (C k).card := fun k hk => hM k (hI'sub hk)
  set ε : ℝ := 1 / (3072 * G) with hεdef
  set δ1 : ℝ := 1 / (512 * G) with hδ1def
  have hε : 0 < ε := by positivity
  have hεM : ε * M0 = M0 / (3072 * G) := by rw [hεdef]; field_simp
  have hP2 : 2 * n ^ 2 * σ ≤ ε * M0 := by
    rw [hεM, le_div_iff₀ (by positivity)]
    linarith only [hbase, hnG]
  have hμ := mu_le_sigma n D h σ hσ
  have hμ0 : 0 ≤ LRcost (kG n) (D + 2) * h :=
    mul_nonneg (one_le_LRcost' _ _) (Nat.cast_nonneg _)
  have hδ1 : 2 * 4 ^ (n - 2) * (LRcost (kG n) (D + 2) * h) / (ε * M0) + 3 * n ^ 2 * σ / M0 ≤ δ1 :=
    core_exception_budget n _ σ G M0 ε δ1 hn hGpos hσ0 hM0pos hM0G hbase hεM hδ1def hμ0 hμ
  -- index bookkeeping
  set I2 := (I'.erase l).erase m with hI2
  have hI2c : I2.card = 10 := by
    rw [hI2, card_erase_of_mem (mem_erase.2 ⟨fun e => hlm e.symm, hm⟩), card_erase_of_mem hl, hI'c]
  have hmemI2 : ∀ j ∈ I2, j ∈ I' ∧ j ≠ l ∧ j ≠ m := by
    intro j hj
    obtain ⟨hjm, hj'⟩ := mem_erase.1 hj
    obtain ⟨hjl, hjI⟩ := mem_erase.1 hj'
    exact ⟨hjI, hjl, hjm⟩
  have hClX : C l ⊆ X := (hF'.Cne l hl).2.trans hc.subW
  have hCmX : C m ⊆ X := (hF'.Cne m hm).2.trans hc.subW
  let A : ℝ := (C l).card
  let Bm : ℝ := (C m).card
  have hA : M0 ≤ A := hMk l hl
  have hBm : M0 ≤ Bm := hMk m hm
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast (show r ≤ n by omega)
  -- Steps 3–4 for each `j ∈ I2`, both widths
  have hkc3 : ∀ w, w ≤ w1 → w + 1 + r + (w + r + r.choose 2 + r) ≤ kc n r := by
    intro w hw; rw [hkc]; omega
  have hEmono : ∀ a, a ≤ kc n r → E ^ a ≤ K := fun a ha => pow_le_pow_right₀ hE1 ha
  have hCjbig : ∀ j ∈ I', 32 * K * Γ' * n * σ ≤ (C j).card := by
    intro j hj
    have hnSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right (Nat.cast_nonneg n) hnOne
    have hnGσ : (n : ℝ) * G * σ ≤ (n : ℝ) ^ 2 * G * σ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnSq hGpos.le) hσ0
    calc
      32 * K * Γ' * (n : ℝ) * σ = 32 * ((n : ℝ) * G * σ) := by
        rw [hGdef]
        ring
      _ ≤ 32 * ((n : ℝ) ^ 2 * G * σ) :=
        mul_le_mul_of_nonneg_left hnGσ (by norm_num)
      _ ≤ 2 ^ 20 * ((n : ℝ) ^ 2 * G * σ) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnG
      _ ≤ M0 := hbase
      _ ≤ ((C j).card : ℝ) := hMk j hj
  have hcor : ∀ j ∈ I2, ∀ w : ℕ, w ≤ w1 → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / (512 * Γ' * K) →
      ∀ (Pr : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) → Prop),
      (∀ a1 ∈ C l, ∀ a2 ∈ C m, Pr a1 a2 → CoverShape S C w δ j a1 a2) →
      ((((C l ×ˢ C m).filter fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) => Pr q.1 q.2).card : ℕ) : ℝ) ≤ e * A + (w + 1) * e * Bm := by
    intro j hj w hw δ hδ0 hδ Pr hPr
    obtain ⟨hjI, hjl, hjm⟩ := hmemI2 j hj
    obtain ⟨p1, p2, p3⟩ := params34 E Γ' σ δ (C j).card K (w + 1 + r) (w + r + r.choose 2 + r) r n
      hE1 hΓ' hσ0 (hEmono _ (hkc3 w hw)) hδ0 hδ (by omega) (hCjbig j hjI)
    exact core_cor34 cc hl hm hjI hjl hjm w δ _ p1 p2 (by have := hkc3 w hw; omega)
      (by have := hkc3 w hw; omega) p3
      (heσ.trans_le (hσM.trans (hMk j hjI))) Pr hPr
  -- the Good and Cov counts
  have hGoodj : ∀ j ∈ I2, ((((C l ×ˢ C m).filter fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) =>
      CoverShape S C w1 δ1 j q.1 q.2).card : ℕ) : ℝ) ≤ e * A + (w1 + 1) * e * Bm := by
    intro j hj
    refine hcor j hj w1 le_rfl δ1 (by positivity) (by rw [hδ1def, hGdef, mul_assoc]) _ ?_
    intro a1 _ a2 _ h; exact h
  have hCovj : ∀ j ∈ I2, ((((C l ×ˢ C m).filter fun q : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) =>
      CovK S B C β ε j q.1 q.2).card : ℕ) : ℝ) ≤ e * A + (w2 + 1) * e * Bm := by
    intro j hj
    refine hcor j hj w2 (by omega) (6 * ε) (by positivity)
      (by rw [hεdef, hGdef]; field_simp; norm_num) _ ?_
    intro a1 ha1 a2 ha2 h
    exact cov_shape cc hl hm hlm ha1 ha2 ε h
  -- `V` and `Π`
  let V := core_rectangle_filter (C l ×ˢ C m) fun q =>
    (∀ s ∈ S, ∀ s' ∈ S, dist q.1 s ≠ dist q.2 s') ∧ dist q.1 q.2 ∉ Ty S B β l m q.1 q.2
  let Pi := core_rectangle_filter (C l ×ˢ C m) fun q =>
    ∃ s ∈ S, ∃ s' ∈ S, dist q.1 s = dist q.2 s'
  have hpair : ∀ q ∈ V, 6 ≤ (I2.filter fun j => CoverShape S C w1 δ1 j q.1 q.2).card +
      (I2.filter fun j => CovK S B C β ε j q.1 q.2).card := by
    intro q hq
    obtain ⟨hqp, hPi, hTy⟩ := core_rectangle_mem_filter.mp hq
    obtain ⟨ha1, ha2⟩ := mem_product.1 hqp
    exact pair_count cc hI'c M0 ε δ1 hM0pos hMk hε hP2 hδ1 hl hm hlm ha1 ha2 hPi hTy
  have hVbound : 6 * (V.card : ℝ) ≤ 10 * (2 * e * A + (w1 + w2 + 2) * e * Bm) := by
    have hsub : V ⊆ C l ×ˢ C m := fun _ hq => (core_rectangle_mem_filter.mp hq).1
    have hcount := core_pair_finset_sum_bound I2 V (C l ×ˢ C m) hsub
      (fun j q => CoverShape S C w1 δ1 j q.1 q.2) (fun j q => CovK S B C β ε j q.1 q.2) 6 hpair
      (e * A + (w1 + 1) * e * Bm) (e * A + (w2 + 1) * e * Bm) hGoodj hCovj
    rw [hI2c] at hcount
    exact hcount.trans (le_of_eq (by ring))
  have hPibound : (Pi.card : ℝ) ≤ r * (r * σ) * Bm := by
    simpa only [Pi, Bm, core_filter_eq_rectangle_filter] using
      core_cross_labels_bound hc hσ0 hF' hl hm
  -- The final rectangle argument.
  have hsize : S.card + B.card ≤ n - 2 := by rw [hc.card, hB]; omega
  obtain ⟨Val, hValc, hbad⟩ :=
    core_rectangle_labels n S B (C l ×ˢ C m) β l m hF'.F1.1 hsize
  have hVal : ∀ a2 ∈ C m, (Val a2).card ≤ w1 := by
    intro a2 _
    rw [hw1, ← hB]
    exact hValc a2
  let Bad := core_rectangle_filter (C l ×ˢ C m) fun q =>
    ‖q.1 - q.2‖ ^ (2 : ℕ) ∉ Val q.2 ∧ ∀ s ∈ S, ‖q.1 - q.2‖ ^ (2 : ℕ) ≠ ‖q.1 - s‖ ^ (2 : ℕ)
  have hBadCard : (Bad.card : ℝ) ≤ (V.card : ℝ) + Pi.card := by
    have hsub : Bad ⊆ V ∪ Pi := hbad
    have hcard : Bad.card ≤ V.card + Pi.card := (card_le_card hsub).trans (card_union_le V Pi)
    exact_mod_cast hcard
  have hw12 : (w1 + w2 + 2 : ℝ) ≤ 3 * (n : ℝ) ^ 2 :=
    core_width_sum_le n p w1 w2 hn
      (by rw [hp]; exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)) hw1 hw2
  have hkWidth : w1 + S.card ≤ kc n r := by rw [hc.card, hkc]; omega
  have hEW : E ^ (w1 + S.card) ≤ K := hEmono _ hkWidth
  have htotal : 16 * E ^ (w1 + S.card) * (Bad.card : ℝ) ≤ A * Bm :=
    core_rectangle_budget n r σ Γ' K M0 e A Bm (w1 + w2 + 2) V.card Pi.card Bad.card
      (E ^ (w1 + S.card)) hnOne hrn hσ0 hΓ' hK0 hM0pos.le heσ.le
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hA hBm (by positivity) hw12 hVbound hPibound
      (Nat.cast_nonneg _) hBadCard hEW (by rw [← hGdef]; exact hbase)
  have hlarge : e < A := heσ.trans_le (hσM.trans hA)
  have hfin : Bm ≤ e := by
    refine gl_lr_or_avg_sets n D h X hX.dim hX.half (C l) (C m) hClX hCmX w1 Val hVal S
      (hkWidth.trans hkst) ?_ hlarge
    simpa only [Bad, hEdef, A, Bm, core_filter_eq_rectangle_filter] using htotal
  exact (not_le_of_gt (heσ.trans_le (hσM.trans hBm))) hfin

end E1088
