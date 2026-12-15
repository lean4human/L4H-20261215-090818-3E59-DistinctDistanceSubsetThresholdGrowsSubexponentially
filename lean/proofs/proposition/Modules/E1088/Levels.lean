-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer.
-- Adapted from E1088/Levels.lean at d164b380cc372d2a446a2b2f81a9d47b9d709292 for Lean4Human 3E59.
-- https://github.com/H0W4RD-dev/erdos-1088-lean/blob/d164b380cc372d2a446a2b2f81a9d47b9d709292/E1088/Levels.lean
-- Distributed under the Apache License, Version 2.0, in the topic repository LICENSE.

import E1088.AffRank
import E1088.KillStep
import E1088.Round

/-!
# Levels and configurations; Lemma 1.2 of round14 (kill step at level r)

Definitions follow round14/general_n_full_proof.md Part 1 ("Setting", "Definition (level-j
configuration)", `R_b`, `Big_b`, `Claim(j)`), for a finite point set `X ⊆ ℝ^d` of affine dimension
`≤ D`.

`lemma_1_2` is proved in full from `Claim(r+1)` (a hypothesis, as in the paper), the kill step
(Lemma H + Caro–Wei) and the rank bound for squared-distance matrices.
-/


open Finset

namespace E1088

variable {d : ℕ}

/-- All values `δ a a'` on pairs of distinct points of `A` are distinct (abstract form). -/
def RainbowF {P : Type*} (δ : P → P → ℝ) (A : Finset P) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, ∀ c ∈ A, ∀ c' ∈ A, a ≠ a' → c ≠ c' → δ a a' = δ c c' →
    (a = c ∧ a' = c') ∨ (a = c' ∧ a' = c)

/-- All pairwise distances of `A` are distinct ("rainbow"). -/
abbrev Rainbow (A : Finset (EuclideanSpace ℝ (Fin d))) : Prop := RainbowF dist A

/-- The set `D_A` of distances of `A`. -/
noncomputable def dists (A : Finset (EuclideanSpace ℝ (Fin d))) : Finset ℝ := A.offDiag.image fun p => dist p.1 p.2

/-- The four forms of a pair, after choosing the order of its endpoints. -/
private def InsertPair {P : Type*} (S : Finset P) (b x u v : P) : Prop :=
  (u ∈ S ∧ v ∈ S) ∨ (u = x ∧ v ∈ S) ∨ (u = b ∧ v ∈ S) ∨ (u = x ∧ v = b)

private theorem insertPair_cases {P : Type*} [DecidableEq P] {S : Finset P} {b x u v : P}
    (hu : u ∈ insert x (insert b S)) (hv : v ∈ insert x (insert b S)) (hne : u ≠ v) :
    InsertPair S b x u v ∨ InsertPair S b x v u := by
  simp only [mem_insert] at hu hv
  rcases hu with rfl | rfl | hu
  · rcases hv with rfl | rfl | hv
    · exact (hne rfl).elim
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, hv⟩))
  · rcases hv with rfl | rfl | hv
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact (hne rfl).elim
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, hv⟩)))
  · rcases hv with rfl | rfl | hv
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hu⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hu⟩)))
    · exact Or.inl (Or.inl ⟨hu, hv⟩)

private theorem same_insertPairs {P : Type*} [DecidableEq P] (δ : P → P → ℝ)
    {S : Finset P} {b x : P}
    (hbS : RainbowF δ (insert b S)) (hxS : RainbowF δ (insert x S))
    (hcross : ∀ s ∈ S, ∀ s' ∈ S, δ x s ≠ δ b s')
    (h1 : ∀ s ∈ S, δ x b ≠ δ b s) (h2 : ∀ s ∈ S, δ x b ≠ δ x s)
    (h3 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → δ x b ≠ δ s s')
    {u v y z : P} (hpair : InsertPair S b x u v) (hpair' : InsertPair S b x y z)
    (hn : u ≠ v) (hn' : y ≠ z) (heq : δ u v = δ y z) :
    (u = y ∧ v = z) ∨ (u = z ∧ v = y) := by
  -- Substitute the endpoints explicitly to keep the insertion points in scope.
  rcases hpair with ⟨hu, hv⟩ | ⟨hux, hv⟩ | ⟨hub, hv⟩ | ⟨hux, hvb⟩
  · rcases hpair' with ⟨hy, hz⟩ | ⟨hyx, hz⟩ | ⟨hyb, hz⟩ | ⟨hyx, hzb⟩
    · exact hxS u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
        y (mem_insert_of_mem hy) z (mem_insert_of_mem hz) hn hn' heq
    · subst y
      exact hxS u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
        x (mem_insert_self x S) z (mem_insert_of_mem hz) hn hn' heq
    · subst y
      exact hbS u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
        b (mem_insert_self b S) z (mem_insert_of_mem hz) hn hn' heq
    · subst y
      subst z
      exact (h3 u hu v hv hn heq.symm).elim
  · subst u
    rcases hpair' with ⟨hy, hz⟩ | ⟨hyx, hz⟩ | ⟨hyb, hz⟩ | ⟨hyx, hzb⟩
    · exact hxS x (mem_insert_self x S) v (mem_insert_of_mem hv)
        y (mem_insert_of_mem hy) z (mem_insert_of_mem hz) hn hn' heq
    · subst y
      exact hxS x (mem_insert_self x S) v (mem_insert_of_mem hv)
        x (mem_insert_self x S) z (mem_insert_of_mem hz) hn hn' heq
    · subst y
      exact (hcross v hv z hz heq).elim
    · subst y
      subst z
      exact (h2 v hv heq.symm).elim
  · subst u
    rcases hpair' with ⟨hy, hz⟩ | ⟨hyx, hz⟩ | ⟨hyb, hz⟩ | ⟨hyx, hzb⟩
    · exact hbS b (mem_insert_self b S) v (mem_insert_of_mem hv)
        y (mem_insert_of_mem hy) z (mem_insert_of_mem hz) hn hn' heq
    · subst y
      exact (hcross z hz v hv heq.symm).elim
    · subst y
      exact hbS b (mem_insert_self b S) v (mem_insert_of_mem hv)
        b (mem_insert_self b S) z (mem_insert_of_mem hz) hn hn' heq
    · subst y
      subst z
      exact (h1 v hv heq.symm).elim
  · subst u
    subst v
    rcases hpair' with ⟨hy, hz⟩ | ⟨hyx, hz⟩ | ⟨hyb, hz⟩ | ⟨hyx, hzb⟩
    · exact (h3 y hy z hz hn' heq).elim
    · subst y
      exact (h2 z hz heq).elim
    · subst y
      exact (h1 z hz heq).elim
    · subst y
      subst z
      exact Or.inl ⟨rfl, rfl⟩

/-- Rainbow test for an abstract symmetric distance after inserting two points. -/
theorem rainbowF_insert_insert {P : Type*} [DecidableEq P] (δ : P → P → ℝ)
    (hcomm : ∀ u v, δ u v = δ v u) (S : Finset P) (b x : P)
    (hbS : RainbowF δ (insert b S)) (hxS : RainbowF δ (insert x S))
    (hcross : ∀ s ∈ S, ∀ s' ∈ S, δ x s ≠ δ b s')
    (h1 : ∀ s ∈ S, δ x b ≠ δ b s) (h2 : ∀ s ∈ S, δ x b ≠ δ x s)
    (h3 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → δ x b ≠ δ s s') :
    RainbowF δ (insert x (insert b S)) := by
  intro u hu v hv y hy z hz hn hn' heq
  rcases insertPair_cases hu hv hn with huv | hvu
  · rcases insertPair_cases hy hz hn' with hyz | hzy
    · exact same_insertPairs δ hbS hxS hcross h1 h2 h3 huv hyz hn hn' heq
    · exact (same_insertPairs δ hbS hxS hcross h1 h2 h3 huv hzy hn hn'.symm
        (heq.trans (hcomm y z))).symm
  · rcases insertPair_cases hy hz hn' with hyz | hzy
    · rcases same_insertPairs δ hbS hxS hcross h1 h2 h3 hvu hyz hn.symm hn'
        ((hcomm v u).trans heq) with ⟨hvy, huz⟩ | ⟨hvz, huy⟩
      · exact Or.inr ⟨huz, hvy⟩
      · exact Or.inl ⟨huy, hvz⟩
    · rcases same_insertPairs δ hbS hxS hcross h1 h2 h3 hvu hzy hn.symm hn'.symm
        (((hcomm v u).trans heq).trans (hcomm y z)) with ⟨hvz, huy⟩ | ⟨hvy, huz⟩
      · exact Or.inl ⟨huy, hvz⟩
      · exact Or.inr ⟨huz, hvy⟩

/-- Rainbow test for `S ∪ {b, x}` in `ℝ^d`. -/
theorem rainbow_insert_insert (S : Finset (EuclideanSpace ℝ (Fin d))) (b x : (EuclideanSpace ℝ (Fin d)))
    (hbS : Rainbow (insert b S)) (hxS : Rainbow (insert x S))
    (hcross : ∀ s ∈ S, ∀ s' ∈ S, dist x s ≠ dist b s')
    (h1 : ∀ s ∈ S, dist x b ≠ dist b s) (h2 : ∀ s ∈ S, dist x b ≠ dist x s)
    (h3 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → dist x b ≠ dist s s') :
    Rainbow (insert x (insert b S)) :=
  rainbowF_insert_insert dist dist_comm S b x hbS hxS hcross h1 h2 h3

end E1088
