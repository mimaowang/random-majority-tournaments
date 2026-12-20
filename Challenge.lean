/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Han Wu.

The voting model is adapted from Formal Conjectures. See NOTICE.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators

/-! # Random majority tournaments and the negation of Conjecture 1.4 -/

@[expose] public section

namespace Arxiv.«2603.04174»

/-- In the `k`-majority tournament of the $2k - 1$ linear orders $\sigma_i$, vertex `u` beats vertex
`v` if `u` precedes `v` in at least `k` of the orders. The `i`-th order puts `u` before `v` when
$\sigma_i(u) < \sigma_i(v)$. -/
def Beats {n k : ℕ} (σ : Fin (2 * k - 1) → Equiv.Perm (Fin n)) (u v : Fin n) : Prop :=
  k ≤ (Finset.univ.filter fun i => σ i u < σ i v).card

/-- A set of vertices is transitive if the relation `Beats` is transitive on it. In a tournament
this means that the induced subtournament is transitive. -/
def IsTransitiveSet {n k : ℕ} (σ : Fin (2 * k - 1) → Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, Beats σ u v → Beats σ v w → Beats σ u w

/-- The size $X$ of the largest transitive set of vertices. -/
noncomputable def maxTransitiveSize {n k : ℕ} (σ : Fin (2 * k - 1) → Equiv.Perm (Fin n)) : ℕ :=
  sSup {m | ∃ S : Finset (Fin n), IsTransitiveSet σ S ∧ S.card = m}

/-- The expectation $E[X(n, k)]$ when the $2k - 1$ orders are chosen uniformly and independently. -/
noncomputable def expectedMaxTransitiveSize (n k : ℕ) : ℝ :=
  (∑ σ : Fin (2 * k - 1) → Equiv.Perm (Fin n), (maxTransitiveSize σ : ℝ)) /
    (Fintype.card (Fin (2 * k - 1) → Equiv.Perm (Fin n)) : ℝ)

/-- The growth exponent $r_k$: the infimum of the $\alpha$ with $E[X(n, k)] \le n^\alpha$ for all
large `n`. -/
noncomputable def growthExponent (k : ℕ) : ℝ :=
  sInf {α : ℝ | ∃ N : ℕ, ∀ n ≥ N, expectedMaxTransitiveSize n k ≤ (n : ℝ) ^ α}

end Arxiv.«2603.04174»

open Arxiv.«2603.04174»

namespace MajorityProof

/-- Negation of Shapira and Yuster, Conjecture 1.4. -/
theorem not_growthExponent_isBigO :
    ¬ (∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → growthExponent k ≤ C / k) := by
  sorry

end MajorityProof
