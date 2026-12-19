module

import Proof
meta import Lean.Util.CollectAxioms

/-! # Check the negative answer to Conjecture 1.4 -/

open Arxiv.«2603.04174»

example : ¬ (∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → growthExponent k ≤ C / k) :=
  MajorityProof.not_growthExponent_isBigO

#print axioms MajorityProof.not_growthExponent_isBigO

run_cmd do
  for ax in ← Lean.collectAxioms ``MajorityProof.not_growthExponent_isBigO do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
