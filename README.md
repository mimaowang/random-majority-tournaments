# Transitive sets in random majority tournaments

**Conjecture 1.4 of [Shapira and Yuster](https://arxiv.org/abs/2603.04174) is false.** Suppose $2k-1$ voters independently rank $n$ alternatives, with every ranking equally likely. How many alternatives can we keep if all pairwise majority votes among them must agree with a single ranking?

Write $X(n,k)$ for the largest number we can keep after seeing the votes. For fixed $k$, let $r_k$ be the infimum of the exponents $a$ for which $\mathbb{E}X(n,k) \le n^a$ for all sufficiently large $n$. The conjecture asks whether a single constant bounds $k r_k$ for every positive $k$. The [Lean proof](Proof.lean) constructs electorates for which this product is arbitrarily large.

## Proof idea

Give each alternative a score from each voter. Divide the score space into boxes, one coordinate per voter. The construction orders a list of boxes so that a strict majority of coordinates increase between any earlier box and any later one. After the scores are drawn, we can keep one alternative from each occupied box on the list.

The boxes are indexed by binary strings. For any two strings, the first bit where they differ gives their intended order. The proof counts enough coordinates that respect this order to obtain a strict majority for every pair. Repeating the construction at finer scales lets the number of alternatives grow while keeping the voters fixed.

The proof uses the five definitions from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/8aafe4c9d98d6a340663a34a89c7a45f1cbdda0c/FormalConjectures/Arxiv/2603.04174/MajorityTournaments.lean). The theorem `MajorityProof.not_growthExponent_isBigO` proves the negation of `Arxiv.«2603.04174».growthExponent_isBigO`.

## Reproduce the proof

Install [Elan](https://lean-lang.org/install/) and Git. From the repository root run

```sh
lake exe cache get
lake build
```

[Check.lean](Check.lean) checks the proposition and rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`. The repository pins the Lean toolchain and Mathlib revision.

## Prior work and authorship

[Will Sawin's construction](https://mathoverflow.net/a/206245) also gives a qualitative counterexample when combined with the argument transferring increasing lists to random rankings. For earlier work on increasing tuples and lexicographic products see [Gowers and Long](https://arxiv.org/abs/1609.08688).

**Han Wu.** I worked with OpenAI Codex to develop the mathematical proof and formalize it in Lean.

[Apache License 2.0](LICENSE) · [Source attribution](NOTICE)
