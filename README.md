# Complete dispersal and mutual invasion at equal fitness

A mutant and a resident can use different graphs to disperse their offspring
while reproducing at the same rate. In this model the complete graph beats
every connected noncomplete graph in both invasion comparisons. Two
isomorphic regular graphs can nevertheless each give a uniformly introduced
mutant an advantage against the other. These results answer the three questions
posed together in Section 4 of Tkadlec, Kaveh, Chatterjee and Nowak (2023).
[Original paper, §4](https://research-explorer.ista.ac.at/download/14657/14673/2023_RoyalInterface_Tkadlec.pdf#page=9)

## Model and formal results

On a common set of $n\ge 2$ sites, choose a parent uniformly at each step.
Replace a uniformly chosen neighbor in the simple undirected graph used by the
parent's type. Write $\rho(A,B)$ for the probability that descendants of a
uniformly placed singleton mutant using $A$ eventually occupy all sites when
the residents use $B$. The Lean API takes the resident graph first. In the
code, $\rho(A,B)$ is `MoranProcess.uniformFixationProbability B A 1`.

- `NeutralCompleteGraph.fixationProbability_lt_complete` proves
  $\rho(G,K_n)<1/n$ for every connected noncomplete $G$.
- `NeutralCompleteGraph.complete_lt_fixationProbability` proves
  $\rho(K_n,G)>1/n$ under the same conditions.
- `MutualInvasion.exists_mutualInvasion` gives a connected regular graph pair
  for which both invasion probabilities strictly exceed $1/n$.
- `MutualInvasion.mutualInvasion_family` gives such a pair for every
  $n=4m$ with $m\ge 131072$. The graphs are isomorphic, both have degree
  $m-1$, and each probability is at least $585/(584n)$.

These are uniformly averaged probabilities of reaching fixation in a finite
population. The results use connected simple undirected graphs and equal
fitness. The explicit group size is sufficient for the proof. The least
possible example is undetermined.

## Proofs

For a complete-graph mutant, a weighted convexity estimate compares the
singleton average with $1/n$. When the resident graph is complete, an
occupation measure on mutant sets and an entropy inequality for pairs and
triples give the reverse comparison. [Complete-graph proof](notes/CompleteGraph.pdf)

The mutual-invasion construction exchanges edges in four cliques to make
the two types disperse through different groups while preserving all degrees.
A polynomial in the four mutant fractions controls the homogeneous groups.
A harmonic-number correction controls configurations containing a mixed
group. The maximum principle compares the resulting potential with
eventual fixation. [Mutual-invasion proof](notes/MutualInvasion.pdf)

The unique graph-choice equilibrium corollary and the $29/28$ limiting
multiplier for the four-clique construction are proved in the notes.
The four declarations named above are the Comparator selection. The
asymptotic theorem is outside that selection.

## Verification and provenance

[Challenge.lean](Challenge.lean) states all four results and contains the three
process definitions needed to read them. [Solution.lean](Solution.lean)
imports the proof modules built on the same [Moran model](MoranModel.lean).
The process definitions reproduce the common implementation in the pinned
Formal Conjectures branches, and the three question statements follow the
corresponding propositions. [Complete-graph questions, PR #11481](https://github.com/google-deepmind/formal-conjectures/pull/11481)
· [Mutual invasion, PR #11455](https://github.com/google-deepmind/formal-conjectures/pull/11455)

With Elan installed, use the committed Lean 4.36.0 and Mathlib pins.

```sh
lake exe cache get
lake --wfail build Solution
lake build Challenge
lake comparator --config=comparator.json
```

Challenge contains deliberate theorem placeholders. Each selected proof uses
only `propext`, `Quot.sound` and `Classical.choice`. Comparator's default
sandbox requires Linux. [Configuration](comparator.json)

Bo Cowgill directed the investigation. OpenAI Codex developed the proofs and
Lean formalization and checked correspondence to the source questions.
[Draft metadata and provenance](formalization.yaml) · [Apache-2.0 license](LICENSE)
