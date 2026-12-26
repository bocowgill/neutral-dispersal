/-
Copyright 2026 The Formal Conjectures Authors.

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

public import Mathlib

/-!
# Fixation under neutral competition between dispersal graphs

A parent is chosen uniformly and its offspring replaces a uniformly chosen
neighbor in the graph of the parent's type. Residents and mutants have equal
fitness and may use different connected simple undirected graphs on the same
sites. The initial mutant is placed uniformly. The first graph argument of
`uniformFixationProbability` is the resident graph.

The two complete-graph comparisons and the mutual-invasion question are
from section 4 of Tkadlec, Kaveh, Chatterjee and Nowak (2023).
https://doi.org/10.1098/rsif.2023.0355

The family theorem supplies isomorphic regular witnesses and a uniform
quantitative lower bound. Here mutual invasion refers to the probability
that a single mutant reaches fixation in a finite population.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace MoranProcess

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- Probability that all vertices are mutant within `t` steps, starting from the mutant set `S`.
The first graph is used by residents and the second by mutants. An isolated parent leaves the
configuration unchanged. The fitness of a mutant is `r` (assumed positive in the Moran model). -/
noncomputable def fixationProbabilityWithin (resident mutant : SimpleGraph V) (r : ℝ≥0) :
    ℕ → Finset V → ℝ≥0∞
  | 0, S => if S = Finset.univ then 1 else 0
  | t + 1, S =>
    if S = Finset.univ then 1 else if S = ∅ then 0 else
      let fitness (v : V) : ℝ≥0∞ := if v ∈ S then r else 1
      (∑ v, fitness v *
        (let neighbors := Finset.univ.filter fun w ↦
          (if v ∈ S then mutant else resident).Adj v w
         if neighbors = ∅ then fixationProbabilityWithin resident mutant r t S else
           (∑ w ∈ neighbors, fixationProbabilityWithin resident mutant r t
              (if v ∈ S then insert w S else S.erase w)) / neighbors.card)) /
        (∑ v, fitness v)

/-- Probability of eventual fixation, as the supremum of the finite-time fixation probabilities. -/
noncomputable def fixationProbability (resident mutant : SimpleGraph V) (r : ℝ≥0)
    (S : Finset V) : ℝ≥0∞ :=
  ⨆ t, fixationProbabilityWithin resident mutant r t S

/-- Probability of fixation starting from a single mutant at a uniformly chosen vertex in a
nonempty population. -/
noncomputable def uniformFixationProbability (resident mutant : SimpleGraph V) (r : ℝ≥0) :
    ℝ≥0∞ :=
  (∑ v, fixationProbability resident mutant r {v}) / Fintype.card V

end MoranProcess

namespace NeutralCompleteGraph

/-- If a neutral mutant disperses on a connected noncomplete graph $G$ while the residents
use the complete graph $K_n$, is $\rho(G,K_n)<1/n$? -/
theorem fixationProbability_lt_complete (n : ℕ) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (hne : G ≠ ⊤) :
    MoranProcess.uniformFixationProbability ⊤ G 1 < 1 / (n : ℝ≥0∞) := by
  sorry

/-- If a neutral mutant disperses on the complete graph $K_n$ while the residents
use a connected noncomplete graph $G$, is $\rho(K_n,G)>1/n$? -/
theorem complete_lt_fixationProbability (n : ℕ) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (hne : G ≠ ⊤) :
    1 / (n : ℝ≥0∞) < MoranProcess.uniformFixationProbability G ⊤ 1 := by
  sorry

end NeutralCompleteGraph

namespace MutualInvasion

open scoped Classical in

/-- For every sufficiently large group size the two graphs can even have the
same degree and be isomorphic. Each direction beats neutrality by a factor of
at least 585/584. -/
theorem mutualInvasion_family (m : ℕ) (hm : 131072 ≤ m) :
    ∃ G H : SimpleGraph (Fin (4*m)),
      G.Connected ∧ H.Connected ∧ G.IsRegularOfDegree (m-1) ∧ H.IsRegularOfDegree (m-1) ∧
      Nonempty (SimpleGraph.Iso G H) ∧
      (585 / 584 : ℝ≥0∞) / ((4*m : ℕ) : ℝ≥0∞) ≤ MoranProcess.uniformFixationProbability H G 1 ∧
      (585 / 584 : ℝ≥0∞) / ((4*m : ℕ) : ℝ≥0∞) ≤ MoranProcess.uniformFixationProbability G H 1 := by
  sorry

open scoped Classical in

/-- Do there exist two connected regular graphs $G,H$ on the same $n$ vertices such that both
$\rho(G,H)>1/n$ and $\rho(H,G)>1/n$? The graphs may have different regular degrees. -/
theorem exists_mutualInvasion :
    ∃ (n d e : ℕ) (G H : SimpleGraph (Fin n)), 2 ≤ n ∧
      G.Connected ∧ H.Connected ∧ G.IsRegularOfDegree d ∧ H.IsRegularOfDegree e ∧
      1 / (n : ℝ≥0∞) < MoranProcess.uniformFixationProbability H G 1 ∧
      1 / (n : ℝ≥0∞) < MoranProcess.uniformFixationProbability G H 1 := by
  sorry

end MutualInvasion
