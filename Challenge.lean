/-
Copyright 2025 The Formal Conjectures Authors.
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

Modifications: this file is not a file of Formal Conjectures. It copies, without
change, five definitions from google-deepmind/formal-conjectures at commit
257e56652a37ca1bc24f201bb6eb248e558ab8c3 (see the provenance notes below), and adds
the definition `Erdos611.IsCoBipartite` and the theorem
`Erdos611.erdos_611.variants.cobipartite_bounded`.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Basic.Real.Basic

/-!
# Erdős Problem 611, co-bipartite case: no bound depending only on `c`

For a graph $G$ let $\tau(G)$ be the least number of vertices that meet every maximal clique of
$G$. Erdős Problem 611 (part i) asks whether $\tau(G) = o(n)$ for graphs $G$ on $n$ vertices
whose maximal cliques all have at least $cn$ vertices.

This file states that the following stronger bound fails for co-bipartite graphs (graphs whose
vertex set is the union of two cliques): *for every $c > 0$ there is a constant $K$, depending
only on $c$, such that every co-bipartite graph on $n$ vertices whose maximal cliques all have at
least $cn$ vertices has $\tau(G) \le K$.*

*References:*
- [erdosproblems.com/611](https://www.erdosproblems.com/611)
- [EGT92] Erdős, Paul and Gallai, Tibor and Tuza, Zsolt, *Covering the cliques of a graph with
  vertices*. Discrete Math. (1992), 279-289.
- [CH26] Cooper, Joshua and Hollars, Isaiah, *Hitting all maximal independent sets in $c$-hollow
  graphs*, arXiv:2607.15486 (2026). In complement form, Erdős Problem 611 (part i) is the
  Bollobás–Erdős–Tuza conjecture on $c$-hollow graphs; [CH26] shows that $\tau$ is not bounded
  by a function of $c$ alone for general graphs.
- [21ybv] Preprint by the GitHub user `21ybv`, Zenodo, doi:10.5281/zenodo.24820859 (2026),
  repository `21ybv/erdos-clique-transversals`. Not peer reviewed. Its Theorem 5.11 contains the
  construction that this statement concerns.

## Provenance of the copied definitions

The definitions `SimpleGraph.cliqueSizes`, `SimpleGraph.IsBigMaximalClique`,
`SimpleGraph.IsCliqueTransversal` and `SimpleGraph.cliqueTransversalNumber` are copied verbatim
from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`, and
`Erdos611.AllMaximalCliquesAtLeast` from `FormalConjectures/ErdosProblems/611.lean`, both in
google-deepmind/formal-conjectures at commit `257e56652a37ca1bc24f201bb6eb248e558ab8c3`
(Apache License 2.0). They are copied rather than imported because a Palomar Challenge may
import only Lean core and Mathlib.

## Conventions inherited from the copied definitions

* `SimpleGraph.cliqueTransversalNumber` ignores maximal cliques with one vertex (isolated
  vertices), as in Formal Conjectures (Erdős Problems 151 and 611).
* `Erdos611.AllMaximalCliquesAtLeast G k` quantifies over all maximal cliques, including those
  with one vertex.
-/

@[expose] public section

/- ## Definitions copied from Formal Conjectures

Source: `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`,
google-deepmind/formal-conjectures, commit `257e56652a37ca1bc24f201bb6eb248e558ab8c3`.
Copyright 2025 The Formal Conjectures Authors, Apache License 2.0. Copied verbatim. -/

namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

open Finset List

/-- The set of sizes of the cliques (maximal complete subgraphs) of `G`. -/
def cliqueSizes {V : Type} (G : SimpleGraph V) : Set ℕ :=
  { k | ∃ S : Finset V, Maximal (fun T : Finset V => G.IsClique (T : Set V)) S ∧ S.card = k }

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number $\tau(G)$: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices, so isolated vertices are not counted. -/
noncomputable def cliqueTransversalNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

end SimpleGraph

/- ## Definition copied from Formal Conjectures

Source: `FormalConjectures/ErdosProblems/611.lean`, google-deepmind/formal-conjectures,
commit `257e56652a37ca1bc24f201bb6eb248e558ab8c3`.
Copyright 2026 The Formal Conjectures Authors, Apache License 2.0. Copied verbatim. -/

namespace Erdos611

/-- `AllMaximalCliquesAtLeast G k` means that every maximal clique of `G` has at least `k`
vertices. -/
def AllMaximalCliquesAtLeast {V : Type} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ s ∈ G.cliqueSizes, k ≤ (s : ℝ)

/- ## New material -/

/-- A graph is co-bipartite if its vertex set is the union of two cliques `A` and `Aᶜ`.
One of the two parts may be empty, so a complete graph is co-bipartite. Equivalently, the
complement of the graph is bipartite. -/
def IsCoBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ A : Set V, G.IsClique A ∧ G.IsClique Aᶜ

/-- The clique transversal number of co-bipartite graphs is not bounded by a function of $c$
alone. That is, it is false that for every $c > 0$ there is a constant $K$ such that every
co-bipartite graph $G$ on $n$ vertices whose maximal cliques all have at least $cn$ vertices
has $\tau(G) \le K$.

The statement is the negation of this bound, with every quantifier kept inside. -/
theorem erdos_611.variants.cobipartite_bounded :
    ¬ ∀ c > (0 : ℝ), ∃ K : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      IsCoBipartite G →
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        G.cliqueTransversalNumber ≤ K := by
  sorry

end Erdos611
