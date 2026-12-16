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

Modifications: this file is not a file of Formal Conjectures. It repeats, without change, the six
definitions of `Challenge.lean` (five of them copied from google-deepmind/formal-conjectures at
commit 257e56652a37ca1bc24f201bb6eb248e558ab8c3), and proves the theorem
`Erdos611.erdos_611.variants.cobipartite_bounded`.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem 611, co-bipartite case: proof of `cobipartite_bounded`

The six definitions below are repeated verbatim from `Challenge.lean`; Comparator checks that
they and the theorem `Erdos611.erdos_611.variants.cobipartite_bounded` coincide with the
Challenge.

## Construction

Let `H` be the *rook board with reservoirs*: the `L·k` squares of an `L × k` board, two squares
adjacent when they share a row or a column, and, for each row, `w` independent reservoir vertices
adjacent exactly to the `k` squares of their row (construction 5.1 of the preprint by the GitHub
user `21ybv`, Zenodo, doi:10.5281/zenodo.24820859). Let `K = Hᶜ`, so the maximal cliques of `K`
are the maximal independent sets of `H`.

* `tau_rooks`: `k + 1 ≤ τ(K)`. A set `T` of at most `k` vertices is avoided by a maximal clique:
  the rows holding reservoir vertices of `T` are matched to distinct columns by a cyclic shift
  chosen outside the at most `k - 1` shifts forbidden by the squares of `T`; every other row
  contributes a reservoir vertex.
* Reservoir vertices are *simplicial* in `K`, and every clique of `K` is adjacent to at least
  `(L - k)·w` of them (`covered_rooks`).
* `coDouble K`, on two copies of the vertex set, each a clique, with `u` (left) adjacent to `v`
  (right) iff `u = v` or `K.Adj u v`, is co-bipartite (`coDouble_coBipartite`), satisfies
  `τ(K) ≤ τ(coDouble K)` (`tau_le_tau_coDouble`, by lifting maximal cliques), and has all maximal
  cliques of size at least the number of reservoir vertices covered by any clique
  (`coDouble_allMaximalCliquesAtLeast`).

With `L = 2k` and `w = k`, `coDouble K` is co-bipartite on `n = 8k²` vertices, all its maximal
cliques have at least `k² = n/8` vertices, and `τ ≥ k + 1`. This contradicts the bound for
`c = 1/8` as soon as `k > K`.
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

end Erdos611

/- ## Proof -/

set_option linter.style.longLine false

open Finset SimpleGraph

namespace Erdos611.CoBipartiteProof

variable {n : ℕ}

/- ### The co-double: two copies of `Fin n`, each a clique -/

/-- Left copy. -/
def inL (v : Fin n) : Fin (n + n) := finSumFinEquiv (Sum.inl v)
/-- Right copy. -/
def inR (v : Fin n) : Fin (n + n) := finSumFinEquiv (Sum.inr v)

lemma inL_injective : Function.Injective (inL (n := n)) := by
  intro a b h; exact Sum.inl_injective (finSumFinEquiv.injective h)
lemma inR_injective : Function.Injective (inR (n := n)) := by
  intro a b h; exact Sum.inr_injective (finSumFinEquiv.injective h)
lemma inL_ne_inR (a b : Fin n) : inL a ≠ inR b := by
  intro h; exact Sum.inl_ne_inr (finSumFinEquiv.injective h)

lemma cases_fin (i : Fin (n + n)) : (∃ v, i = inL v) ∨ (∃ v, i = inR v) := by
  rcases h : finSumFinEquiv.symm i with v | v
  · left; exact ⟨v, by rw [inL, ← h]; simp⟩
  · right; exact ⟨v, by rw [inR, ← h]; simp⟩

/-- Adjacency relation of the co-double, on `Fin n ⊕ Fin n`. -/
def rel (K : SimpleGraph (Fin n)) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop
  | .inl _, .inl _ => True
  | .inr _, .inr _ => True
  | .inl u, .inr v => u = v ∨ K.Adj u v
  | .inr u, .inl v => u = v ∨ K.Adj u v

/-- The co-double of `K`: the complement of the bipartite double cover of `Kᶜ`. -/
def coDouble (K : SimpleGraph (Fin n)) : SimpleGraph (Fin (n + n)) :=
  SimpleGraph.fromRel fun i j => rel K (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

variable (K : SimpleGraph (Fin n))

@[simp] lemma adj_LL (u v : Fin n) : (coDouble K).Adj (inL u) (inL v) ↔ u ≠ v := by
  rw [coDouble, fromRel_adj]
  simp only [inL, Equiv.symm_apply_apply, rel, or_self, and_true]
  exact (inL_injective (n := n)).ne_iff

@[simp] lemma adj_RR (u v : Fin n) : (coDouble K).Adj (inR u) (inR v) ↔ u ≠ v := by
  rw [coDouble, fromRel_adj]
  simp only [inR, Equiv.symm_apply_apply, rel, or_self, and_true]
  exact (inR_injective (n := n)).ne_iff

@[simp] lemma adj_LR (u v : Fin n) : (coDouble K).Adj (inL u) (inR v) ↔ u = v ∨ K.Adj u v := by
  simp only [coDouble, fromRel_adj, inL, inR, Equiv.symm_apply_apply, rel]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  · intro h
    exact ⟨inL_ne_inR u v, Or.inl h⟩

@[simp] lemma adj_RL (u v : Fin n) : (coDouble K).Adj (inR u) (inL v) ↔ u = v ∨ K.Adj u v := by
  rw [SimpleGraph.adj_comm, adj_LR]
  constructor <;> rintro (h | h)
  · exact Or.inl h.symm
  · exact Or.inr h.symm
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem coDouble_coBipartite : IsCoBipartite (coDouble K) := by
  refine ⟨Set.range inL, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
    rw [adj_LL]; exact fun h => hne (h ▸ rfl)
  · have hc : (Set.range (inL (n := n)))ᶜ = Set.range inR := by
      ext i
      constructor
      · intro hi
        rcases cases_fin i with ⟨v, rfl⟩ | ⟨v, rfl⟩
        · exact absurd ⟨v, rfl⟩ hi
        · exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩ ⟨w, hw⟩
        exact inL_ne_inR w v hw
    rw [hc]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
    rw [adj_RR]; exact fun h => hne (h ▸ rfl)

/- ### Lifting maximal cliques -/

/-- The lift of a set of vertices: its two copies. -/
def lift (C : Finset (Fin n)) : Finset (Fin (n + n)) :=
  C.map ⟨inL, inL_injective⟩ ∪ C.map ⟨inR, inR_injective⟩

lemma mem_lift_L {C : Finset (Fin n)} {v : Fin n} : inL v ∈ lift C ↔ v ∈ C := by
  simp only [lift, mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨w, hw, h⟩ | ⟨w, _, h⟩)
    · exact inL_injective h ▸ hw
    · exact absurd h.symm (inL_ne_inR v w)
  · intro h; exact Or.inl ⟨v, h, rfl⟩

lemma mem_lift_R {C : Finset (Fin n)} {v : Fin n} : inR v ∈ lift C ↔ v ∈ C := by
  simp only [lift, mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨w, _, h⟩ | ⟨w, hw, h⟩)
    · exact absurd h (inL_ne_inR w v)
    · exact inR_injective h ▸ hw
  · intro h; exact Or.inr ⟨v, h, rfl⟩

lemma card_lift (C : Finset (Fin n)) : (lift C).card = 2 * C.card := by
  rw [lift, card_union_of_disjoint, card_map, card_map]
  · ring
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hi hi'
    obtain ⟨a, _, rfl⟩ := hi
    obtain ⟨b, _, hb⟩ := hi'
    exact inL_ne_inR a b hb.symm

/-- A vertex adjacent to every other member of a maximal clique belongs to it. -/
lemma mem_of_maximal {C : Finset (Fin n)}
    (hC : Maximal (fun T : Finset (Fin n) => K.IsClique (T : Set (Fin n))) C) (w : Fin n)
    (hw : ∀ c ∈ C, c ≠ w → K.Adj w c) : w ∈ C := by
  have hcl : K.IsClique ((insert w C : Finset _) : Set (Fin n)) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert]
    exact ⟨hC.1, fun b hb hwb => hw b hb (Ne.symm hwb)⟩
  exact hC.2 hcl (Finset.subset_insert w C) (Finset.mem_insert_self w C)

theorem lift_maximal {C : Finset (Fin n)}
    (hC : Maximal (fun T : Finset (Fin n) => K.IsClique (T : Set (Fin n))) C) :
    Maximal (fun T : Finset (Fin (n + n)) => (coDouble K).IsClique (T : Set (Fin (n + n))))
      (lift C) := by
  have hcl : (coDouble K).IsClique ((lift C : Finset _) : Set (Fin (n + n))) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe] at hi hj
    rcases cases_fin i with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rcases cases_fin j with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [adj_LL]; exact fun h => hij (h ▸ rfl)
    · rw [adj_LR]
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr (hC.1 (mem_lift_L.1 hi) (mem_lift_R.1 hj) huv)
    · rw [adj_RL]
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr (hC.1 (mem_lift_R.1 hi) (mem_lift_L.1 hj) huv)
    · rw [adj_RR]; exact fun h => hij (h ▸ rfl)
  refine ⟨hcl, fun T hT hsub => ?_⟩
  intro i hi
  rcases cases_fin i with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · apply mem_lift_L.2
    apply mem_of_maximal K hC w
    intro c hc hcw
    have h1 : inR c ∈ T := hsub (mem_lift_R.2 hc)
    have := hT (Finset.mem_coe.2 hi) (Finset.mem_coe.2 h1) (inL_ne_inR w c)
    rw [adj_LR] at this
    exact this.resolve_left (Ne.symm hcw)
  · apply mem_lift_R.2
    apply mem_of_maximal K hC w
    intro c hc hcw
    have h1 : inL c ∈ T := hsub (mem_lift_L.2 hc)
    have := hT (Finset.mem_coe.2 hi) (Finset.mem_coe.2 h1) (Ne.symm (inL_ne_inR c w))
    rw [adj_RL] at this
    exact this.resolve_left (Ne.symm hcw)

/- ### `τ(K) ≤ τ(coDouble K)` -/

/-- The base vertex of a vertex of the co-double. -/
def base (i : Fin (n + n)) : Fin n := Sum.elim id id (finSumFinEquiv.symm i)

@[simp] lemma base_inL (v : Fin n) : base (inL v) = v := by
  simp only [base, inL, Equiv.symm_apply_apply, Sum.elim_inl, id]
@[simp] lemma base_inR (v : Fin n) : base (inR v) = v := by
  simp only [base, inR, Equiv.symm_apply_apply, Sum.elim_inr, id]

theorem tau_le_tau_coDouble :
    K.cliqueTransversalNumber ≤ (coDouble K).cliqueTransversalNumber := by
  classical
  -- an optimal transversal of the co-double exists (the whole vertex set is a transversal)
  have hne : {k | ∃ T : Finset (Fin (n + n)), (coDouble K).IsCliqueTransversal T ∧ T.card = k}.Nonempty := by
    refine ⟨Finset.univ.card, Finset.univ, ?_, rfl⟩
    intro s hs
    obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.1 (by have := hs.2; omega)
    exact ⟨v, hv, Finset.mem_univ v⟩
  obtain ⟨T, hT, hcard⟩ := Nat.sInf_mem hne
  have hT' : K.IsCliqueTransversal (T.image base) := by
    intro s hs
    have hbig : (coDouble K).IsBigMaximalClique (lift s) := by
      refine ⟨lift_maximal K hs.1, ?_⟩
      rw [card_lift]; have := hs.2; omega
    obtain ⟨i, hi, hiT⟩ := hT _ hbig
    refine ⟨base i, ?_, Finset.mem_image_of_mem base hiT⟩
    rcases cases_fin i with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · simpa using mem_lift_L.1 hi
    · simpa using mem_lift_R.1 hi
  calc K.cliqueTransversalNumber ≤ (T.image base).card := Nat.sInf_le ⟨_, hT', rfl⟩
    _ ≤ T.card := Finset.card_image_le
    _ = (coDouble K).cliqueTransversalNumber := hcard

/- ### Large maximal cliques of the co-double: simplicial leaves -/

/-- `ℓ` is *simplicial for non-neighbours* in `K`: its non-neighbours (other than itself) are
pairwise non-adjacent. In `H = Kᶜ`, the neighbourhood of `ℓ` is a clique. -/
def Simplicial (ℓ : Fin n) : Prop :=
  ∀ x y : Fin n, x ≠ ℓ → y ≠ ℓ → x ≠ y → ¬ K.Adj ℓ x → ¬ K.Adj ℓ y → ¬ K.Adj x y

open Classical in
/-- The leaves of `L` covered by `S`: those in `S` or adjacent to every vertex of `S`. -/
noncomputable def covered (L S : Finset (Fin n)) : Finset (Fin n) :=
  L.filter fun ℓ => ∀ s ∈ S, s = ℓ ∨ K.Adj s ℓ

/-- If all leaves of `L` are simplicial and every clique `S` of `K` covers at least `c·|L|` leaves,
then every maximal clique of the co-double has at least `c·|L|` vertices.

A maximal clique `M` of the co-double is `A` (left) `⊔ B` (right), and `S = A ∩ B` is a clique of
`K`. A leaf outside `A ∪ B` has a non-neighbour in `A` and one in `B`; they are equal (simpliciality
and cross adjacency), hence lie in `S`, so the leaf is not covered by `S`. -/
theorem coDouble_allMaximalCliquesAtLeast (L : Finset (Fin n)) (c : ℝ)
    (hsimp : ∀ ℓ ∈ L, Simplicial K ℓ)
    (hcov : ∀ S : Finset (Fin n), K.IsClique (S : Set (Fin n)) →
      c * (L.card : ℝ) ≤ ((covered K L S).card : ℝ)) :
    AllMaximalCliquesAtLeast (coDouble K) (c * (L.card : ℝ)) := by
  classical
  rintro _ ⟨M, hM, rfl⟩
  set A : Finset (Fin n) := univ.filter fun v => inL v ∈ M with hA
  set B : Finset (Fin n) := univ.filter fun v => inR v ∈ M with hB
  have hcross : ∀ a ∈ A, ∀ b ∈ B, a = b ∨ K.Adj a b := by
    intro a ha b hb
    have := hM.1 (Finset.mem_coe.2 (mem_filter.1 ha).2) (Finset.mem_coe.2 (mem_filter.1 hb).2)
      (inL_ne_inR a b)
    rwa [adj_LR] at this
  -- maximality: a vertex missing on one side has a non-neighbour on the other side
  have hmem : ∀ i, (∀ j ∈ M, j ≠ i → (coDouble K).Adj i j) → i ∈ M := by
    intro i hi
    have hcl : (coDouble K).IsClique ((insert i M : Finset _) : Set (Fin (n + n))) := by
      rw [Finset.coe_insert, SimpleGraph.isClique_insert]
      exact ⟨hM.1, fun b hb hib => hi b hb (Ne.symm hib)⟩
    exact hM.2 hcl (Finset.subset_insert i M) (Finset.mem_insert_self i M)
  have hnotA : ∀ v, v ∉ A → ∃ b ∈ B, b ≠ v ∧ ¬ K.Adj v b := by
    intro v hv
    by_contra hcon
    push Not at hcon
    apply hv
    refine mem_filter.2 ⟨mem_univ _, hmem _ fun j hj hji => ?_⟩
    rcases cases_fin j with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [adj_LL]; exact fun h => hji (h ▸ rfl)
    · rw [adj_LR]
      by_cases hwv : w = v
      · exact Or.inl hwv.symm
      · exact Or.inr (hcon w (mem_filter.2 ⟨mem_univ _, hj⟩) hwv)
  have hnotB : ∀ v, v ∉ B → ∃ a ∈ A, a ≠ v ∧ ¬ K.Adj v a := by
    intro v hv
    by_contra hcon
    push Not at hcon
    apply hv
    refine mem_filter.2 ⟨mem_univ _, hmem _ fun j hj hji => ?_⟩
    rcases cases_fin j with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [adj_RL]
      by_cases hwv : w = v
      · exact Or.inl hwv.symm
      · exact Or.inr (hcon w (mem_filter.2 ⟨mem_univ _, hj⟩) hwv)
    · rw [adj_RR]; exact fun h => hji (h ▸ rfl)
  -- S = A ∩ B is a clique of K
  set S := A ∩ B with hS
  have hSclique : K.IsClique (S : Set (Fin n)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, hS, mem_inter] at ha hb
    exact (hcross a ha.1 b hb.2).resolve_left hab
  -- the leaves covered by S lie in A ∪ B
  have hsub : covered K L S ⊆ A ∪ B := by
    intro ℓ hℓ
    obtain ⟨hℓL, hcovℓ⟩ := mem_filter.1 hℓ
    by_contra hout
    rw [mem_union, not_or] at hout
    obtain ⟨b, hb, hbne, hbadj⟩ := hnotA ℓ hout.1
    obtain ⟨a, ha, hane, haadj⟩ := hnotB ℓ hout.2
    have hab : a = b := by
      by_contra hab
      rcases hcross a ha b hb with h | h
      · exact hab h
      · exact hsimp ℓ hℓL a b hane hbne hab haadj hbadj h
    subst hab
    rcases hcovℓ a (mem_inter.2 ⟨ha, hb⟩) with h | h
    · exact hane h
    · exact haadj (K.adj_symm h)
  -- counting
  have hcardM : (A ∪ B).card ≤ M.card := by
    calc (A ∪ B).card ≤ A.card + B.card := card_union_le A B
      _ = (M.filter fun i => ∃ v, i = inL v).card + (M.filter fun i => ∃ v, i = inR v).card := by
          congr 1
          · refine card_bij (fun v _ => inL v) ?_ ?_ ?_
            · intro v hv; exact mem_filter.2 ⟨(mem_filter.1 hv).2, v, rfl⟩
            · intro a _ b _ h; exact inL_injective h
            · intro i hi
              obtain ⟨hiM, v, rfl⟩ := mem_filter.1 hi
              exact ⟨v, mem_filter.2 ⟨mem_univ _, hiM⟩, rfl⟩
          · refine card_bij (fun v _ => inR v) ?_ ?_ ?_
            · intro v hv; exact mem_filter.2 ⟨(mem_filter.1 hv).2, v, rfl⟩
            · intro a _ b _ h; exact inR_injective h
            · intro i hi
              obtain ⟨hiM, v, rfl⟩ := mem_filter.1 hi
              exact ⟨v, mem_filter.2 ⟨mem_univ _, hiM⟩, rfl⟩
      _ = M.card := by
          rw [← card_union_of_disjoint]
          · congr 1
            ext i
            simp only [mem_union, mem_filter]
            constructor
            · rintro (h | h) <;> exact h.1
            · intro hi
              rcases cases_fin i with h | h
              · exact Or.inl ⟨hi, h⟩
              · exact Or.inr ⟨hi, h⟩
          · rw [Finset.disjoint_left]
            intro i hi hi'
            obtain ⟨_, v, rfl⟩ := mem_filter.1 hi
            obtain ⟨_, w, hw⟩ := mem_filter.1 hi'
            exact inL_ne_inR v w hw
  calc c * (L.card : ℝ) ≤ ((covered K L S).card : ℝ) := hcov S hSclique
    _ ≤ (M.card : ℝ) := by exact_mod_cast (card_le_card hsub).trans hcardM

end Erdos611.CoBipartiteProof

namespace Erdos611.CoBipartiteProof

/- ### A set avoided by a "dominating" clique is not a transversal -/

theorem not_transversal_of {m : ℕ} (K : SimpleGraph (Fin m)) (T J : Finset (Fin m))
    (hJ : K.IsClique (J : Set (Fin m))) (hJT : Disjoint J T)
    (hcov : ∀ t ∈ T, ∃ j ∈ J, t ≠ j ∧ ¬ K.Adj t j)
    (h2 : ∀ M : Finset (Fin m), Maximal (fun S : Finset (Fin m) => K.IsClique (S : Set (Fin m))) M →
      2 ≤ M.card) :
    ¬ K.IsCliqueTransversal T := by
  classical
  intro hT
  set 𝒦 := (univ : Finset (Finset (Fin m))).filter
    fun S : Finset (Fin m) => K.IsClique (S : Set (Fin m)) ∧ J ⊆ S ∧ Disjoint S T
  have hJ𝒦 : J ∈ 𝒦 := mem_filter.2 ⟨mem_univ _, hJ, subset_rfl, hJT⟩
  obtain ⟨S, hS𝒦, hSmax⟩ := Finset.exists_max_image 𝒦 Finset.card ⟨J, hJ𝒦⟩
  obtain ⟨-, hScl, hJS, hST⟩ := mem_filter.1 hS𝒦
  have hSmaximal : Maximal (fun S : Finset (Fin m) => K.IsClique (S : Set (Fin m))) S := by
    refine ⟨hScl, fun S' hS' hSS' => ?_⟩
    have hS'T : Disjoint S' T := by
      rw [Finset.disjoint_left]
      intro x hxS' hxT
      obtain ⟨y, hyJ, hxy, hnadj⟩ := hcov x hxT
      exact hnadj (hS' hxS' (hSS' (hJS hyJ)) hxy)
    have hle := hSmax S' (mem_filter.2 ⟨mem_univ _, hS', hJS.trans hSS', hS'T⟩)
    exact (Finset.eq_of_subset_of_card_le hSS' hle).ge
  obtain ⟨v, hvS, hvT⟩ := hT S ⟨hSmaximal, h2 S hSmaximal⟩
  exact Finset.disjoint_left.1 hST hvS hvT

/- ### The rook board with reservoirs -/

section rooks

variable (L k w : ℕ)

/-- Vertices: squares `(row, column)` and reservoir vertices `(row, index)`. -/
abbrev Pt := (Fin L × Fin k) ⊕ (Fin L × Fin w)

/-- Adjacency of `H`, the rook board with reservoirs. -/
def hrel : Pt L k w → Pt L k w → Prop
  | .inl p, .inl q => p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)
  | .inl p, .inr r => p.1 = r.1
  | .inr r, .inl p => r.1 = p.1
  | .inr _, .inr _ => False

variable {L k w}

lemma hrel_symm (x y : Pt L k w) : hrel L k w x y → hrel L k w y x := by
  rcases x with p | r <;> rcases y with q | s <;> simp only [hrel]
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨Ne.symm h1, Or.inl h2.symm⟩
    · exact ⟨Ne.symm h1, Or.inr h2.symm⟩
  · exact Eq.symm
  · exact Eq.symm
  · exact id

variable (L k w)

/-- Encoding of the vertices by `Fin (L*k + L*w)`. -/
def enc : Fin (L * k + L * w) ≃ Pt L k w :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

/-- `K = Hᶜ` on `Fin (L*k + L*w)`: its maximal cliques are the maximal independent sets of `H`. -/
def Krooks : SimpleGraph (Fin (L * k + L * w)) :=
  SimpleGraph.fromRel fun u v => ¬ hrel L k w (enc L k w u) (enc L k w v)

variable {L k w}

lemma krooks_adj (u v : Fin (L * k + L * w)) :
    (Krooks L k w).Adj u v ↔ u ≠ v ∧ ¬ hrel L k w (enc L k w u) (enc L k w v) := by
  simp only [Krooks, fromRel_adj]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h, h'⟩
    · exact ⟨h, fun hh => h' (hrel_symm _ _ hh)⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, Or.inl h'⟩

/-- For distinct vertices, non-adjacency in `K` is adjacency in `H`. -/
lemma krooks_not_adj {u v : Fin (L * k + L * w)} (huv : u ≠ v) :
    ¬ (Krooks L k w).Adj u v ↔ hrel L k w (enc L k w u) (enc L k w v) := by
  rw [krooks_adj]; simp [huv]

end rooks

section tau

variable {L k w : ℕ}

/-- Square vertex. -/
def sq (q : Fin L × Fin k) : Fin (L * k + L * w) := (enc L k w).symm (Sum.inl q)
/-- Reservoir vertex. -/
def res (r : Fin L × Fin w) : Fin (L * k + L * w) := (enc L k w).symm (Sum.inr r)

@[simp] lemma enc_sq (q : Fin L × Fin k) : enc L k w (sq q) = Sum.inl q := by simp [sq]
@[simp] lemma enc_res (r : Fin L × Fin w) : enc L k w (res r) = Sum.inr r := by simp [res]

lemma cases_pt (u : Fin (L * k + L * w)) : (∃ q, u = sq (w := w) q) ∨ (∃ r, u = res (k := k) r) := by
  rcases h : enc L k w u with q | r
  · left; exact ⟨q, by rw [sq, ← h]; simp⟩
  · right; exact ⟨r, by rw [res, ← h]; simp⟩

lemma sq_injective : Function.Injective (sq (L := L) (k := k) (w := w)) := by
  intro a b h; simpa [sq] using h
lemma res_injective : Function.Injective (res (L := L) (k := k) (w := w)) := by
  intro a b h; simpa [res] using h
lemma sq_ne_res (q : Fin L × Fin k) (r : Fin L × Fin w) : sq (w := w) q ≠ res (k := k) r := by
  intro h; have := congrArg (enc L k w) h; simp at this

/-- `τ(K) ≥ k + 1`: every set `T` of at most `k` vertices is avoided by a maximal independent set
of the board. Let `R` be the rows of the reservoir vertices of `T` and `D` the squares of `T`; the
rows of `R` are matched to distinct columns by `ρ ↦ ι ρ + s`, the shift `s` being chosen outside
the at most `|D| < k` forbidden shifts; every other row receives a reservoir vertex. -/
theorem tau_rooks (hk : 1 ≤ k) (hw : 1 ≤ w)
    (h2 : ∀ M : Finset (Fin (L * k + L * w)),
      Maximal (fun S : Finset _ => (Krooks L k w).IsClique (S : Set _)) M → 2 ≤ M.card) :
    k + 1 ≤ (Krooks L k w).cliqueTransversalNumber := by
  classical
  have : NeZero k := ⟨by omega⟩
  by_contra hlt
  push Not at hlt
  have hne : {t | ∃ T : Finset (Fin (L * k + L * w)), (Krooks L k w).IsCliqueTransversal T ∧
      T.card = t}.Nonempty := by
    refine ⟨_, Finset.univ, ?_, rfl⟩
    intro s hs
    obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.1 (by have := hs.2; omega)
    exact ⟨v, hv, Finset.mem_univ v⟩
  obtain ⟨T, hT, hTc⟩ := Nat.sInf_mem hne
  rw [← cliqueTransversalNumber] at hTc
  have hTk : T.card ≤ k := by omega
  -- data of T
  set D : Finset (Fin L × Fin k) := univ.filter fun q => sq (w := w) q ∈ T with hD
  set Pr : Finset (Fin L × Fin w) := univ.filter fun r => res (k := k) r ∈ T with hPr
  set R : Finset (Fin L) := Pr.image Prod.fst with hR
  have hDPr : D.card + Pr.card ≤ T.card := by
    have hdisj : Disjoint (D.map ⟨sq, sq_injective⟩) (Pr.map ⟨res, res_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx hx'
      obtain ⟨q, _, rfl⟩ := hx
      obtain ⟨r, _, hr⟩ := hx'
      exact sq_ne_res q r hr.symm
    have hsub : D.map ⟨sq, sq_injective⟩ ∪ Pr.map ⟨res, res_injective⟩ ⊆ T := by
      intro x hx
      rcases mem_union.1 hx with hx | hx <;>
        · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
          obtain ⟨q, hq, rfl⟩ := hx
          exact (mem_filter.1 hq).2
    have := card_le_card hsub
    rwa [card_union_of_disjoint hdisj, card_map, card_map] at this
  have hRPr : R.card ≤ Pr.card := card_image_le
  have hRk : R.card ≤ k := by omega
  -- injection of the rows of R into the columns
  let ι : Fin L → Fin k := fun ρ =>
    if h : ρ ∈ R then Fin.castLE hRk (R.equivFin ⟨ρ, h⟩) else 0
  have hι : ∀ ρ ∈ R, ∀ ρ' ∈ R, ι ρ = ι ρ' → ρ = ρ' := by
    intro ρ hρ ρ' hρ' h
    simp only [ι, hρ, hρ', ↓reduceDIte] at h
    have := R.equivFin.injective (Fin.castLE_injective hRk h)
    exact congrArg Subtype.val this
  -- an admissible shift
  obtain ⟨s, hs⟩ : ∃ s : Fin k, ∀ q ∈ D, q.1 ∈ R → q.2 ≠ ι q.1 + s := by
    by_cases hR0 : R = ∅
    · exact ⟨0, fun q _ hq => absurd hq (by simp [hR0])⟩
    · have hRpos : 0 < R.card := Finset.card_pos.2 (Finset.nonempty_of_ne_empty hR0)
      set B : Finset (Fin k) := D.image fun q => q.2 - ι q.1 with hB
      have hBc : B.card < k := by
        have : B.card ≤ D.card := card_image_le
        omega
      have : B ≠ univ := by
        intro h; rw [h, card_univ, Fintype.card_fin] at hBc; omega
      obtain ⟨s, hsB⟩ : ∃ s, s ∉ B := by
        by_contra hall; push Not at hall
        exact this (eq_univ_of_forall hall)
      refine ⟨s, fun q hq _ heq => hsB ?_⟩
      exact mem_image.2 ⟨q, hq, by rw [heq]; abel⟩
  -- the clique J
  set Jsq : Finset (Fin (L * k + L * w)) := R.image fun ρ => sq (w := w) (ρ, ι ρ + s) with hJsq
  set Jres : Finset (Fin (L * k + L * w)) :=
    (univ.filter fun ρ : Fin L => ρ ∉ R).image fun ρ => res (k := k) (ρ, ⟨0, hw⟩) with hJres
  set J := Jsq ∪ Jres with hJ
  have hJcl : (Krooks L k w).IsClique (J : Set _) := by
    intro x hx y hy hxy
    rw [krooks_adj]
    refine ⟨hxy, ?_⟩
    simp only [Finset.mem_coe, hJ, mem_union, hJsq, hJres, mem_image, mem_filter, mem_univ,
      true_and] at hx hy
    rcases hx with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩ <;> rcases hy with ⟨ρ', hρ', rfl⟩ | ⟨ρ', hρ', rfl⟩
    · simp only [enc_sq, hrel, not_and, not_or]
      intro _
      have hne : ρ ≠ ρ' := fun h => hxy (by rw [h])
      refine ⟨hne, fun hc => hne (hι ρ hρ ρ' hρ' (add_right_cancel hc))⟩
    · simp only [enc_sq, enc_res, hrel]
      exact fun h => hρ' (h ▸ hρ)
    · simp only [enc_sq, enc_res, hrel]
      exact fun h => hρ (h ▸ hρ')
    · simp [hrel]
  have hJT : Disjoint J T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    simp only [hJ, mem_union, hJsq, hJres, mem_image, mem_filter, mem_univ, true_and] at hx
    rcases hx with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · exact hs (ρ, ι ρ + s) (mem_filter.2 ⟨mem_univ _, hxT⟩) hρ rfl
    · exact hρ (mem_image.2 ⟨(ρ, ⟨0, hw⟩), mem_filter.2 ⟨mem_univ _, hxT⟩, rfl⟩)
  have hcov : ∀ t ∈ T, ∃ j ∈ J, t ≠ j ∧ ¬ (Krooks L k w).Adj t j := by
    intro t ht
    rcases cases_pt t with ⟨q, rfl⟩ | ⟨r, rfl⟩
    · have hqD : q ∈ D := mem_filter.2 ⟨mem_univ _, ht⟩
      by_cases hqR : q.1 ∈ R
      · refine ⟨sq (q.1, ι q.1 + s), mem_union_left _ (mem_image.2 ⟨q.1, hqR, rfl⟩), ?_, ?_⟩
        · intro h
          have := sq_injective h
          exact hs q hqD hqR (by rw [this])
        · rw [krooks_adj]; push Not
          intro hne
          simp only [enc_sq, hrel]
          refine ⟨fun h => hne (by rw [h]), Or.inl trivial⟩
      · refine ⟨res (q.1, ⟨0, hw⟩), mem_union_right _ (mem_image.2 ⟨q.1,
          mem_filter.2 ⟨mem_univ _, hqR⟩, rfl⟩), sq_ne_res _ _, ?_⟩
        rw [krooks_adj]; push Not
        intro _
        simp [hrel]
    · have hrR : r.1 ∈ R := mem_image.2 ⟨r, mem_filter.2 ⟨mem_univ _, ht⟩, rfl⟩
      refine ⟨sq (r.1, ι r.1 + s), mem_union_left _ (mem_image.2 ⟨r.1, hrR, rfl⟩),
        fun h => sq_ne_res _ _ h.symm, ?_⟩
      rw [krooks_adj]; push Not
      intro _
      simp [hrel]
  exact not_transversal_of (Krooks L k w) T J hJcl hJT hcov h2 hT

end tau

section assembly

variable {L k w : ℕ}

/-- The leaves: all reservoir vertices. -/
def leaves : Finset (Fin (L * k + L * w)) :=
  (univ : Finset (Fin L × Fin w)).map ⟨res (k := k), res_injective⟩

lemma card_leaves : (leaves (L := L) (k := k) (w := w)).card = L * w := by
  simp [leaves]

/-- Reservoir vertices are simplicial: their non-neighbours in `K` (neighbours in `H`) are the
squares of their row, pairwise adjacent in `H`. -/
theorem leaves_simplicial : ∀ ℓ ∈ leaves (L := L) (k := k) (w := w),
    Simplicial (Krooks L k w) ℓ := by
  intro ℓ hℓ x y hx hy hxy hℓx hℓy
  simp only [leaves, Finset.mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk] at hℓ
  obtain ⟨r, rfl⟩ := hℓ
  rw [krooks_not_adj (Ne.symm hx)] at hℓx
  rw [krooks_not_adj (Ne.symm hy)] at hℓy
  rw [krooks_not_adj hxy]
  rcases cases_pt x with ⟨q, rfl⟩ | ⟨r', rfl⟩ <;> rcases cases_pt y with ⟨q', rfl⟩ | ⟨r'', rfl⟩
  · simp only [enc_res, enc_sq, hrel] at hℓx hℓy ⊢
    exact ⟨fun h => hxy (by rw [h]), Or.inl (hℓx.symm.trans hℓy)⟩
  · simp [hrel] at hℓy
  · simp [hrel] at hℓx
  · simp [hrel] at hℓx

/-- Every clique of `K` (independent set of the board) covers at least `(L - k)·w` leaves: its
squares lie in distinct columns, hence in at most `k` rows. -/
theorem covered_rooks (S : Finset (Fin (L * k + L * w)))
    (hS : (Krooks L k w).IsClique (S : Set _)) :
    (L - k) * w ≤ (covered (Krooks L k w) leaves S).card := by
  classical
  set Ssq : Finset (Fin L × Fin k) := univ.filter fun q => sq (w := w) q ∈ S with hSsq
  have hcol : Set.InjOn Prod.snd (Ssq : Set (Fin L × Fin k)) := by
    intro q hq q' hq' h
    by_contra hne
    have hq1 := (mem_filter.1 (Finset.mem_coe.1 hq)).2
    have hq2 := (mem_filter.1 (Finset.mem_coe.1 hq')).2
    have hne' : sq (w := w) q ≠ sq q' := fun e => hne (sq_injective e)
    have := hS hq1 hq2 hne'
    rw [krooks_adj] at this
    exact this.2 (by simp only [enc_sq, hrel]; exact ⟨hne, Or.inr h⟩)
  have hSk : Ssq.card ≤ k := by
    have := Finset.card_le_card_of_injOn Prod.snd (fun q _ => mem_univ q.2) hcol
    simpa using this
  set U : Finset (Fin L) := Ssq.image Prod.fst with hU
  have hUk : U.card ≤ k := card_image_le.trans hSk
  have hsub : (Uᶜ ×ˢ (univ : Finset (Fin w))).map ⟨res (k := k), res_injective⟩ ⊆
      covered (Krooks L k w) leaves S := by
    intro x hx
    simp only [Finset.mem_map, mem_product, mem_compl, mem_univ, and_true,
      Function.Embedding.coeFn_mk] at hx
    obtain ⟨r, hrU, rfl⟩ := hx
    refine mem_filter.2 ⟨Finset.mem_map.2 ⟨r, mem_univ _, rfl⟩, fun t ht => ?_⟩
    by_cases htr : t = res r
    · exact Or.inl htr
    · right
      rw [krooks_adj]
      refine ⟨htr, ?_⟩
      rcases cases_pt t with ⟨q, rfl⟩ | ⟨r', rfl⟩
      · simp only [enc_sq, enc_res, hrel]
        intro h
        exact hrU (mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, ht⟩, h⟩)
      · simp [hrel]
  have := card_le_card hsub
  rw [card_map, card_product, card_compl, Fintype.card_fin, card_univ, Fintype.card_fin] at this
  calc (L - k) * w ≤ (L - U.card) * w := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := this

/-- Every maximal clique of `K` has at least `(L - k)·w` vertices (it contains its covered
leaves). -/
theorem maximal_rooks (M : Finset (Fin (L * k + L * w)))
    (hM : Maximal (fun S : Finset _ => (Krooks L k w).IsClique (S : Set _)) M) :
    (L - k) * w ≤ M.card := by
  classical
  refine (covered_rooks M hM.1).trans (card_le_card fun ℓ hℓ => ?_)
  obtain ⟨-, hcov⟩ := mem_filter.1 hℓ
  apply mem_of_maximal (Krooks L k w) hM ℓ
  intro c hc hcℓ
  exact ((hcov c hc).resolve_left hcℓ).symm

end assembly

end Erdos611.CoBipartiteProof

namespace Erdos611

open Erdos611.CoBipartiteProof

/-- The clique transversal number of co-bipartite graphs is not bounded by a function of $c$
alone. That is, it is false that for every $c > 0$ there is a constant $K$ such that every
co-bipartite graph $G$ on $n$ vertices whose maximal cliques all have at least $cn$ vertices
has $\tau(G) \le K$.

Proof: for `c = 1/8`, the co-double of the `2k × k` rook board with reservoirs of size `k` is
co-bipartite, has `8k²` vertices, all its maximal cliques have at least `k² = (1/8)·8k²` vertices,
and `τ ≥ k + 1`. -/
theorem erdos_611.variants.cobipartite_bounded :
    ¬ ∀ c > (0 : ℝ), ∃ K : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      IsCoBipartite G →
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        G.cliqueTransversalNumber ≤ K := by
  intro h
  obtain ⟨K₀, hK₀⟩ := h (1 / 8) (by norm_num)
  set k := K₀ + 2 with hkdef
  have hk : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  -- the 2k × k board, reservoirs of size k
  have hcov : ∀ S : Finset (Fin (2 * k * k + 2 * k * k)),
      (Krooks (2 * k) k k).IsClique (S : Set _) →
      (1 / 2 : ℝ) * ((leaves (L := 2 * k) (k := k) (w := k)).card : ℝ) ≤
        ((covered (Krooks (2 * k) k k) leaves S).card : ℝ) := by
    intro S hS
    have h1 := covered_rooks (L := 2 * k) (k := k) (w := k) S hS
    rw [card_leaves]
    have h2 : (2 * k - k) * k = k * k := by rw [show 2 * k - k = k by omega]
    rw [h2] at h1
    have : ((k * k : ℕ) : ℝ) ≤ ((covered (Krooks (2 * k) k k) leaves S).card : ℝ) := by
      exact_mod_cast h1
    push_cast at this ⊢
    nlinarith
  have hall := coDouble_allMaximalCliquesAtLeast (Krooks (2 * k) k k) leaves (1 / 2)
    leaves_simplicial hcov
  rw [card_leaves] at hall
  have hG : AllMaximalCliquesAtLeast (coDouble (Krooks (2 * k) k k))
      ((1 / 8 : ℝ) * (((2 * k * k + 2 * k * k) + (2 * k * k + 2 * k * k) : ℕ) : ℝ)) := by
    intro s hs
    have := hall s hs
    push_cast at this ⊢
    nlinarith
  have hτ := hK₀ _ (coDouble (Krooks (2 * k) k k)) (coDouble_coBipartite _) hG
  have h2 : ∀ M : Finset (Fin (2 * k * k + 2 * k * k)),
      Maximal (fun S : Finset _ => (Krooks (2 * k) k k).IsClique (S : Set _)) M → 2 ≤ M.card := by
    intro M hM
    have := maximal_rooks (L := 2 * k) (k := k) (w := k) M hM
    have h3 : (2 * k - k) * k = k * k := by rw [show 2 * k - k = k by omega]
    rw [h3] at this
    nlinarith
  have hlow := tau_rooks (L := 2 * k) (k := k) (w := k) hk hk h2
  have hmono := tau_le_tau_coDouble (Krooks (2 * k) k k)
  omega

end Erdos611
