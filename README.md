# Erdős Problem 611, co-bipartite case: no bound depending only on c

Palomar submission project, built from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate) at commit `0b86903f`
(Lean `v4.37.0`, Mathlib `v4.37.0`, no other dependency).

- `Challenge.lean`: the statement `Erdos611.erdos_611.variants.cobipartite_bounded`, ending in
  `sorry`, and the definitions it uses. Five definitions are copied verbatim from
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) at commit
  `257e56652a37ca1bc24f201bb6eb248e558ab8c3` (Apache License 2.0); see the module docstring.
- `comparator.json`: the theorem that Comparator compares. `definition_names` is empty: it lists
  definition *holes* (`sorry`), and the Challenge has none. Comparator still checks every
  definition the theorem depends on, which includes the six definitions of `Challenge.lean`.
- `formalization.yaml`: metadata. Values marked `TEMPLATE` are still to be decided.
- `Solution.lean`: the same six definitions, repeated verbatim, and a proof of the theorem
  (Mathlib only, no `sorry`, no `axiom`; `#print axioms` gives `propext`, `Classical.choice`,
  `Quot.sound`). The construction is the co-double of a rook board with reservoirs; see the
  module docstring.

The theorem is the negation of a strengthening of the co-bipartite case of Erdős Problem 611
(part i). It does not settle part i, which remains open, also for co-bipartite graphs.

## Submission

Checks before submitting: `lake exe cache get`, `lake build`,
`(cd docbuild && lake build Challenge:docs Solution:docs)`, `ruby scripts/validate-formalization.rb`
and `./scripts/verify-comparator.sh` (Linux, `bwrap`). Submissions go through the
[Palomar submission form](https://submit.palomar-registry.org/), with the full commit SHA.
