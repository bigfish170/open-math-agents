import Mathlib

/-!
Formal statement of the physics problem random-cluster-connectivity-positive-correlation:
Are two connectivity events positively correlated in the random-cluster model below one?
https://lefttosolve.com/physics/p/random-cluster-connectivity-positive-correlation

Çiçeksiz–Ravichandran, “Negative Correlations for Forests and the q < 1 Random Cluster Model,”
arXiv:2610.00549, Conjecture 6.3 (finite-graph form).

Let `G = (V, E)` be a finite simple undirected graph, let `0 < q < 1`, and assign each edge a
positive real activity `z_e`. For `A ⊆ E`, let `k(A)` be the number of connected components of the
spanning subgraph `(V, A)` (isolated vertices count). The weight is
`w(A) = q^{k(A)} ∏_{e ∈ A} z_e`. For an event `B ⊆ 2^E`, write `Z(B) = ∑_{A ∈ B} w(A)` and
`Z = Z(2^E)`. Given four distinct vertices `a, b, c, d`, let `B_ab` be the set of edge sets in which
`a` and `b` lie in the same connected component, and define `B_cd` likewise.

Question: does `Z(B_ab ∩ B_cd) · Z ≥ Z(B_ab) · Z(B_cd)` hold for every such graph, activities,
`q`, and vertices?

(Equivalent to `ℙ(a ↔ b, c ↔ d) ≥ ℙ(a ↔ b) ℙ(c ↔ d)` under the random-cluster measure.)
The `q ≥ 1` case follows from FKG; the open range is `0 < q < 1`.

State the problem EXACTLY (same system, quantities, limits and conventions). The body of `main`
stays `sorry`: people review the statement word by word before any proof counts.
Written by @bigfish170.
-/

namespace OMA.Physics.random_cluster_connectivity_positive_correlation

open SimpleGraph

/-- Spanning subgraph on vertex set `V` whose edges are exactly `A`
(loops in `A`, if any, are dropped by `fromEdgeSet`). When `A ⊆ G.edgeFinset`, this is the
spanning subgraph of `G` with those edges retained. -/
abbrev spanningSubgraph {V : Type*} (A : Set (Sym2 V)) : SimpleGraph V :=
  fromEdgeSet A

/-- Number of connected components of the spanning subgraph with edge set `A`
(including isolated vertices). -/
noncomputable def componentCount {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset (Sym2 V)) : ℕ := by
  classical
  exact Fintype.card (spanningSubgraph (A : Set (Sym2 V))).ConnectedComponent

/-- Random-cluster weight `w(A) = q^{k(A)} ∏_{e ∈ A} z_e`. -/
noncomputable def weight {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℝ) (z : Sym2 V → ℝ) (A : Finset (Sym2 V)) : ℝ :=
  q ^ (componentCount A) * ∏ e ∈ A, z e

/-- Partition function of an event `B ⊆ 2^E`: sum of weights over members of `B`. -/
noncomputable def partition {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℝ) (z : Sym2 V → ℝ) (B : Finset (Finset (Sym2 V))) : ℝ :=
  ∑ A ∈ B, weight q z A

/-- Connectivity event relative to edge ground set `E`: those `A ⊆ E` for which `u` and `v`
are reachable in the spanning subgraph with edges `A`. -/
noncomputable def connectivityEvent {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (u v : V) : Finset (Finset (Sym2 V)) := by
  classical
  exact E.powerset.filter fun A =>
    (spanningSubgraph (A : Set (Sym2 V))).Reachable u v

/--
Çiçeksiz–Ravichandran Conjecture 6.3 (finite simple graphs, `0 < q < 1`):
connectivity events are positively correlated under the random-cluster measure.

Unnormalized form: `Z(B_ab ∩ B_cd) · Z ≥ Z(B_ab) · Z(B_cd)`.

We take the edge ground set to be `G.edgeFinset`, so every `A` in the sums is a subset of the
edges of `G`, matching the classical random-cluster setup on `G`.
-/
def Conjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  ∀ (q : ℝ), 0 < q → q < 1 →
  ∀ (z : Sym2 V → ℝ), (∀ e ∈ G.edgeFinset, 0 < z e) →
  ∀ (a b c d : V), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    let E := G.edgeFinset
    let Z := partition q z E.powerset
    let Zab := partition q z (connectivityEvent E a b)
    let Zcd := partition q z (connectivityEvent E c d)
    let Zabcd := partition q z (connectivityEvent E a b ∩ connectivityEvent E c d)
    Zabcd * Z ≥ Zab * Zcd

theorem main : Conjecture := by
  sorry

end OMA.Physics.random_cluster_connectivity_positive_correlation
