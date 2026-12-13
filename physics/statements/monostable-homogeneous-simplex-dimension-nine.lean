import Mathlib

/-!
Formal statement of the physics problem monostable-homogeneous-simplex-dimension-nine:
Is there a monostable homogeneous simplex in dimension nine?
https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine

A nondegenerate homogeneous `d`-simplex is determined by `d + 1` affinely independent vertices
in Euclidean `d`-space. Its centroid `G` is the mean of the vertices. The facet opposite a vertex
is the convex hull of the remaining vertices. That facet is *stable* when the orthogonal
projection of `G` onto the affine hull of the facet lies in the relative (intrinsic) interior of
the facet (the body can rest on that facet on a horizontal floor). The simplex is *monostable*
when exactly one of its `d + 1` facets is stable.

Known: none for `d ≤ 8`; existence for `d ≥ 10`. Open for `d = 9`.

Question: does there exist a monostable homogeneous simplex in `ℝ⁹`?

State the problem EXACTLY (same system, quantities, limits and conventions). The body of `main`
stays `sorry`: people review the statement word by word before any proof counts.
Written by @bigfish170.
-/

open scoped BigOperators RealInnerProductSpace
open EuclideanGeometry

namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine

/-- Ambient Euclidean 9-space. -/
abbrev E := EuclideanSpace ℝ (Fin 9)

/-- A labelled 9-simplex: ten points in `E`. -/
abbrev Simplex9 := Fin 10 → E

/-- Nondegenerate: the ten vertices are affinely independent. -/
def IsNondegenerate (v : Simplex9) : Prop :=
  AffineIndependent ℝ v

/-- Centroid (barycentre) of the ten vertices — the centre of mass for uniform density. -/
noncomputable def centroid (v : Simplex9) : E :=
  (1 / 10 : ℝ) • ∑ i : Fin 10, v i

/-- The nine vertices of the facet opposite vertex `i`. -/
def facetVertices (v : Simplex9) (i : Fin 10) : Set E :=
  Set.range fun j : {j : Fin 10 // j ≠ i} => v j.1

/-- Facet opposite vertex `i`: convex hull of the other nine vertices. -/
noncomputable def facet (v : Simplex9) (i : Fin 10) : Set E :=
  convexHull ℝ (facetVertices v i)

/-- Affine hull of the facet opposite `i`. -/
noncomputable def facetAffineHull (v : Simplex9) (i : Fin 10) : AffineSubspace ℝ E :=
  affineSpan ℝ (facetVertices v i)

/--
Orthogonal projection characterisation: `p` lies on the affine hull and `G -ᵥ p` is orthogonal
to every direction of that hull.
-/
def IsOrthogonalProjection (v : Simplex9) (i : Fin 10) (p : E) : Prop :=
  p ∈ facetAffineHull v i ∧
    ∀ w ∈ (facetAffineHull v i).direction, @inner ℝ E _ (centroid v -ᵥ p) w = 0

/--
A facet is stable when there is a point `p` that is the orthogonal projection of the centroid onto
the facet's affine hull and that lies in the intrinsic (relative) interior of the facet.
-/
def IsStableFacet (v : Simplex9) (i : Fin 10) : Prop :=
  ∃ p : E, IsOrthogonalProjection v i p ∧ p ∈ intrinsicInterior ℝ (facet v i)

/-- A simplex is monostable when exactly one facet is stable. -/
def IsMonostable (v : Simplex9) : Prop :=
  ∃! i : Fin 10, IsStableFacet v i

/--
Existence of a monostable homogeneous 9-simplex (Dawson's open case between the `d ≤ 8`
nonexistence theorems and the `d ≥ 10` constructions).
-/
def Existence : Prop :=
  ∃ v : Simplex9, IsNondegenerate v ∧ IsMonostable v

theorem main : Existence := by
  sorry

end OMA.Physics.monostable_homogeneous_simplex_dimension_nine
