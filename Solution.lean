/-
Copyright 2026 The Formal Conjectures Authors, Tyler Wildberger, and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
import Erdos97Proofs

/-!
# Erdős Problem 97: Complete `0`-Placeholder Solution Module (`Solution.lean`)

Matches `Challenge.lean` declaration-for-declaration and discharges
`Erdos97.erdos_97` and `Erdos97.erdos_97.variants.k_equidistant` via `Erdos97Proofs`.
-/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace EuclideanGeometry

/-- `ConvexIndep S` means that `S` consists of extremal points of its convex hull,
i.e., the point set encloses a convex shape.
Also known as a "convex-independent set". -/
def ConvexIndep (S : Set ℝ²) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ (S \ {a})

end EuclideanGeometry

open EuclideanGeometry
open Real

namespace Erdos97

/--
A set of points $A$ has n equidistant points at $p$
if there exist at least $n$ other points in $A$ that are equidistant from $p$.
-/
def HasNEquidistantPointsAt (n : ℕ) (A : Finset ℝ²) (p : ℝ²) : Prop :=
  ∃ r : ℝ, r > 0 ∧ (A.filter fun q ↦ dist p q = r).card ≥ n

/--
A set of points $A$ has n equidistant points on a set of points $B$
if for every point in $B$, there exist at least $n$ other points in $A$ that are equidistant from it.
-/
def HasNEquidistantPointsOn (n : ℕ) (A : Finset ℝ²) (B : Finset ℝ²) : Prop :=
  ∀ p ∈ B, HasNEquidistantPointsAt n A p

/--
A set of points $A$ has n equidistant property
if for every point in $A$, there exist at least $n$ other points in $A$ that are equidistant from it.
-/
def HasNEquidistantProperty (n : ℕ) (A : Finset ℝ²) : Prop :=
  HasNEquidistantPointsOn n A A

/--
Does every convex polygon have a vertex with no other 4 vertices equidistant from it?

The answer is no: this theorem proves the existence of a nonempty finite convex-independent planar
point set `A` satisfying `HasNEquidistantProperty 4 A`, i.e., every vertex of `A` has at least four
equidistant neighbors in `A`. (As background context not formalized here, Kruer, Kohlmeyer, and
Price (2026) prove more quantitatively that for all sufficiently large `n` there exists an
`n`-vertex convex polygon in which every vertex has `≫ log log n` vertices at distance `1`; our
supporting theorem `Erdos97Proofs.exists_convex_unit_distance` constructs a finite convex polygon
of minimum unit-distance degree at least `k` for each target `k`, without prescribing its exact
cardinality `n`.)
-/
theorem erdos_97 :
    ¬ ∀ A : Finset ℝ², A.Nonempty → ConvexIndep A → ¬HasNEquidistantProperty 4 A := by
  intro hAll
  obtain ⟨A, hne, hconv, hunit⟩ := Erdos97Proofs.exists_convex_unit_distance 4
  exact hAll A hne hconv (fun p hp ↦ ⟨1, zero_lt_one, hunit p hp⟩)

/--
Erdős also conjectured that there is a $k$ for which every convex polygon has a vertex
with no other $k$ vertices equidistant from it.

This is false by the same result. For every $k$ there is a convex polygon in which every vertex
has at least $k$ vertices at distance $1$.
-/
theorem erdos_97.variants.k_equidistant :
    ¬ ∃ k : ℕ, ∀ A : Finset ℝ², A.Nonempty → ConvexIndep A → ¬HasNEquidistantProperty k A := by
  rintro ⟨k, hk⟩
  obtain ⟨A, hne, hconv, hunit⟩ := Erdos97Proofs.exists_convex_unit_distance k
  exact hk A hne hconv (fun p hp ↦ ⟨1, zero_lt_one, hunit p hp⟩)

end Erdos97
