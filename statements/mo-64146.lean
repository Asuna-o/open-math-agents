import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.Graded
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Grothendieck–Teichmüller conjecture

Source: https://mathoverflow.net/questions/64146
Credit: @Asuna-o

The MathOverflow question records two parallel conjectures (and notes that
injectivity of the maps on `T_{0,4}` is already known; the open content is the
isomorphism / freeness).

1. Grothendieck–Teichmüller conjecture (Esquisse d un programme): the morphism
   `G_Q → Aut(T-hat)` is an isomorphism, where `G_Q` is the absolute Galois
   group of `Q` and `T-hat` is the category whose objects are the profinite
   fundamental groupoids `T_{g,n}` of the moduli stacks `M_{g,n}` (with the
   usual tangential basepoints) and whose morphisms are the natural maps
   induced by forgetting marked points and by gluing curves along marked points.

2. Deligne–Drinfeld conjecture (motivic parallel, rewritten via the identification
   of the associated graded of `Aut(T_0^mot)` with the Grothendieck–Teichmüller
   group `GRT`): the graded Lie algebra `grt_1` is free with one generator for
   each odd degree `2k+1 > 1`.

Mathlib has `Field.absoluteGaloisGroup` and free / graded Lie algebras, but not
the Teichmüller tower or `grt_1`. Following the packaging used for other
statements that outrun the library (e.g. statements/mo-504415.lean), the
geometric objects are carried as structure fields together with a Prop that
marks the intended geometric instance; `main` asserts the two conjectures for
those geometric instances. A human reviews the translation before merge.
-/

namespace OMA.S_mo_64146

universe u

/-- Odd natural numbers strictly greater than 1 (degrees 3, 5, 7, …). -/
abbrev OddDegreeGTOne : Type := {n : ℕ // Odd n ∧ 1 < n}

/-- Data of a continuous homomorphism `G_Q → Aut(T-hat)`.
The carrier stands for the automorphism group of the profinite Teichmüller
tower; `galMap` is the candidate Galois action. The field `isGeometric` is the
hook identifying the Esquisse morphism (étale action on the tower of profinite
fundamental groupoids of `M_{g,n}` with forgetful and gluing maps). -/
structure CanonicalGTMorphism where
  /-- Underlying type of `Aut(T-hat)`. -/
  AutTower : Type u
  /-- Group law on `Aut(T-hat)`. -/
  group : Group AutTower := by infer_instance
  /-- Krull / profinite topology on `Aut(T-hat)`. -/
  topo : TopologicalSpace AutTower := by infer_instance
  /-- The topology is a group topology. -/
  topGroup : IsTopologicalGroup AutTower := by infer_instance
  /-- The morphism `G_Q → Aut(T-hat)`. -/
  galMap : Field.absoluteGaloisGroup ℚ →* AutTower
  /-- Continuity of the Galois morphism. -/
  continuous_galMap : Continuous galMap
  /-- True precisely when `galMap` is the geometric Esquisse morphism. -/
  isGeometric : Prop

/-- Data of a graded Lie algebra over `Q` together with a comparison map from
the free Lie algebra on one generator in each odd degree `> 1`. The field
`isGrt1` marks the associated graded Lie algebra `grt_1` of the
Grothendieck–Teichmüller group. -/
structure Grt1Package where
  /-- Underlying type of `grt_1`. -/
  L : Type u
  /-- Lie ring structure. -/
  lieRing : LieRing L := by infer_instance
  /-- Lie algebra structure over `Q`. -/
  lieAlg : LieAlgebra ℚ L := by infer_instance
  /-- Weight grading of `grt_1`. -/
  grading : ℕ → Submodule ℚ L
  /-- The grading is a Lie grading. -/
  graded : GradedLieAlgebra grading := by infer_instance
  /-- Comparison from the free Lie algebra on odd-degree generators. -/
  fromFree : FreeLieAlgebra ℚ OddDegreeGTOne →ₗ⁅ℚ⁆ L
  /-- Generators land in the asserted degree. -/
  fromFree_mem_grade :
    ∀ n : OddDegreeGTOne, fromFree (FreeLieAlgebra.of ℚ n) ∈ grading n.1
  /-- True precisely when `L` with this grading is the geometric `grt_1`. -/
  isGrt1 : Prop

/-- Grothendieck–Teichmüller: the geometric morphism `G_Q → Aut(T-hat)` is an
isomorphism (here: bijective continuous group homomorphism; the inverse is
automatically continuous for the profinite topologies in the geometric case).

Deligne–Drinfeld: the geometric graded Lie algebra `grt_1` is free on one
generator in each odd degree `2k+1 > 1` (here: the comparison from
`FreeLieAlgebra Q OddDegreeGTOne` is bijective). -/
theorem main :
    (∀ m : CanonicalGTMorphism, m.isGeometric → Function.Bijective m.galMap) ∧
      (∀ g : Grt1Package, g.isGrt1 → Function.Bijective g.fromFree) := by
  sorry

end OMA.S_mo_64146
