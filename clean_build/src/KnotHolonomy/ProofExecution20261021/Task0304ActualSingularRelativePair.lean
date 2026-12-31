import KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
The actual singular pair of a topological subset, with the unchanged universe-u
integer coefficient object. Its relative boundary has codomain the ORIGINAL
integral singular H1 of the subset, and its image is exactly the kernel of the
ORIGINAL integral H1 map of the literal subtype inclusion.

Only the canonical cokernel relative chain complex and its exact sequence are
used. No Thom/intersection functional, normal-disk normalization, primitive
meridian, relative fundamental class, actual W or fixed Gauss result is supplied.
-/
noncomputable section
open CategoryTheory AlgebraicTopology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass

/-- The literal continuous subtype inclusion, with the inherited topology. -/
def actualSubsetInclusion (X : Type u) [TopologicalSpace X] (U : Set X) :
    TopCat.of ↥U ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

private instance actualSubsetInclusion_mono
    (X : Type u) [TopologicalSpace X] (U : Set X) :
    Mono (actualSubsetInclusion X U) := by
  apply (TopCat.mono_iff_injective _).2
  intro x y h
  exact Subtype.ext h

/-- The genuine pair of the two ORIGINAL singular simplicial sets and their
literal induced inclusion. The singular functor is a right adjoint, so it
preserves the displayed actual monomorphism. -/
def actualSingularPair (X : Type u) [TopologicalSpace X] (U : Set X) :
    SSetPair.{u} :=
  SSetPair.of (TopCat.toSSet.map (actualSubsetInclusion X U))

/-- Canonical relative singular H2 with the SAME integerCoefficient.u.
This is a definition of the standard relative object, not an existence result. -/
abbrev actualRelativeH2Z (X : Type u) [TopologicalSpace X] (U : Set X) :
    ModuleCat.{u} ℤ :=
  (actualSingularPair X U).homology integerCoefficient.{u} 2

/-- The canonical relative connecting morphism to ORIGINAL actual integral H1.
Its target is definitionally the degree-one homology of the same singular set. -/
def actualRelativeBoundaryZ (X : Type u) [TopologicalSpace X] (U : Set X) :
    actualRelativeH2Z X U ⟶ H1ZObject ↥U :=
  (actualSingularPair X U).homologyδ integerCoefficient.{u} 2 1

/-- No comparison hypothesis or replacement H1 is needed: the canonical
simplicial homology map is definitionally the original actual integral map. -/
private theorem actual_pair_h1_map
    (X : Type u) [TopologicalSpace X] (U : Set X) :
    SSet.homologyMap (actualSingularPair X U).hom integerCoefficient.{u} 1 =
      H1ZFunctor.map (actualSubsetInclusion X U) := rfl

/-- Actual relative degree two maps EXACTLY onto the kernel of the original
actual integral H1 inclusion. No contractibility or geometric class is assumed. -/
theorem actual_relative_boundary_exact_original_h1_inclusion :
    ∀ (X : Type u) [TopologicalSpace X] (U : Set X),
      actualRelativeBoundaryZ X U ≫ H1ZFunctor.map (actualSubsetInclusion X U) = 0 ∧
      LinearMap.range (actualRelativeBoundaryZ X U).hom =
        LinearMap.ker (H1ZFunctor.map (actualSubsetInclusion X U)).hom := by
  intro X _ U
  constructor
  · exact (actualSingularPair X U).homologyδ_comp integerCoefficient.{u} 2 1
  · exact ((actualSingularPair X U).homology_exact₁
      integerCoefficient.{u} 2 1).moduleCat_range_eq_ker

end KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
