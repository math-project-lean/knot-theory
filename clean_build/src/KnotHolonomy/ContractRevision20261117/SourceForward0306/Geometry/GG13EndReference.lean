import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical

/-! Exact SAME-original-reference end readback. This uses the already qualified
native physical end theorem and the actual hS.ends; it introduces no arbitrary
flat connection or completed collar/frame. The simultaneous lower-root formula
is adopted056, with the coefficient at the identical physical point/tangent.
The full hS-selected cover Cartan curvature identity remains outstanding. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReference
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry NativeEndReferenceCalculus PositiveWeightSupply
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Literal original physical boundary coefficient at the genuine end point. -/
def actualEndBoundaryLie (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (X : TangentSpace (𝓡 4) q) :=
  actualBoundaryLieCoefficient S side (endBoundary S.completion side anchor q)
    (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) q X)

/-- hS.ends itself, transported to the actual physical point, not a replacement
end condition or a supplied equation for an unrelated operator. -/
def original_reference_physical_end
    (hS : S.GeometryConditions) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (s : ASDConfiguration.Section S.bundle)
    (hs : ASDConfiguration.SmoothSection S.bundle s)
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val) (X : TangentSpace (𝓡 4) q) :=
  originalEndReference_physical S.bundle S.boundary S.reference hS.ends
    side anchor s hs q hq ht X

/-- The actual physical end coefficient, not only a formal root convention,
acts in lower coordinates with -2i and in upper coordinates with +2i. -/
theorem same_physical_end_upper_lower
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (X : TangentSpace (𝓡 4) q) :
    ∃ t : ℝ, actualEndBoundaryLie S side anchor q X = toActual (SU2HilbertTrace.diagonal t) ∧
      (∀ z : ℂ, adjoint (actualEndBoundaryLie S side anchor q X) (root z) =
        root ((2 : ℂ)*Complex.I*(t : ℂ)*z)) ∧
      (∀ z : ℂ, adjoint (actualEndBoundaryLie S side anchor q X) (lowerRoot z) =
        lowerRoot ((-2 : ℂ)*Complex.I*(t : ℂ)*z)) := by
  obtain ⟨t,ht⟩ := original_boundaryLie_diagonal S hAb side
    (endBoundary S.completion side anchor q)
    (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) q X)
  refine ⟨t,ht,?_,?_⟩
  · intro z
    change adjoint (actualBoundaryLieCoefficient S side _ _) (root z) = _
    rw [ht, original_diagonal_adjoint_root]
  · intro z
    change adjoint (actualBoundaryLieCoefficient S side _ _) (lowerRoot z) = _
    rw [ht, diagonal_adjoint_lower]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReference
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReference.original_reference_physical_end
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReference.same_physical_end_upper_lower
