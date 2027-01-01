import P026RetainedCurvature
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical

/-! Actual GG38 port for the signed 056 convention. The hash-bound inherited
GG13Physical source explicitly identifies its colourFlip adapter as Adopted056.
The adapter is applied here to the curvature value on its literal two slots. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020 NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open Geometry.GG13Physical Geometry.GG32Original
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

/-- The exact adopted056 lower read of the actual curvature, not a free array. -/
def signed056Curvature (p : Completion.Surface d) (z v w : Model 4) : HilbertSU2 :=
  colourFlip (nativeHilbertEquiv (retainedBilinear S hS p z v w))

theorem signed056_same_physical_matrix (p : Completion.Surface d) (z v w : Model 4) :
    toMatrixLower (signed056Curvature S hS p z v w) =
      modelMatrix (retainedBilinear S hS p z v w) :=
  (same_physical_matrix_after_coordinate_change _).trans (toMatrix_nativeHilbertEquiv _)

/-- The signed coefficient is literally the LOWER matrix entry, with the
original minus-conjugation from the inherited upper-root Hilbert convention. -/
theorem signed056_lower_entry (p : Completion.Surface d) (z v w : Model 4) :
    (signed056Curvature S hS p z v w).snd =
      modelMatrix (retainedBilinear S hS p z v w) 1 0 := by
  have h := congrArg (fun M => M (1 : Fin 2) (0 : Fin 2))
    (toMatrix_nativeHilbertEquiv (retainedBilinear S hS p z v w))
  simpa [signed056Curvature, colourFlip, rootFlip, toMatrix_apply, coordinateMatrix] using h

/-- Actual same-fibre commutator readback fixes the lower sign, before any
later global dictionary, heat trace, or solution is introduced. -/
theorem signed056_lower_commutator (t : ℝ) (c : ℂ) :
    adjoint (toActual (SU2HilbertTrace.diagonal t)) (lowerRoot c) =
      lowerRoot ((-2 : ℂ) * Complex.I * (t : ℂ) * c) :=
  diagonal_adjoint_lower t c

#print axioms signed056_same_physical_matrix
#print axioms signed056_lower_entry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
