import P026SelectedCurvaturePieces

/-! Exact GG38 signed056 readback of the SAME selected GG32 alternating
curvature, evaluated on its actual two tangent vectors in its original
fibre. No independent coefficient array or new physical frame is supplied. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG13Physical GG28Construction

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- Adopted056 colourFlip applied to the actual same two-slot value. -/
def GG38_selected_signed056 (i : D7.native.Chart) (z v w : Model 4) : HilbertSU2 :=
  colourFlip (nativeHilbertEquiv
    (selectedCoordinates x d n S hS hAb anchor hn D7 i
      (selectedCurvature x d S hS hAb anchor hn D7 i z ![v,w])))

theorem GG38_selected_same_physical_matrix (i : D7.native.Chart) (z v w : Model 4) :
    toMatrixLower (GG38_selected_signed056 x d S hS hAb anchor hn D7 i z v w) =
      modelMatrix (selectedCoordinates x d n S hS hAb anchor hn D7 i
        (selectedCurvature x d S hS hAb anchor hn D7 i z ![v,w])) :=
  (same_physical_matrix_after_coordinate_change _).trans (toMatrix_nativeHilbertEquiv _)

/-- Literal lower entry with the inherited minus-conjugation convention. -/
theorem GG38_selected_lower_entry (i : D7.native.Chart) (z v w : Model 4) :
    (GG38_selected_signed056 x d S hS hAb anchor hn D7 i z v w).snd =
      modelMatrix (selectedCoordinates x d n S hS hAb anchor hn D7 i
        (selectedCurvature x d S hS hAb anchor hn D7 i z ![v,w])) 1 0 := by
  have h := congrArg (fun M => M (1 : Fin 2) (0 : Fin 2))
    (toMatrix_nativeHilbertEquiv (selectedCoordinates x d n S hS hAb anchor hn D7 i
      (selectedCurvature x d S hS hAb anchor hn D7 i z ![v,w])))
  simpa [GG38_selected_signed056, colourFlip, rootFlip, toMatrix_apply, coordinateMatrix] using h

/-- The original fibre value is exactly recovered from the signed colour. -/
theorem GG38_selected_original_fibre (i : D7.native.Chart) (z v w : Model 4) :
    (selectedCoordinates x d n S hS hAb anchor hn D7 i).symm
      (nativeHilbertEquiv.symm (colourFlip
        (GG38_selected_signed056 x d S hS hAb anchor hn D7 i z v w))) =
      selectedCurvature x d S hS hAb anchor hn D7 i z ![v,w] := by
  unfold GG38_selected_signed056
  have hflip (A : HilbertSU2) : colourFlip (colourFlip A) = A := by
    rcases A with ⟨t,z⟩
    simp [colourFlip, rootFlip]
  rw [hflip, nativeHilbertEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

#print axioms GG38_selected_same_physical_matrix
#print axioms GG38_selected_lower_entry
#print axioms GG38_selected_original_fibre
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
