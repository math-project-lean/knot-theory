import P030GG38Schema

/-! Canonical implementation of the originally planned GG38 output.
The concrete colour, connection and all laws below use one unchanged P026
output and the original GG17 physical meridian. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
  NativeWeakCurvatureConstruction NativeAdjointModelIdentification NativeSharpCommutatorBound
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG17 Geometry.GG13CoverLift
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG13Physical P026OriginalContext GG28Construction P026Connection
open P030GG38 P030GG38RetainedReturn

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance gg38CanonicalTopologicalSpace : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance gg38CanonicalMeasurableSpace : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance gg38CanonicalBorelSpace : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance gg38CanonicalFiberBundle : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance gg38CanonicalVectorBundle : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance gg38CanonicalContMDiffVectorBundle : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn Q.D7

/-- The original GG38 contract, now materialized on the literal original
C1 inputs. There is no compatibility or desired-conclusion input. -/
def GG38Data.ofOriginal : GG38Data x d n S hS hAb pos anchor hn Q hReduction where
  coordinate_formula := actualLowerCoordinates_apply x d n S hS hAb anchor hn Q
  sameMatrix := actual_lower_matrix x d n S hS hAb anchor hn Q
  pairing := actual_lower_metric x d n S hS hAb anchor hn Q
  sameBracket := actual_lower_bracket_matrix x d n S hS hAb pos anchor hn Q hReduction
  sameConnection := actual_lower_connection x d n S hS hAb anchor hn Q
  connection_smooth := actual_lower_connection_smooth x d n S hS hAb anchor hn Q
  connectionArrow := actual_lower_connection_arrow x d n S hS hAb pos anchor hn Q hReduction
  connectionDeck := actual_lower_connection_deck x d n S hS hAb pos anchor hn Q hReduction
  sameDerivative := actual_lower_D31_rankZero x d n S hS hAb pos anchor hn Q hReduction
  sameCurvature := actual_lower_curvature_cartan x d n S hS hAb pos anchor hn Q hReduction
  signedCurvature := actual_lower_D32 x d n S hS hAb pos anchor hn Q hReduction
  curvatureArrow := actual_lower_curvature_arrow x d n S hS hAb pos anchor hn Q hReduction
  curvatureDeck := actual_lower_curvature_deck x d n S hS hAb pos anchor hn Q hReduction
  originalCurvature := by
    intro i z v w
    rw [← actual_lower_D32 x d n S hS hAb pos anchor hn Q hReduction i z v w]
    exact LinearIsometryEquiv.symm_apply_apply _ _
  originalNormalReference := hS.normalReference
  minusResidue := actual_minus_residue x d n S hS hAb anchor hn Q
  realRootChange := rootFlip_character
  realRootPairing := lower_real_pairing
  transportedRootPairing := actual_transported_root_pairing x d n S hS hAb anchor hn Q
  transportedRootPlane := actual_selected_lower_plane x d S hS hAb anchor hn Q.D7
  transportedRootJ := actual_transported_root_J x d n S hS hAb pos anchor hn Q hReduction
  finiteGenerator := retained_D28_positive_lower x d n S hS hAb pos anchor hn Q hReduction
  finiteDeckOriginal := retained_D28_integer_deck x d n S hS hAb pos anchor hn Q hReduction
  physicalReturn := signed_meridian_return x d n S hS hAb anchor hn Q
  physicalCartanReturn := actual_return_Cartan x d S hS hAb anchor hn Q.D7
  sameMeridianConnection := retained_D31_GG17_connection x d n S hS hAb pos anchor hn Q hReduction

#print axioms GG38Data.ofOriginal
end KnotHolonomy.ContractRevision20261117.SourceForward0306
