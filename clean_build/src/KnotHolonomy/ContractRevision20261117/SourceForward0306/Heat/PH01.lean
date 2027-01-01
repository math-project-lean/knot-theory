import P030PH01Schema

/-! Actual PH01 consumer of the completed original GG38 output. The
polynomial is quarter adjoint trace on the original metric-Lie fibre;
the represented density uses the original signed D8 physical volume. -/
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
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceNativeAdjointTrace
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
  NativeWeakCurvatureConstruction NativeAdjointModelIdentification NativeSharpCommutatorBound
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG13Physical P026OriginalContext GG28Construction P026Connection
open P030Original P030PH01

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance ph01CanonicalTopologicalSpace : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance ph01CanonicalMeasurableSpace : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance ph01CanonicalBorelSpace : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance ph01CanonicalFiberBundle : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance ph01CanonicalVectorBundle : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7
local notation "ad" => selectedAdjoint x d n S hS hAb pos anchor hn Q hReduction
variable (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)

def PH01Data.ofGG38 : PH01Data x d n S hS hAb pos anchor hn Q hReduction D38 where
  matrixPair := GG38Data.quarter_pair x d n S hS hAb pos anchor hn Q hReduction D38
  traceFactor := by
    intro i a b
    have h := GG38Data.quarter_pair x d n S hS hAb pos anchor hn Q hReduction D38 i a b
    unfold quarterAdjointPair at h
    linarith
  curvaturePair := GG38Data.curvature_pair x d n S hS hAb pos anchor hn Q hReduction D38
  frameArrow := quarter_pair_arrow x d n S hS hAb pos anchor hn Q hReduction
  frameDeck := quarter_pair_deck x d n S hS hAb pos anchor hn Q hReduction
  fourTangentArrow := quarterCurvatureSix_arrow x d n S hS hAb pos anchor hn Q hReduction
  retainedReference := retainedPH01SignedDensity_eq_reference x d n S hS hAb pos anchor hn Q hReduction
  flatCaps := quarterCurvatureSix_cap_zero x d n S hS hAb pos anchor hn Q hReduction
  recoveryEighth := actualRecovery_eighth_sum x d n S hS hAb pos anchor hn Q hReduction
  recoveryLeft := actualRecovery_adjoint x d n S hS hAb pos anchor hn Q hReduction
  recoveryRightSkew := actual_adjoint_recovery_skew x d n S hS hAb pos anchor hn Q hReduction

/-- Literal actual producer-to-consumer application on the unchanged C1. -/
def PH01Data.ofOriginal :
    PH01Data x d n S hS hAb pos anchor hn Q hReduction
      (GG38Data.ofOriginal x d n S hS hAb pos anchor hn Q hReduction) :=
  PH01Data.ofGG38 x d n S hS hAb pos anchor hn Q hReduction
    (GG38Data.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)

#print axioms GG38Data.quarter_pair
#print axioms GG38Data.curvature_pair
#print axioms PH01Data.ofGG38
#print axioms PH01Data.ofOriginal
end KnotHolonomy.ContractRevision20261117.SourceForward0306
