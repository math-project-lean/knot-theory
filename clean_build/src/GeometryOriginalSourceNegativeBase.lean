import GeometryOriginalSourceReconstruction
import GeometryOriginalSourceAmbient
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 80000
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Set Function MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance p038SourcePhysicalNegativeTopologyBase : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p038SourcePhysicalNegativeMeasurableBase : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p038SourcePhysicalNegativeBorelBase : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance p038SourcePhysicalNegativeT2Base : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native



namespace P038SourceLocalized
open NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
open P038Geometry P038.Cutoffs
local notation "C" => Analytic.W04.originalConnection x d n S hS hAb anchor hn Q
local notation "hC" => Analytic.W04.originalConnection_smooth x d n S hS hAb anchor hn Q
local notation "hL" => Analytic.W04.originalLC_smooth x d n S hS hAb anchor hn Q
local notation "R1" => (P).D29.tensor.ordered 1
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn Q
local notation "hρ" => Analytic.W04.originalDensity_continuous x d n S anchor hn Q
local notation "hρpos" => P038Geometry.originalDensity_pos x d n S anchor hn Q

variable {i : Q.D7.native.Chart} {K : Set E4} (η : NativeCutoff Q.D7.native i K)
local notation "RF" => (fun j => NativeOrdered 4 1 (F j))
local notation "R" => (R1).toNativeLinearTransport
local notation "RL" => (P).D29.tensor.ordered_laws 1
local notation "hR" => P038NativePacketOriginal.original_ordered_overlap_smooth x d n S hS hAb pos anchor hn Q hReduction 1
local notation "G" => originalPhysicalSourceInverse x d n S hS hAb pos anchor hn Q hReduction i
local notation "hG" => originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn Q hReduction i
local notation "L" => fixedCoordinates x d n S hS hAb pos anchor hn Q hReduction i
local instance : AddCommGroup (Stage x d n S hS hAb pos anchor hn Q hReduction i η.carrier) :=
  P038.StageInstances.orderedAddGroup R1 i η.carrier
local instance : Module ℝ (Stage x d n S hS hAb pos anchor hn Q hReduction i η.carrier) :=
  P038.StageInstances.orderedModule R1 i η.carrier

variable (δ : NativeCutoff Q.D7.native i η.carrier) (m : ℕ)
local notation "J" => physicalInsertion x d n S hS hAb pos anchor hn Q hReduction i η.carrier δ m

local notation "FO" => form x d n S hS hAb pos anchor hn Q hReduction i η.carrier δ m
local notation "RH" => reconstruct x d n S hS hAb pos anchor hn Q hReduction η δ m

/-- The reconstruction is included into the very same original physical completion. -/
def ambientReconstruct :=
  (P038.LocalizedCompletion.closedStage J).subtypeL.comp RH

@[simp] theorem ambientReconstruct_core (φ : SchwartzGraphCore 4 12 m) :
    ambientReconstruct x d n S hS hAb pos anchor hn Q hReduction η δ m
      (φ : SchwartzGraphCompletion 4 12 m) =
    coreInsertion FO (reconstructCoreStage x d n S hS hAb pos anchor hn Q hReduction η φ).val := by
  exact reconstruct_original x d n S hS hAb pos anchor hn Q hReduction η δ m φ

local instance : InnerProductSpace ℝ (P038.FourierWeightedReal.Spectrum 4 12) :=
  InnerProductSpace.complexToReal
local instance : InnerProductSpace ℝ (NativeFiniteFourier.realSpectrum 4 12) :=
  @Submodule.innerProductSpace ℝ (P038.FourierWeightedReal.Spectrum 4 12) _ _ _ (NativeFiniteFourier.realSpectrum 4 12)
local notation "RA" => ambientReconstruct x d n S hS hAb pos anchor hn Q hReduction η δ m

/-- The E11 Fourier representative of the ORIGINAL physical functional,
using the constructed inverse frame, finite deck average and native core. -/
def weightedNegative (T : StrongDual ℝ (completedCore FO)) : NativeFiniteFourier.realSpectrum 4 12 :=
  P038.ReconstructedNegativeFourier.weightedRepresentative RA T


end P038SourceLocalized
end KnotHolonomy.ContractRevision20261117.SourceForward0306
