import ReconstructedLowFrequencyPhysical
import GeometryOriginalSourceNegativeOriginalTest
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
local instance geometryOriginalSourceE25GeneralTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance geometryOriginalSourceE25GeneralMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance geometryOriginalSourceE25GeneralBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance geometryOriginalSourceE25GeneralT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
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
local notation "G" => originalPhysicalSourceInverse x d n S hS hAb pos anchor hn Q hReduction i
local notation "hG" => originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn Q hReduction i
local notation "L" => fixedCoordinates x d n S hS hAb pos anchor hn Q hReduction i
local instance : AddCommGroup (Stage x d n S hS hAb pos anchor hn Q hReduction i η.carrier) :=
  P038.StageInstances.orderedAddGroup R1 i η.carrier
local instance : Module ℝ (Stage x d n S hS hAb pos anchor hn Q hReduction i η.carrier) :=
  P038.StageInstances.orderedModule R1 i η.carrier

variable (δ : NativeCutoff Q.D7.native i η.carrier) (m : ℕ)
local notation "J" => physicalInsertion x d n S hS hAb pos anchor hn Q hReduction i η.carrier δ m

local notation "FO" => form x d n S hS hAb pos anchor hn Q hReduction i η.carrier δ (m+1)



open NativeFiniteFourier NativeWeakJetFaithfulness
open P038.SignedFourier P038.ReconstructedNegativeFourier
local instance : InnerProductSpace ℝ (P038.FourierWeightedReal.Spectrum 4 12) := InnerProductSpace.complexToReal
local instance : InnerProductSpace ℝ (realSpectrum 4 12) :=
  @Submodule.innerProductSpace ℝ (P038.FourierWeightedReal.Spectrum 4 12) _ _ _ (realSpectrum 4 12)
local notation "RA" => ambientReconstruct x d n S hS hAb pos anchor hn Q hReduction η δ (m+1)

/-- Actual E11→E25. The same ORIGINAL physical functional supplies every
core-test equality and the weighted z_s used by the old literal 0→1 call. -/
theorem actual_E11_E25 (rad : ℝ) (hR : 0 < rad) (T : StrongDual ℝ (completedCore FO)) :
    (∀ φ : SchwartzGraphCore 4 12 (m+1),
      T (coreInsertion FO
        (reconstructCoreStage x d n S hS hAb pos anchor hn Q hReduction η φ).val) =
        inner ℝ (weightedNegative x d n S hS hAb pos anchor hn Q hReduction η δ (m+1) T)
          (P038.FourierWeightedReal.weightedCore 4 12 (m+1) φ)) ∧
    (∃ v : Chart 4 12 (Int.negSucc m+1),
      ‖v‖ ≤ (inverseBound (Int.negSucc m+1) * Real.sqrt (1+(2*rad)^2) * forwardBound (Int.negSucc m)) *
        ‖fromReconstruction RA T‖ ∧
      field 4 12 (Int.negSucc m+1) v =ᵐ[volume]
        (fun ξ => (1-KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004HighFrequencyCutoff.originalP004HighFrequencyCutoff 4 rad ξ) •
          field 4 12 (Int.negSucc m) (fromReconstruction RA T) ξ)) :=
  ⟨weightedNegative_original_test x d n S hS hAb pos anchor hn Q hReduction η δ (m+1) T,
    P038.OriginalLowFrequencyProfile.reconstructed_negative_gain 4 12 m rad hR RA T⟩


end P038SourceLocalized
end KnotHolonomy.ContractRevision20261117.SourceForward0306
