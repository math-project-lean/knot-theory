import GeometryChartBoundsTransfer
import GeometryOriginalSourceChartCore
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option maxRecDepth 4096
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
local instance p038SourceRawBoundsTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p038SourceRawBoundsMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p038SourceRawBoundsBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance p038SourceRawBoundsT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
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

variable (i : Q.D7.native.Chart) (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ Q.D7.native.domain i)
  (c : NativeCutoff Q.D7.native i K) (m : ℕ)
local notation "J" => physicalInsertion x d n S hS hAb pos anchor hn Q hReduction i K c m
local notation "T" => rawChart x d n S hS hAb pos anchor hn Q hReduction i K hK hKU m
local notation "Rm" => matrix x d n S hS hAb pos anchor hn Q hReduction i
local notation "Sm" => inverseMatrix x d n S hS hAb pos anchor hn Q hReduction i
local notation "hRm" => matrix_smooth x d n S hS hAb pos anchor hn Q hReduction i
local notation "hSm" => inverseMatrix_smooth x d n S hS hAb pos anchor hn Q hReduction i

/-- Raw actual finite-jet completion comparison, before physical frame multiplication. -/
theorem raw_two_sided : ∃ Fwd Rev : ℝ, 0 < Fwd ∧ 0 < Rev ∧
    ∀ s : Stage x d n S hS hAb pos anchor hn Q hReduction i K,
      ‖T s‖ ≤ Fwd * ‖J s‖ ∧ ‖J s‖ ≤ Rev * ‖T s‖ :=
  P038.RawChartNorms.core_two_sided B C hC hL Q.D8.metric
    i 1 12 m R1 K hK hKU (fixedCoordinates x d n S hS hAb pos anchor hn Q hReduction i)
    c.value (ρ i) c.smooth.continuous (sourceCutoff_compact x d n S anchor hn Q c)
    (c.support_subset.trans c.carrier_subset) (fun z => (c.range z).1) (hρ i) (hρpos i)
    (fun z hz => c.one z (c.contains hz))
end P038SourceLocalized
end KnotHolonomy.ContractRevision20261117.SourceForward0306
