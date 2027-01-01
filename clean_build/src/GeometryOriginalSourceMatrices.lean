import GeometryRawChartNorms
import GeometryChartMatrixTransport
import GeometryLocalizationFrames
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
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
local instance p038SourceLocalizedTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p038SourceLocalizedMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p038SourceLocalizedBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance p038SourceLocalizedT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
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

def fixedCoordinates (i : (A).Chart) : NativeOrdered 4 1 (F i) ≃L[ℝ] NativeE 12 :=
  actualSourceFrame Q.D8.metric B i 0

abbrev Stage (i : (A).Chart) (K : Set E4) := P038.RawChartCore.Stage R1 i K

theorem sourceCutoff_compact {i : (A).Chart} {K : Set E4}
    (c : NativeCutoff A i K) : HasCompactSupport c.value :=
  HasCompactSupport.intro c.compact_carrier (fun z hz =>
    P038.Cutoffs.cutoff_zero_of_out c.support_subset hz)

/-- The original I03 finite native source insertion, at this actual chart and
actual compact weight. The closed support stage inherits this completion's norm. -/
def physicalInsertion (i : (A).Chart) (K : Set E4) (c : NativeCutoff A i K) (m : ℕ) :=
  P038.RawChartNorms.physicalInsertion B C hC hL Q.D8.metric i 1 m R1 K c.value (ρ i)
    c.smooth.continuous (sourceCutoff_compact x d n S anchor hn Q c)
    (c.support_subset.trans c.carrier_subset) (fun z => (c.range z).1) (hρ i) (hρpos i)

def rawChart (i : (A).Chart) (K : Set E4) (hK : IsCompact K)
    (hKU : K ⊆ (A).domain i) (m : ℕ) : Stage x d n S hS hAb pos anchor hn Q hReduction i K →ₗ[ℝ]
      SchwartzGraphCompletion 4 12 m :=
  P038.RawChartCore.graph R1 i K hK hKU
    (fixedCoordinates x d n S hS hAb pos anchor hn Q hReduction i) m

/-- Same physical half-density and genuine source frame, relative to a fixed
coordinate identification used only to build the original Schwartz insertion. -/
def matrix (i : (A).Chart) (z : E4) : NativeE 12 →L[ℝ] NativeE 12 :=
  (originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i z).comp
    (fixedCoordinates x d n S hS hAb pos anchor hn Q hReduction i).symm.toContinuousLinearMap

def inverseMatrix (i : (A).Chart) (z : E4) : NativeE 12 →L[ℝ] NativeE 12 :=
  (fixedCoordinates x d n S hS hAb pos anchor hn Q hReduction i).toContinuousLinearMap.comp
    (originalPhysicalSourceInverse x d n S hS hAb pos anchor hn Q hReduction i z)

theorem matrix_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (matrix x d n S hS hAb pos anchor hn Q hReduction i) ((A).domain i) :=
  (originalPhysicalSource_smooth x d n S hS hAb pos anchor hn Q hReduction i).clm_comp contDiffOn_const

theorem inverseMatrix_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (inverseMatrix x d n S hS hAb pos anchor hn Q hReduction i) ((A).domain i) :=
  contDiffOn_const.clm_comp
    (originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn Q hReduction i)

theorem matrix_inverse (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) (v : NativeE 12) :
    inverseMatrix x d n S hS hAb pos anchor hn Q hReduction i z
      (matrix x d n S hS hAb pos anchor hn Q hReduction i z v) = v := by
  change fixedCoordinates x d n S hS hAb pos anchor hn Q hReduction i
    (originalPhysicalSourceInverse x d n S hS hAb pos anchor hn Q hReduction i z
      (originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i z
        ((fixedCoordinates x d n S hS hAb pos anchor hn Q hReduction i).symm v))) = v
  rw [originalPhysicalSource_inverse_source x d n S hS hAb pos anchor hn Q hReduction i z hz]
  exact ContinuousLinearEquiv.apply_symm_apply _ _


end P038SourceLocalized
end KnotHolonomy.ContractRevision20261117.SourceForward0306
