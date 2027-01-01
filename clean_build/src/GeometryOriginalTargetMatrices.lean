import GeometryTargetChartCore
import GeometrySingleChartWeights
import GeometryAmbientTarget
import GeometryChartMatrixTransport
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
local instance p038TargetLocalizedTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p038TargetLocalizedMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p038TargetLocalizedBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance p038TargetLocalizedT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native



namespace P038TargetLocalized
open NativeFiniteJets NativeTargetJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
open P038Geometry P038.Cutoffs
local notation "R0" => (P).D29.tensor.ordered 0
local notation "Ra" => (P).D29.tensor.alternating 2
local notation "R2" => (P).D29.tensor.ordered 2

/-- Fixed coordinates on the original scalar/alternating fibre, prior to the
actual pointwise SD restriction. The later physical target has rank12. -/
def fixedCoordinates (i : (A).Chart) :
    P038.TargetCoefficientEnergy.Fibre 4 (F i) ≃L[ℝ] NativeE 21 :=
  (((continuousMultilinearCurryFin0 ℝ E4 (F i)).toContinuousLinearEquiv).prodCongr
    (ContinuousLinearEquiv.refl ℝ (NativeAlternating 4 2 (F i)))).trans
      (originalAmbientCoordinates x d n S hS hAb pos anchor hn Q hReduction i)

abbrev Stage (i : (A).Chart) (K : Set E4) := P038.TargetChartCore.Stage R0 Ra R2 H i K

local instance : Fintype (A).Chart := inferInstanceAs (Fintype (Fin Q.D7.charts.finite.size))

theorem targetCutoff_compact {i : (A).Chart} {K : Set E4}
    (c : NativeCutoff A i K) : HasCompactSupport c.value :=
  HasCompactSupport.intro c.compact_carrier (fun z hz => P038.Cutoffs.cutoff_zero_of_out c.support_subset hz)

/-- Literal W04 originalOrderedForm, with the given actual chart weight and
zero weights at other charts. No replacement completion is introduced. -/
def form (i : (A).Chart) (K : Set E4) (c : NativeCutoff A i K) (m : ℕ) :
    PreInnerProductSpace.Core ℝ (Analytic.W04.OriginalCore x d n S hS hAb pos anchor hn Q hReduction) :=
  Analytic.W04.originalOrderedForm x d n S hS hAb pos anchor hn Q hReduction m
    (P038.SingleChartWeights.single i c.value)
    (P038.SingleChartWeights.continuous i c.value c.smooth.continuous)
    (P038.SingleChartWeights.compact i c.value (targetCutoff_compact x d n S anchor hn Q c))
    (P038.SingleChartWeights.support_subset i c.value (c.support_subset.trans c.carrier_subset))
    (P038.SingleChartWeights.nonneg i c.value (fun z => (c.range z).1))

def physicalInsertion (i : (A).Chart) (K : Set E4) (c : NativeCutoff A i K) (m : ℕ) :
    Stage x d n S hS hAb pos anchor hn Q hReduction i K →ₗ[ℝ]
      completedCore (form x d n S hS hAb pos anchor hn Q hReduction i K c m) :=
  (coreInsertion (form x d n S hS hAb pos anchor hn Q hReduction i K c m)).comp
    (Stage x d n S hS hAb pos anchor hn Q hReduction i K).subtype

def rawChart (i : (A).Chart) (K : Set E4) (hK : IsCompact K)
    (hKU : K ⊆ (A).domain i) (m : ℕ) : Stage x d n S hS hAb pos anchor hn Q hReduction i K →ₗ[ℝ]
      SchwartzGraphCompletion 4 21 m :=
  P038.TargetChartCore.graph R0 Ra R2 H i K hK hKU
    (fixedCoordinates x d n S hS hAb pos anchor hn Q hReduction i) m

def matrix (i : (A).Chart) (z : E4) : NativeE 21 →L[ℝ] NativeE 12 :=
  (originalPhysicalTarget x d n S hS hAb pos anchor hn Q hReduction i z).comp
    (originalAmbientCoordinates x d n S hS hAb pos anchor hn Q hReduction i).symm.toContinuousLinearMap

def inverseMatrix (i : (A).Chart) (z : E4) : NativeE 12 →L[ℝ] NativeE 21 :=
  (originalAmbientCoordinates x d n S hS hAb pos anchor hn Q hReduction i).toContinuousLinearMap.comp
    (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z)

theorem matrix_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (matrix x d n S hS hAb pos anchor hn Q hReduction i) ((A).domain i) :=
  (originalPhysicalTarget_smooth x d n S hS hAb pos anchor hn Q hReduction i).clm_comp contDiffOn_const

theorem inverseMatrix_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (inverseMatrix x d n S hS hAb pos anchor hn Q hReduction i) ((A).domain i) :=
  contDiffOn_const.clm_comp
    (originalPhysicalTargetInverse_smooth x d n S hS hAb pos anchor hn Q hReduction i)

/-- The inverse identity is proved on the actual original SD value. -/
theorem matrix_inverse_on_core (i : (A).Chart) (K : Set E4)
    (s : Stage x d n S hS hAb pos anchor hn Q hReduction i K)
    (z : E4) (hz : z ∈ (A).domain i) :
    inverseMatrix x d n S hS hAb pos anchor hn Q hReduction i z
      (matrix x d n S hS hAb pos anchor hn Q hReduction i z
        (fixedCoordinates x d n S hS hAb pos anchor hn Q hReduction i
          (P038.TargetChartCore.nativeField R0 Ra R2 H i K s z))) =
      fixedCoordinates x d n S hS hAb pos anchor hn Q hReduction i
        (P038.TargetChartCore.nativeField R0 Ra R2 H i K s z) := by
  let p : NativeChartLocalization.genuineTargetFibre H Q.D8.metric B i ⟨z,hz⟩ :=
    (s.val.1.val i z 0,⟨s.val.2.val.val i z,s.val.2.property i z hz⟩)
  have hp := originalPhysicalTarget_inverse_target x d n S hS hAb pos anchor hn Q hReduction i ⟨z,hz⟩ p
  change originalAmbientCoordinates x d n S hS hAb pos anchor hn Q hReduction i
    (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z
      (originalPhysicalTarget x d n S hS hAb pos anchor hn Q hReduction i z
        ((originalAmbientCoordinates x d n S hS hAb pos anchor hn Q hReduction i).symm
          (originalAmbientCoordinates x d n S hS hAb pos anchor hn Q hReduction i (p.1,p.2.val))))) =
    originalAmbientCoordinates x d n S hS hAb pos anchor hn Q hReduction i (p.1,p.2.val)
  rw [ContinuousLinearEquiv.symm_apply_apply,hp]
end P038TargetLocalized
end KnotHolonomy.ContractRevision20261117.SourceForward0306
