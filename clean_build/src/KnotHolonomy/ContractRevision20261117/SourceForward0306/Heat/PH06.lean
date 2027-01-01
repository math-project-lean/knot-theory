import ReferenceFields
import P044CompactSurfaceParentReadback
import P044CompactIntegrationGeometry

/-! C0306-373, original P044 PH06 terminal.
The compact integral uses the literal positively oriented GP03 surface,
actual two-slot pullbacks, original compact-source area, and BOTH full
signed end measures. All finite bands, null seams, and cut-independence
are retained. PH03/PH04/PH05 are consumed on the same paired Q/B before
each late original solution. C is the actual global Chern-form integral;
J_ref is the original full compensated monopole integral. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry EndpointIndexContracts
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceOpenCollarGluing SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapShrunkCover
open P044SurfaceExtension P044CompactSource P044GlobalColour P044Compensated P044CompactIntegral
open P044SurfaceParents P044Retained GP031045V2 GP031047 GP031050
open _root_.Topology
attribute [local instance] quotientTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
local instance ph06AttachmentTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance ph06AttachmentMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance ph06AttachmentBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance ph06SourceCharts : ChartedSpace (EuclideanHalfSpace 2) (PuncturedSource d.disk) :=
  puncturedSource_chartedSpace d.disk
variable (paired : P037SameWitness.Paired x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "V2" => EuclideanSpace ℝ (Fin 2)

def PH06CorePullbackLaw : Prop :=
  ∀ (a : (Knot036.ReferenceFields.Solution S)) (p : PuncturedSource d.disk) (v : Fin 2 → V2),
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  c_form x d n S hS (coreInSigma x d n S p)
    (fun i => mfderiv (modelWithCornersEuclideanHalfSpace 2) (𝓡 2)
      (coreInSigma x d n S) p (v i)) =
    Complex.I * -(referenceAxisCurvature S hS (Completion.surfaceCore d.disk p)
      (fun i => mfderiv (modelWithCornersEuclideanHalfSpace 2) (𝓡 2)
        (Completion.surfaceCore d.disk) p (v i))) / (2 * (Real.pi : ℂ))

def PH06EndPullbackLaw : Prop :=
  ∀ (a : (Knot036.ReferenceFields.Solution S)) (side : Bool) (z : Model 2) (hzpos : 0 < z 1)
    (hz : surfaceEndParam d.disk side z ∈ originalSurfacePortion x d S.completion)
    (v : Fin 2 → V2),
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  c_form x d n S hS (endInSigmaAround x d n S side z hz z)
    (fun i => mfderiv (𝓡 2) (𝓡 2) (endInSigmaAround x d n S side z hz) z (v i)) =
    Complex.I * -(referenceAxisCurvature S hS (surfaceEndParam d.disk side z)
      (fun i => mfderiv (𝓡 2) (𝓡 2) (surfaceEndParam d.disk side) z (v i))) /
        (2 * (Real.pi : ℂ))

/-- All original terminal obligations, with no replacement curvature,
source measure, finite band, orientation, or late-solution assumption. -/
structure PH06Data : Prop where
  geometry : P044IntegrationGeometry.IntegrationGeometry x d n S
  fixedSurface : GP03Data x d n S hn paired.Q.D7
  normalization : ∀ y v, c_form x d n S hS y v =
    Complex.I * Omega_cp x d n S hS y v / (2 * (Real.pi : ℂ))
  alternating : ∀ y v, v 0 = v 1 → c_form x d n S hS y v = 0
  realValued : ∀ y v, (c_form x d n S hS y v).im = 0
  bothCapsZero : ∀ y : Sigma x d n S,
    y.val ∈ range (leftInclusion (actualTwoCapOverlap x d S.completion)) → c_form x d n S hS y = 0
  compactIntegrable : ∀ a : (Knot036.ReferenceFields.Solution S), IntegrableForm x d n S (chernForm x d n S hS hAb)
  originalIntegrable : ∀ a : (Knot036.ReferenceFields.Solution S),
    SurfaceIntegrability S.completion (referenceAxisCurvature S hS)
  actualCorePullback : PH06CorePullbackLaw x d n S hS
  actualBothEndPullback : PH06EndPullbackLaw x d n S hS
  sameCut : paired.Q.beta = paired.B.gamma
  positiveGamma : 0 < paired.B.gamma
  bothCoreRetained : ∀ q : Completion.Ambient d.disk, actualAttachedTime d.disk q ≤ 2 →
    q ∈ retainedAmbient x d n hn S anchor paired
  completeFiniteBands : ∀ r : capAttachmentOriginalPiece x d S.completion,
    actualAttachedTime d.disk r.val ∈ Ioo (2 + paired.B.gamma / 3) (2 + 2 * paired.B.gamma / 3) →
      r ∈ retainedOriginalOpen x d S.completion paired.Q.beta
  bothSideFiniteBands : ∀ side : Bool,
    P037OriginalSourceBands.retainedSideBand x d n hn S anchor paired.B side ⊆
      (retainedOriginalOpen x d S.completion paired.Q.beta : Set _)
  retainedDomain : ∀ p : Completion.Surface d.disk,
    Completion.surfaceMap d.disk p ∈ retainedAmbient x d n hn S anchor paired →
      p ∈ originalSurfacePortion x d S.completion
  originalFullReadback : ∀ a : (Knot036.ReferenceFields.Solution S),
    integral_Sigma x d n S (chernForm x d n S hS hAb) =
      P044OriginalSurface.originalCFormIntegral S.completion (fun p => -referenceAxisCurvature S hS p)
  fullSignedReadback : ∀ a : (Knot036.ReferenceFields.Solution S),
    integral_Sigma x d n S (chernForm x d n S hS hAb) =
      ((∫ p, monopoleDensity S.completion (referenceAxisCurvature S hS) p ∂properSourceAreaMeasure d.disk) +
        (∫ z in endParameterRegion, endMonopoleDensity S.completion (referenceAxisCurvature S hS) false z) +
        (∫ z in endParameterRegion, endMonopoleDensity S.completion (referenceAxisCurvature S hS) true z)) / 2
  bothFullEndsCutIndependent : ∀ (a : (Knot036.ReferenceFields.Solution S)) (side : Bool) (T : ℝ), 1 < T →
    (∫ z in endParameterRegion ∩ {z | z 1 < T}, endDensity x d n S (c_form x d n S hS) side z) =
      ∫ z in endParameterRegion, endDensity x d n S (c_form x d n S hS) side z
  C_is_actual_integral : C x d n S hS hAb = integral_Sigma x d n S (chernForm x d n S hS hAb)
  integral_eq_half_reference : ∀ a : (Knot036.ReferenceFields.Solution S),
    integral_Sigma x d n S (chernForm x d n S hS hAb) =
      fullSurfaceMonopoleIntegral S.completion (referenceAxisCurvature S hS) / 2

/-- Actual PH03/04/05 input consumption. Every curvature readback in the
terminal integral passes through the parent normalized form, actual
native-reference match, and compensated strict-tail support. -/
def PH06Data.ofParents
    (D3 : PH03Data x d n S hS hAb pos anchor hn paired.Q hReduction
      (GG38Data.ofOriginal x d n S hS hAb pos anchor hn paired.Q hReduction))
    (D4 : PH04Data x d n S hS) (D5 : PH05Data x d n hn S hS anchor paired) :
    PH06Data x d n hn S hS hAb anchor paired where
  geometry := P044IntegrationGeometry.IntegrationGeometry.ofOriginal x d n S
  fixedSurface := D3.geometry
  normalization := D3.normalization
  alternating := c_form_diagonal_zero x d n S hS
  realValued := c_form_real x d n S hS
  bothCapsZero := by
    intro y hy
    apply ContinuousMultilinearMap.ext
    intro v
    rw [D3.normalization,D3.capZero y hy]
    simp
  compactIntegrable := fun a =>
    (both_integrabilities_ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5 a).1
  originalIntegrable := fun a =>
    (both_integrabilities_ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5 a).2
  actualCorePullback := core_actual_pullback_ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5
  actualBothEndPullback := end_actual_pullback_ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5
  sameCut := D5.sameCut
  positiveGamma := D5.positiveGamma
  bothCoreRetained := D5.bothCoreRetained
  completeFiniteBands := D5.commonFiniteBand
  bothSideFiniteBands := D5.bothSideBands
  retainedDomain := P044OriginalCoverage.paired_retained_surface x d n hn S anchor paired
  originalFullReadback := fun a =>
    (full_signed_integral_ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5 a).1
  fullSignedReadback := by
    intro a
    rw [(full_signed_integral_ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5 a).1]
    exact P044OriginalSurface.originalCFormIntegral_full_signed_readback S.completion _
  bothFullEndsCutIndependent := full_signed_cut_independent_ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5
  C_is_actual_integral := rfl
  integral_eq_half_reference := fun a =>
    (full_signed_integral_ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5 a).2

include hn pos anchor paired hReduction

def PH06Data.ofOriginal : PH06Data x d n hn S hS hAb anchor paired :=
  let D3 := PH03Data.ofOriginal x d n S hS hAb pos anchor hn paired.Q hReduction
  let D4 := PH04Data.ofOriginal x d n S hS
  let D5 := PH05Data.ofPH04 x d n hn S hS anchor paired hAb D4
  PH06Data.ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5

/-- The literal original PH06 terminal, for each late original a.
The two full signed ends occur separately in the final readback. -/
theorem signed_full_surface_integral (a : (Knot036.ReferenceFields.Solution S)) :
    IntegrableForm x d n S (chernForm x d n S hS hAb) ∧
    SurfaceIntegrability S.completion (referenceAxisCurvature S hS) ∧
    C x d n S hS hAb = integral_Sigma x d n S (chernForm x d n S hS hAb) ∧
    integral_Sigma x d n S (chernForm x d n S hS hAb) =
      fullSurfaceMonopoleIntegral S.completion (referenceAxisCurvature S hS) / 2 ∧
    integral_Sigma x d n S (chernForm x d n S hS hAb) =
      ((∫ p, monopoleDensity S.completion (referenceAxisCurvature S hS) p ∂properSourceAreaMeasure d.disk) +
        (∫ z in endParameterRegion, endMonopoleDensity S.completion (referenceAxisCurvature S hS) false z) +
        (∫ z in endParameterRegion, endMonopoleDensity S.completion (referenceAxisCurvature S hS) true z)) / 2 := by
  let D := PH06Data.ofOriginal x d n hn S hS hAb pos anchor paired hReduction
  exact ⟨D.compactIntegrable a,D.originalIntegrable a,D.C_is_actual_integral,
    D.integral_eq_half_reference a,D.fullSignedReadback a⟩

#print axioms PH06Data.ofParents
#print axioms PH06Data.ofOriginal
#print axioms signed_full_surface_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306
