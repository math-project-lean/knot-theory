import ReferenceFields
import P044CompactSurfaceIntegral
import P044CompactCoreEndPullback
import P044SurfaceCutIntegral
import P044OriginalSurfaceCoverage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Heat.PH03
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Heat.PH05

/-! Actual PH03/PH04/PH05 consumption in the terminal surface integral.
The native global form and original measures are fixed before the late a.
PH03 supplies the normalized compact form, PH04 its actual original axis
readback, and PH05 the compensated strict-tail support. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SurfaceParents
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry EndpointIndexContracts
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceOpenCollarGluing SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open P044SurfaceExtension P044CompactSource P044GlobalColour P044Compensated P044CompactIntegral
open GP031045V2 GP031047 GP031050
open _root_.Topology
attribute [local instance] quotientTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (paired : P037SameWitness.Paired x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local instance : ChartedSpace (EuclideanHalfSpace 2) (PuncturedSource d.disk) :=
  puncturedSource_chartedSpace d.disk
variable
  (D3 : PH03Data x d n S hS hAb pos anchor hn paired.Q hReduction
    (GG38Data.ofOriginal x d n S hS hAb pos anchor hn paired.Q hReduction))
  (D4 : PH04Data x d n S hS)
  (D5 : PH05Data x d n hn S hS anchor paired)

include D3 D4 D5

/-- The final readback consumes the three actual parent outputs. -/
theorem reference_pullback_ofParents (a : (Knot036.ReferenceFields.Solution S))
    (p : Completion.Surface d.disk) (v : Fin 2 → V2) :
    retainedPullback x d n S (c_form x d n S hS) p v =
      Complex.I * -(referenceAxisCurvature S hS p v) / (2 * (Real.pi : ℂ)) := by
  letI := S.completion.surfaceCharts
  classical
  by_cases hp : p ∈ originalSurfacePortion x d S.completion
  · rw [retainedPullback_apply x d n S _ ⟨p,hp⟩ v]
    rw [D3.normalization]
    change Complex.I * P044SurfaceExtension.extend x d n S
      (P044NativeSurface.nativeOriginalSurfaceCurvature x d n S hS)
      (retainedInDivisor x d S.completion ⟨p,hp⟩)
      (fun i => localSurfaceDerivative x d n S ⟨p,hp⟩ (v i)) / _ = _
    rw [extend_local_surface_pullback]
    rw [D4.nativeAxisMatch a]
  · have ht : 1 < actualAttachedTime d.disk (Completion.surfaceMap d.disk p) :=
      lt_trans (by norm_num) (omitted_surface_gt_two x d n S p hp)
    have hz := D5.originalCompensatedAxisStrictTail a p ht
    simp [retainedPullback,hp,hz]

theorem both_source_densities_ofParents (a : (Knot036.ReferenceFields.Solution S)) :
    coreDensity x d n S (c_form x d n S hS) =
      P044OriginalSurface.cFormCoreDensity S.completion (fun p => -referenceAxisCurvature S hS p) ∧
    ∀ side : Bool, endDensity x d n S (c_form x d n S hS) side =
      P044OriginalSurface.cFormEndDensity S.completion (fun p => -referenceAxisCurvature S hS p) side := by
  letI := S.completion.surfaceCharts
  constructor
  · funext p
    unfold coreDensity P044OriginalSurface.cFormCoreDensity
    dsimp only
    rw [reference_pullback_ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5 a]
    rfl
  · intro side
    funext z
    unfold endDensity P044OriginalSurface.cFormEndDensity
    dsimp only
    rw [reference_pullback_ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5 a]
    rfl

theorem both_integrabilities_ofParents (a : (Knot036.ReferenceFields.Solution S)) :
    IntegrableForm x d n S (chernForm x d n S hS hAb) ∧
      SurfaceIntegrability S.completion (referenceAxisCurvature S hS) := by
  have hread := both_source_densities_ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5 a
  have h := P044CompensatedSurface.each_original_reference_CFormIntegrable S hS pos hAb a
  refine ⟨?_,P044CompensatedSurface.each_original_reference_SurfaceIntegrability S hS pos hAb a⟩
  constructor
  · change Integrable (coreDensity x d n S (c_form x d n S hS)) _
    rw [hread.1]
    exact h.1
  · intro side
    change IntegrableOn (endDensity x d n S (c_form x d n S hS) side) _ _
    rw [hread.2 side]
    exact h.2 side

theorem full_signed_integral_ofParents (a : (Knot036.ReferenceFields.Solution S)) :
    integral_Sigma x d n S (chernForm x d n S hS hAb) =
      P044OriginalSurface.originalCFormIntegral S.completion
        (fun p => -referenceAxisCurvature S hS p) ∧
    integral_Sigma x d n S (chernForm x d n S hS hAb) =
      fullSurfaceMonopoleIntegral S.completion (referenceAxisCurvature S hS) / 2 := by
  have hread := both_source_densities_ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5 a
  have heq : integral_Sigma x d n S (chernForm x d n S hS hAb) =
      P044OriginalSurface.originalCFormIntegral S.completion
        (fun p => -referenceAxisCurvature S hS p) := by
    unfold integral_Sigma P044OriginalSurface.originalCFormIntegral
    change (∫ p, coreDensity x d n S (c_form x d n S hS) p ∂properSourceAreaMeasure d.disk) +
      (∑ side : Bool, ∫ z in endParameterRegion, endDensity x d n S (c_form x d n S hS) side z) = _
    rw [hread.1]
    congr 1
    apply Finset.sum_congr rfl
    intro side _
    rw [hread.2 side]
  refine ⟨heq,?_⟩
  rw [heq]
  exact P044OriginalSurface.originalCFormIntegral_eq_half S.completion _

theorem full_signed_cut_independent_ofParents (a : (Knot036.ReferenceFields.Solution S)) (side : Bool)
    (T : ℝ) (hT : 1 < T) :
    (∫ z in endParameterRegion ∩ {z | z 1 < T},
      endDensity x d n S (c_form x d n S hS) side z) =
      ∫ z in endParameterRegion, endDensity x d n S (c_form x d n S hS) side z := by
  rw [(both_source_densities_ofParents x d n hn S hS hAb pos anchor paired hReduction D3 D4 D5 a).2 side]
  exact P044SurfaceCut.both_original_full_signed_end_cut_independent S hS hAb a side T hT

/-- The actual compact-source pullback uses its two genuine tangent maps. -/
theorem core_actual_pullback_ofParents (a : (Knot036.ReferenceFields.Solution S))
    (p : PuncturedSource d.disk) (v : Fin 2 → V2) :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    c_form x d n S hS (coreInSigma x d n S p)
      (fun i => mfderiv (modelWithCornersEuclideanHalfSpace 2) (𝓡 2)
        (coreInSigma x d n S) p (v i)) =
      Complex.I * -(referenceAxisCurvature S hS (Completion.surfaceCore d.disk p)
        (fun i => mfderiv (modelWithCornersEuclideanHalfSpace 2) (𝓡 2)
          (Completion.surfaceCore d.disk) p (v i))) / (2 * (Real.pi : ℂ)) := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  change normalized x d n S (P044NativeSurface.nativeOriginalSurfaceCurvature x d n S hS) _ _ = _
  rw [normalized_core_pullback,D4.nativeAxisMatch a]

/-- Both compact end maps use their unchanged full two-slot Jacobian. -/
theorem end_actual_pullback_ofParents (a : (Knot036.ReferenceFields.Solution S)) (side : Bool)
    (z : Model 2) (hzpos : 0 < z 1)
    (hz : surfaceEndParam d.disk side z ∈ originalSurfacePortion x d S.completion)
    (v : Fin 2 → V2) :
    letI := S.completion.surfaceCharts
    letI := originalSigmaChartedSpace x d S.completion
    c_form x d n S hS (endInSigmaAround x d n S side z hz z)
      (fun i => mfderiv (𝓡 2) (𝓡 2) (endInSigmaAround x d n S side z hz) z (v i)) =
      Complex.I * -(referenceAxisCurvature S hS (surfaceEndParam d.disk side z)
        (fun i => mfderiv (𝓡 2) (𝓡 2) (surfaceEndParam d.disk side) z (v i))) /
          (2 * (Real.pi : ℂ)) := by
  letI := S.completion.surfaceCharts
  letI := originalSigmaChartedSpace x d S.completion
  change normalized x d n S (P044NativeSurface.nativeOriginalSurfaceCurvature x d n S hS) _ _ = _
  rw [normalized_end_pullback x d n S _ side z hzpos hz v,D4.nativeAxisMatch a]

#print axioms reference_pullback_ofParents
#print axioms both_integrabilities_ofParents
#print axioms full_signed_integral_ofParents
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SurfaceParents
