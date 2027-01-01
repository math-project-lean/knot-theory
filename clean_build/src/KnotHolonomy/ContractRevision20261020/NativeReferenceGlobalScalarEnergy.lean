import KnotHolonomy.ContractRevision20261020.NativeReferenceCoverEnergy
import KnotHolonomy.ContractRevision20261020.NativeAmbientScalarIntegration
import KnotHolonomy.ContractRevision20261020.NativeReferenceFlatEnds
import KnotHolonomy.ContractRevision20261020.NativeOriginalReferenceScalarEnergy

/-! Global scalar energy of the SAME original reference curvature.
The actual normal covering geometry supplies bounded energy through the
axis, the original metric law supplies finite volume of compact ambient
sets, and the literal flat reference ends make this curvature exactly
zero beyond outward time one. No preferred curvature-array Lp hypothesis
or separately chosen physical curvature is introduced. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeReferenceGlobalScalarEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeReferenceCoverEnergy NativeAmbientMetricVolume NativeAmbientScalarIntegration
open NativeReferenceFlatEnds NativeOriginalSolutionCurvature NativeCovariantCalculus
open NativeMetricCoordinates PositiveWeightSupply

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem actualReferenceScalarEnergy_locallyBoundedAlongComplement
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) :
    LocallyBoundedAlongComplement S.completion (actualReferenceScalarEnergy S Fref) := by
  apply locallyBoundedAlongComplement_of_surface_bounds S.completion _
    (actualReferenceScalarEnergy_continuous S Fref hFref)
  intro s
  obtain ⟨V,B,hVo,hpV,_hBn,hbound⟩ :=
    actualReferenceScalarEnergy_normal_neighborhood_bound S hS Fref hFref s
      (Completion.surfaceMap d s) (S.atlas.covers_surface s)
  exact ⟨V,B,hVo,hpV,hbound⟩

include hS in
theorem actualReferenceScalarEnergy_zero_on_tail
    (hflat : S.BoundaryIsFlat)
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (q : ASDGeometry.Complement S.completion)
    (hq : 1 < actualAttachedTime d q.val) : actualReferenceScalarEnergy S Fref q = 0 := by
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hzero : Fref q = 0 := by
    rcases nativeComplement_middle_or_exact_tail S.completion q with hmiddle | ⟨side,p,ht,hp,heq⟩
    · exact (not_lt_of_ge hmiddle hq).elim
    · apply originalReferenceCurvature_flatEnd S.bundle S.boundary S.reference hS.ends
        Fref hFref side (hflat side) q
      · change q.val ∈ range (ASDGeometry.openEndMap (d := d) side)
        exact ⟨p,congrArg Subtype.val heq.symm⟩
      · exact hq
  change ‖CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1)
      (fun p => (Fref p).toContinuousMultilinearMap) q‖ ^ 2 = 0
  rw [actualWeightedTwoTensor_norm_sq]
  simp [hzero]

include hS in
/-- The full global scalar integrability theorem for ANY actual
represented original reference curvature with the original flat ends. -/
theorem actualReferenceScalarEnergy_integrable
    (hflat : S.BoundaryIsFlat)
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) :
    Integrable (actualReferenceScalarEnergy S Fref) S.measure := by
  have hvol := actualAmbientMetricVolume_isLocallyFiniteMeasure S.completion nu hS.metric.1
    S.metricData hS.metric.2.1 S.measure hS.volume
  have hf := actualScalar_integrableOn_ambient_compact S.completion S.measure hvol
    (actualReferenceScalarEnergy S Fref)
    (actualReferenceScalarEnergy_continuous S Fref hFref).aestronglyMeasurable
    (actualReferenceScalarEnergy_nonneg S Fref)
    (actualReferenceScalarEnergy_locallyBoundedAlongComplement S hS Fref hFref)
    {p : Completion.Ambient d | actualAttachedTime d p ≤ 1}
    (nativeAttachedTime_sublevel_isCompact d 1)
  apply hf.integrable_of_forall_notMem_eq_zero
  intro q hq
  exact actualReferenceScalarEnergy_zero_on_tail S hS hflat Fref hFref q (lt_of_not_ge hq)

include hS in
/-- Direct use of the SAME referenceCurvature recovered from the given
original solution. This supplies precisely the reference scalar-energy
input of the canonical original solution's global energy estimate. -/
theorem originalSolution_referenceCurvature_scalarEnergy_integrable
    (hflat : S.BoundaryIsFlat) (u : S.Solution) :
    Integrable (fun q => ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun p => (referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order u p).toContinuousMultilinearMap) q‖ ^ 2) S.measure :=
  actualReferenceScalarEnergy_integrable S hS hflat _
    (referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u)

#print axioms actualReferenceScalarEnergy_integrable
#print axioms originalSolution_referenceCurvature_scalarEnergy_integrable

end KnotHolonomy.ContractRevision20261020.NativeReferenceGlobalScalarEnergy
