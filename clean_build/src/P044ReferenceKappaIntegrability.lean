import ReferenceFields
import KnotHolonomy.ContractRevision20261020.NativeReferenceGlobalScalarEnergy
import KnotHolonomy.ContractRevision20261020.NativeHodgeSignedDensity
import KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm

/-! The original signed reference kappa density is continuous without a
measurability hypothesis on the discontinuously selected preferred frame.
We use the exact original four-form in a smooth fixed chart, divided by
the nonzero actual signed metric density. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ReferenceKappa
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeAdjointScalarEnergy
open NativeAdjointChartIsometry NativeCurvatureTraceBounds NativeKappaEnergyIdentity
open NativeReferenceCoverEnergy NativeReferenceGlobalScalarEnergy
open NativeReferenceCurvatureSmoothness NativeOriginalSolutionCurvature
open KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)

def fixedChartKappa (F : ASDClosedGraph.TwoForm E)
    (a : ASDGeometry.Complement G) (z : Model 4) : ℝ :=
  ((∑ k : Fin 6, (-2 : ℝ) *
    ⟪actualAdjointChartTwoTensor E J
        (fun q => (F q).toContinuousMultilinearMap) a
        (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) z,
      actualAdjointChartTwoTensor E J
        (fun q => (F q).toContinuousMultilinearMap) a
        (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) z⟫_ℝ) /
      (8 * Real.pi^2)) / nativeChartSignedDensity G g a z

theorem curvatureKappaDensity_fixedChart
    (F : ASDClosedGraph.TwoForm E)
    (a : ASDGeometry.Complement G) (z : Model 4)
    (hz : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      z ∈ chartDomain (n := 4) AdjointModel (V := Fiber E) a) :
    ASDClosedGraph.curvatureKappaDensity E g F ((extChartAt (𝓡 4) a).symm z) =
      fixedChartKappa E J g F a z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  rw [curvatureKappaDensity_any_basis E g F _ (actualChartTangentBasis a z hz.1)]
  rw [← nativeHodgeBasisVolume_eq_signedDensity]
  rw [nativeHodgeBasisVolume_chart G g a z hz.1]
  unfold fixedChartKappa
  congr 1
  simp only [physicalCurvatureC2FourForm, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, physicalCurvatureTraceFourForm, traceTwoTwoFourForm_eq_original_six]
  simp only [div_eq_mul_inv, one_mul]
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [realTraceProduct_eq]
  rw [actualAdjointChartTwoTensor_eq E J _ a _ _ z hz,
    actualAdjointChartTwoTensor_eq E J _ a _ _ z hz,
    continuousLinearEquivAt_inner E J a ((extChartAt (𝓡 4) a).symm z) hz.2]
  simp only [actualChartTangentBasis_apply]
  rfl

theorem curvatureKappaDensity_continuous
    (F : ASDClosedGraph.TwoForm E)
    (hF : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel (fun q => (F q).toContinuousMultilinearMap)) :
    Continuous (ASDClosedGraph.curvatureKappaDensity E g F) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let f := ASDClosedGraph.curvatureKappaDensity E g F
  apply continuous_iff_continuousAt.mpr
  intro a
  let e := extChartAt (𝓡 4) a
  let U := chartDomain (n := 4) AdjointModel (V := Fiber E) a
  have hpoly : ContinuousOn
      (fun z => ∑ k : Fin 6, (-2 : ℝ) *
        ⟪actualAdjointChartTwoTensor E J (fun q => (F q).toContinuousMultilinearMap)
            a (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) z,
          actualAdjointChartTwoTensor E J (fun q => (F q).toContinuousMultilinearMap)
            a (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
              (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) z⟫_ℝ) U := by
    apply continuousOn_finsetSum
    intro k _
    exact continuousOn_const.mul
      ((actualAdjointChartTwoTensor_contDiffOn E J _ hF a _ _).continuousOn.inner
        (actualAdjointChartTwoTensor_contDiffOn E J _ hF a _ _).continuousOn)
  have hratio : ContinuousOn (fixedChartKappa E J g F a) U :=
    (hpoly.div_const _).div
      ((nativeChartSignedDensity_contDiffOn G g a).continuousOn.mono (fun _ hz => hz.1))
      (fun z hz => nativeChartSignedDensity_ne_zero G g a z hz.1)
  have heq : EqOn (fun z => f (e.symm z)) (fixedChartKappa E J g F a) U := by
    intro z hz
    exact curvatureKappaDensity_fixedChart E J g F a z hz
  have hloc : ContinuousOn (fun z => f (e.symm z)) U :=
    (continuousOn_congr heq).mpr hratio
  have hu : e a ∈ U := by
    refine ⟨mem_extChartAt_target a, ?_⟩
    change e.symm (e a) ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet
    rw [extChartAt_to_inv]
    exact mem_baseSet_trivializationAt _ _ a
  have hUa : U ∈ 𝓝 (e a) :=
    (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber E) a).mem_nhds hu
  have hc : ContinuousAt (fun x => f (e.symm (e x))) a :=
    (hloc.continuousAt hUa).comp (continuousAt_extChartAt (I := 𝓡 4) a)
  apply hc.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 4) a] with x hx
  exact congrArg f (e.left_inv hx).symm

variable {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem originalReferenceKappa_continuous
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) :
    Continuous (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fref) :=
  curvatureKappaDensity_continuous S.bundle S.adjoint S.metricData.metric Fref
    (originalReferenceCurvature_smoothTensor S.bundle S.adjoint S.reference S.nativeAdjoint Fref hFref)

theorem originalReferenceKappa_aestronglyMeasurable
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) :
    AEStronglyMeasurable (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fref) S.measure :=
  (originalReferenceKappa_continuous S Fref hFref).aestronglyMeasurable

include hS in
theorem originalReferenceKappa_integrable
    (hflat : S.BoundaryIsFlat)
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) :
    Integrable (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fref) S.measure := by
  have he := actualReferenceScalarEnergy_integrable S hS hflat Fref hFref
  apply (he.div_const (8 * Real.pi^2)).mono'
    (originalReferenceKappa_aestronglyMeasurable S Fref hFref)
  filter_upwards [] with q
  simpa only [Real.norm_eq_abs, actualReferenceScalarEnergy] using
    abs_curvatureKappaDensity_le S.bundle S.adjoint S.metricData.metric Fref q

include hS in
theorem eachOriginalSolution_referenceKappa_integrable
    (hflat : S.BoundaryIsFlat) (a : (Knot036.ReferenceFields.Solution S)) :
    Integrable (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
      (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order a)) S.measure :=
  originalReferenceKappa_integrable S hS hflat _
    (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order a)

include hS in
/-- The original Abelian boundary hypothesis already contains the flatness
needed for every late original solution. -/
theorem eachOriginalSolution_referenceKappa_integrable_of_abelian
    (hAb : EndpointIndexContracts.AbelianBoundary S) (a : (Knot036.ReferenceFields.Solution S)) :
    Integrable (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
      (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order a)) S.measure :=
  eachOriginalSolution_referenceKappa_integrable S hS (fun side => (hAb side).1) a

#print axioms curvatureKappaDensity_continuous
#print axioms originalReferenceKappa_integrable
#print axioms eachOriginalSolution_referenceKappa_integrable
#print axioms eachOriginalSolution_referenceKappa_integrable_of_abelian
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ReferenceKappa
