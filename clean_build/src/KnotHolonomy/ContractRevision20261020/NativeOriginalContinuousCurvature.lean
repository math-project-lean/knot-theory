import KnotHolonomy.ContractRevision20261020.NativeContinuousTensorUniqueness
import KnotHolonomy.ContractRevision20261020.NativeTwoTensorAlternation
import KnotHolonomy.ContractRevision20261020.NativeOriginalCurvatureContinuousCoefficients

/-! ONE global actual curvature representative for the SAME original
solution. The original scalar continuous representatives are assembled in
the genuine tangent/adjoint bundle charts and glued using their original
metric-volume a.e. class. Half-antisymmetrization returns an original
alternating TwoForm and fixes that class exactly; pointwise uniqueness
then proves that even its underlying tensor is the SAME glued tensor. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalContinuousCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeCanonicalSolutionCurvature
open NativeOriginalCanonicalChartSobolev NativeFixedChartTensorAssembly
open NativeContinuousTensorGluing NativeTwoTensorAlternation

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (hμ : ASDGeometry.MetricVolumeCondition G g μ) (m : ℕ) (hm : 4 ≤ m)
local instance nativeOriginalContinuousCurvatureMeasurableSpace : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance nativeOriginalContinuousCurvatureBorelSpace : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

def originalCurvatureContinuousModel
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (a : ASDGeometry.Complement G) (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel :=
  nativeScalarChartModel ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
    (canonicalOriginalCurvatureContinuousChartCoefficient E J atlas g μ Aref Dref hμ m hm u a) z

theorem originalCurvatureContinuousModel_continuousOn
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContinuousOn (originalCurvatureContinuousModel E J atlas g μ Aref Dref hμ m hm u a)
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact nativeScalarChartModel_continuousOn ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
    _ _ (fun index out => (canonicalOriginalCurvatureContinuousChartCoefficient_spec
      E J atlas g μ Aref Dref hμ m hm u a index out).1)

theorem originalCurvatureContinuousModel_ae
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    (fun z => nativeFixedChartModelTensor ASDAdjoint.AdjointModel a
      (fun x => (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m
        (by omega) u x).toContinuousMultilinearMap) ((extChartAt (𝓡 4) a).symm z))
      =ᵐ[volume.restrict (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)]
        originalCurvatureContinuousModel E J atlas g μ Aref Dref hμ m hm u a := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let U : Set (Model 4) := chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a
  have hall : ∀ᵐ z ∂volume.restrict U, ∀ index out,
      tensorCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        (fun x => (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m
          (by omega) u x).toContinuousMultilinearMap) a index out z =
      canonicalOriginalCurvatureContinuousChartCoefficient E J atlas g μ Aref Dref hμ m hm u a index out z :=
    (ae_all_iff).mpr (fun index => (ae_all_iff).mpr (fun out =>
      (canonicalOriginalCurvatureContinuousChartCoefficient_spec
        E J atlas g μ Aref Dref hμ m hm u a index out).2))
  filter_upwards [hall,ae_restrict_mem
    (nativeWeakChartDomain_isOpen (n := 4) ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber E) a).measurableSet]
      with z hz hzU
  exact nativeFixedChartModelTensor_eq_scalarModel (n := 4) ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber E)
    ASDDomains.coefficientBasis a _ _ z hzU hz

def canonicalOriginalRegularTensor
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ASDAdjoint.CovariantTensor E 2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact nativeContinuousTensorGlue G ASDAdjoint.AdjointModel
    (originalCurvatureContinuousModel E J atlas g μ Aref Dref hμ m hm u)

def canonicalOriginalRegularCurvature
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ASDClosedGraph.TwoForm E := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact fun q => nativeAlternatingProjection
    (canonicalOriginalRegularTensor E J atlas g μ Aref Dref hμ m hm u q)

theorem canonicalOriginalRegularTensor_ae
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ∀ᵐ q ∂μ, canonicalOriginalRegularTensor E J atlas g μ Aref Dref hμ m hm u q =
      (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m
        (by omega) u q).toContinuousMultilinearMap := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact nativeContinuousTensorGlue_ae G g μ ASDAdjoint.AdjointModel hμ _ _
    (originalCurvatureContinuousModel_continuousOn E J atlas g μ Aref Dref hμ m hm u)
    (originalCurvatureContinuousModel_ae E J atlas g μ Aref Dref hμ m hm u)

theorem canonicalOriginalRegularTensor_model_continuousOn
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContinuousOn (nativeFixedChartModelTensor ASDAdjoint.AdjointModel a
      (canonicalOriginalRegularTensor E J atlas g μ Aref Dref hμ m hm u))
      (nativeTensorChartBase (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact nativeContinuousTensorGlue_model_continuousOn G g μ ASDAdjoint.AdjointModel hμ _ _
    (originalCurvatureContinuousModel_continuousOn E J atlas g μ Aref Dref hμ m hm u)
    (originalCurvatureContinuousModel_ae E J atlas g μ Aref Dref hμ m hm u) a

/-- The ONE original alternating two-form represents precisely the SAME
canonical curvature, in the direction consumed by the original physical
representation/ASD/energy transport. -/
theorem canonicalOriginalRegularCurvature_ae
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    ∀ᵐ q ∂μ, canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m (by omega) u q =
      canonicalOriginalRegularCurvature E J atlas g μ Aref Dref hμ m hm u q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  filter_upwards [canonicalOriginalRegularTensor_ae E J atlas g μ Aref Dref hμ m hm u] with q hq
  change canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m (by omega) u q =
    nativeAlternatingProjection (canonicalOriginalRegularTensor E J atlas g μ Aref Dref hμ m hm u q)
  rw [hq,nativeAlternatingProjection_fixes]

include hμ hm in
theorem canonicalOriginalRegularCurvature_model_continuousOn
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContinuousOn (nativeFixedChartModelTensor (n := 4) ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber E) a
      (fun x : ASDGeometry.Complement G =>
        (canonicalOriginalRegularCurvature E J atlas g μ Aref Dref hμ m hm u x).toContinuousMultilinearMap))
      (nativeTensorChartBase (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact nativeFixedChartModelTensor_alternation_continuousOn (n := 4)
    ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E)
    (canonicalOriginalRegularTensor E J atlas g μ Aref Dref hμ m hm u) a
    (nativeTensorChartBase (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
    (canonicalOriginalRegularTensor_model_continuousOn E J atlas g μ Aref Dref hμ m hm u a)

include hμ hm in
/-- Half-antisymmetrization changes no glued tensor value: both are
continuous representatives of the SAME original alternating class. -/
theorem canonicalOriginalRegularCurvature_tensor_eq
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m) :
    (fun q : ASDGeometry.Complement G =>
      (canonicalOriginalRegularCurvature E J atlas g μ Aref Dref hμ m hm u q).toContinuousMultilinearMap) =
      canonicalOriginalRegularTensor E J atlas g μ Aref Dref hμ m hm u := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  apply nativeContinuousTensor_eq_of_ae_eq G g μ ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber E) hμ _ _
    (canonicalOriginalRegularCurvature_model_continuousOn E J atlas g μ Aref Dref hμ m hm u)
    (canonicalOriginalRegularTensor_model_continuousOn E J atlas g μ Aref Dref hμ m hm u)
  filter_upwards [canonicalOriginalRegularCurvature_ae E J atlas g μ Aref Dref hμ m hm u,
    canonicalOriginalRegularTensor_ae E J atlas g μ Aref Dref hμ m hm u] with q hF hT
  exact (congrArg ContinuousAlternatingMap.toContinuousMultilinearMap hF.symm).trans hT.symm

#print axioms canonicalOriginalRegularCurvature
#print axioms canonicalOriginalRegularCurvature_ae
#print axioms canonicalOriginalRegularCurvature_model_continuousOn
#print axioms canonicalOriginalRegularCurvature_tensor_eq

end KnotHolonomy.ContractRevision20261020.NativeOriginalContinuousCurvature
