import KnotHolonomy.ContractRevision20261021.ActualCurvatureContinuousChartCoefficients
import KnotHolonomy.ContractRevision20261020.NativeContinuousTensorUniqueness
import KnotHolonomy.ContractRevision20261020.NativeTwoTensorAlternation

/-! SOURCE CANDIDATE, not yet natively verified. One actual global
continuous two-form is reconstructed from the continuous ordinary-chart
coefficients of the SAME E21 physical curvature. The genuine tangent and
bundle transition laws and the actual metric measure give pointwise
overlap equality. Half-antisymmetrization preserves the same a.e. class
and, by continuous uniqueness, the same glued tensor at every point.
No regularity, realization, or index conclusion is added to Raw.Input.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureChartRegularity
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeContinuousTensorGluing
open KnotHolonomy.ContractRevision20261020.NativeTwoTensorAlternation

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance actualContinuousCurvatureMeasurableSpace :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance actualContinuousCurvatureBorelSpace :
    BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualCurvatureContinuousModel
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (a : ASDGeometry.Complement S.completion) (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel :=
  nativeScalarChartModel ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (actualCurvatureContinuousChartCoefficient S hS u a) z

theorem actualCurvatureContinuousModel_continuousOn
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ContinuousOn (actualCurvatureContinuousModel S hS u a)
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) a) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeScalarChartModel_continuousOn ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis _ _
    (fun index out => (actualCurvatureContinuousChartCoefficient_spec S hS u a index out).1)

theorem actualCurvatureContinuousModel_ae
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (fun z => nativeFixedChartModelTensor ASDAdjoint.AdjointModel a
      (fun x => (actualCurvature S hS u x).toContinuousMultilinearMap)
        ((extChartAt (𝓡 4) a).symm z))
      =ᵐ[volume.restrict
        (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) a)]
      actualCurvatureContinuousModel S hS u a := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let U : Set (Model 4) :=
    chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) a
  have hall : ∀ᵐ z ∂volume.restrict U, ∀ index out,
      tensorCoefficient ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun x => (actualCurvature S hS u x).toContinuousMultilinearMap) a index out z =
      actualCurvatureContinuousChartCoefficient S hS u a index out z :=
    (ae_all_iff).mpr (fun index => (ae_all_iff).mpr (fun out =>
      (actualCurvatureContinuousChartCoefficient_spec S hS u a index out).2))
  filter_upwards [hall, ae_restrict_mem
    (nativeWeakChartDomain_isOpen (n := 4) ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber S.bundle) a).measurableSet] with z hz hzU
  exact nativeFixedChartModelTensor_eq_scalarModel (n := 4) ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber S.bundle)
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a _ _ z hzU hz

def actualRegularTensor
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ASDAdjoint.CovariantTensor S.bundle 2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeContinuousTensorGlue S.completion ASDAdjoint.AdjointModel
    (actualCurvatureContinuousModel S hS u)

def actualRegularCurvature
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    KnotHolonomy.FullContracts20261013.ASDClosedGraph.TwoForm S.bundle := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact fun q => nativeAlternatingProjection (actualRegularTensor S hS u q)

theorem actualRegularTensor_ae
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∀ᵐ q ∂S.measure, actualRegularTensor S hS u q =
      (actualCurvature S hS u q).toContinuousMultilinearMap := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeContinuousTensorGlue_ae S.completion S.metricData.metric S.measure
    ASDAdjoint.AdjointModel hS.volume _ _
    (actualCurvatureContinuousModel_continuousOn S hS u)
    (actualCurvatureContinuousModel_ae S hS u)

theorem actualRegularTensor_model_continuousOn
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ContinuousOn (nativeFixedChartModelTensor ASDAdjoint.AdjointModel a
      (actualRegularTensor S hS u))
      (nativeTensorChartBase (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber S.bundle) a) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeContinuousTensorGlue_model_continuousOn S.completion S.metricData.metric
    S.measure ASDAdjoint.AdjointModel hS.volume _ _
    (actualCurvatureContinuousModel_continuousOn S hS u)
    (actualCurvatureContinuousModel_ae S hS u) a

/-- The same physical curvature class, with precisely the direction used
by physical representation, ASD and energy transport. -/
theorem actualRegularCurvature_ae
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∀ᵐ q ∂S.measure, actualCurvature S hS u q = actualRegularCurvature S hS u q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  filter_upwards [actualRegularTensor_ae S hS u] with q hq
  change actualCurvature S hS u q = nativeAlternatingProjection (actualRegularTensor S hS u q)
  rw [hq, nativeAlternatingProjection_fixes]

theorem actualRegularCurvature_model_continuousOn
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ContinuousOn (nativeFixedChartModelTensor (n := 4) ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber S.bundle) a
      (fun x : ASDGeometry.Complement S.completion =>
        (actualRegularCurvature S hS u x).toContinuousMultilinearMap))
      (nativeTensorChartBase (n := 4) ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber S.bundle) a) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeFixedChartModelTensor_alternation_continuousOn (n := 4)
    ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle)
    (actualRegularTensor S hS u) a
    (nativeTensorChartBase (n := 4) ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber S.bundle) a)
    (actualRegularTensor_model_continuousOn S hS u a)

/-- Alternation changes no point of the one globally glued tensor. -/
theorem actualRegularCurvature_tensor_eq
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    (fun q : ASDGeometry.Complement S.completion =>
      (actualRegularCurvature S hS u q).toContinuousMultilinearMap) =
      actualRegularTensor S hS u := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  apply nativeContinuousTensor_eq_of_ae_eq S.completion S.metricData.metric S.measure
    ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) hS.volume _ _
    (actualRegularCurvature_model_continuousOn S hS u)
    (actualRegularTensor_model_continuousOn S hS u)
  filter_upwards [actualRegularCurvature_ae S hS u, actualRegularTensor_ae S hS u]
    with q hF hT
  exact (congrArg ContinuousAlternatingMap.toContinuousMultilinearMap hF.symm).trans hT.symm

#print axioms actualCurvatureContinuousModel_continuousOn
#print axioms actualCurvatureContinuousModel_ae
#print axioms actualRegularTensor_ae
#print axioms actualRegularTensor_model_continuousOn
#print axioms actualRegularCurvature_ae
#print axioms actualRegularCurvature_model_continuousOn
#print axioms actualRegularCurvature_tensor_eq
end KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
