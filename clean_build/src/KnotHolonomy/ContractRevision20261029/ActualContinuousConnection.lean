import KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartContinuous
import KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
import KnotHolonomy.ContractRevision20261020.NativeContinuousTensorGluing

/-!
The SAME original configuration has one continuous ordinary-chart
representative of its canonical zero jet. This follows from the already
proved H³ chart embedding and original order ≥ 4. The existing genuine
bundle-overlap gluing supplies a global a.e. identity. This is used to
prove intrinsic scalar measurability of the actual relative three-form;
it makes no regularity assumption on the preferred coefficient frame.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualContinuousConnection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeContinuousTensorGluing
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartSobolev
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem canonicalBackground_chart_continuous_representative
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (index : Fin 1 → Fin 4)
      (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension),
      ∃ f : Model 4 → ℝ,
        ContinuousOn f (chartDomain AdjointModel (V := Fiber S.bundle) a) ∧
        tensorCoefficient AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (canonicalBackground S hS u) a index out =ᵐ[
            volume.restrict (chartDomain AdjointModel (V := Fiber S.bundle) a)] f := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro index out
  have horder := hS.order_admissible
  exact originalSobolev_canonical_coefficient_continuous_representative
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
    hS.volume 1 (S.order - 1) u a 3 0 (by simp only [Fin.val_zero, zero_add]; omega)
    (by norm_num) index out

def actualConnectionContinuousChartCoefficient
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (a : ASDGeometry.Complement S.completion) (index : Fin 1 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    Model 4 → ℝ :=
  Classical.choose (canonicalBackground_chart_continuous_representative S hS u a index out)

theorem actualConnectionContinuousChartCoefficient_spec
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (a : ASDGeometry.Complement S.completion) (index : Fin 1 → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ContinuousOn (actualConnectionContinuousChartCoefficient S hS u a index out)
      (chartDomain AdjointModel (V := Fiber S.bundle) a) ∧
    tensorCoefficient AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (canonicalBackground S hS u) a index out =ᵐ[
        volume.restrict (chartDomain AdjointModel (V := Fiber S.bundle) a)]
      actualConnectionContinuousChartCoefficient S hS u a index out :=
  Classical.choose_spec (canonicalBackground_chart_continuous_representative S hS u a index out)

def actualConnectionContinuousModel
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (a : ASDGeometry.Complement S.completion) (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel :=
  nativeScalarChartModel AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (actualConnectionContinuousChartCoefficient S hS u a) z

theorem actualConnectionContinuousModel_continuousOn
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ContinuousOn (actualConnectionContinuousModel S hS u a)
      (chartDomain AdjointModel (V := Fiber S.bundle) a) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeScalarChartModel_continuousOn AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis _ _
    (fun index out => (actualConnectionContinuousChartCoefficient_spec S hS u a index out).1)

theorem actualConnectionContinuousModel_ae
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (fun z => nativeFixedChartModelTensor AdjointModel a (canonicalBackground S hS u)
      ((extChartAt (𝓡 4) a).symm z)) =ᵐ[
        volume.restrict (chartDomain AdjointModel (V := Fiber S.bundle) a)]
      actualConnectionContinuousModel S hS u a := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let U := chartDomain (n := 4) AdjointModel (V := Fiber S.bundle) a
  have hall : ∀ᵐ z ∂volume.restrict U, ∀ index out,
      tensorCoefficient AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (canonicalBackground S hS u) a index out z =
          actualConnectionContinuousChartCoefficient S hS u a index out z :=
    ae_all_iff.mpr (fun index => ae_all_iff.mpr (fun out =>
      (actualConnectionContinuousChartCoefficient_spec S hS u a index out).2))
  filter_upwards [hall, ae_restrict_mem
    (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) a).measurableSet]
      with z hz hzU
  exact nativeFixedChartModelTensor_eq_scalarModel (n := 4) AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a _ _ z hzU hz

/-- The representative lives in the original dependent tensor bundle. -/
def actualRegularConnection
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    CovariantTensor S.bundle 1 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeContinuousTensorGlue S.completion AdjointModel (actualConnectionContinuousModel S hS u)

theorem actualRegularConnection_ae
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    ∀ᵐ q ∂S.measure, actualRegularConnection S hS u q = canonicalBackground S hS u q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeContinuousTensorGlue_ae S.completion S.metricData.metric S.measure AdjointModel
    hS.volume _ _ (actualConnectionContinuousModel_continuousOn S hS u)
    (actualConnectionContinuousModel_ae S hS u)

theorem actualRegularConnection_model_continuousOn
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (a : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ContinuousOn (nativeFixedChartModelTensor AdjointModel a (actualRegularConnection S hS u))
      (nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeContinuousTensorGlue_model_continuousOn S.completion S.metricData.metric S.measure
    AdjointModel hS.volume _ _ (actualConnectionContinuousModel_continuousOn S hS u)
    (actualConnectionContinuousModel_ae S hS u) a

#print axioms actualRegularConnection_ae
#print axioms actualRegularConnection_model_continuousOn
end KnotHolonomy.ContractRevision20261029.ActualContinuousConnection
end
