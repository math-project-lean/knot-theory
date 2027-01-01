import KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature

/-! Literal original ordinary-chart coefficients of the same physical
connection, its actual native first jet, and its actual curvature. These
are evaluations of the original charted tensors, not new representatives. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryChartCoefficients
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def ordinaryTensorCoefficient {p : ℕ} (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle p) (index : Fin p → Fin 4) (z : Model 4) : AdjointModel := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact nativeFixedChartModelTensor AdjointModel q T ((extChartAt (𝓡 4) q).symm z)
    (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))

theorem ordinaryTensorCoefficient_repr {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle p)
    (index : Fin p → Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)
    (z : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis.repr
        (ordinaryTensorCoefficient S q T index z) out =
      tensorCoefficient AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        T q index out z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hz
  exact nativeFixedChartModelTensor_scalarCoefficient AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis q T z hz index out

def coreOrdinaryTensorJet (degree k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : ℕ) :
    CovariantTensor S.bundle (tensorRank degree j) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact (nativeSmoothTensorJet AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 a.val.val a.val.property.1 j).val

def coreOrdinaryOneCoefficient (q : ASDGeometry.Complement S.completion) (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) (i : Fin 4) (z : Model 4) : AdjointModel :=
  ordinaryTensorCoefficient S q a.val.val (fun _ => i) z

def coreOrdinaryFirstCoefficient (q : ASDGeometry.Complement S.completion) (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) (i j : Fin 4) (z : Model 4) : AdjointModel :=
  ordinaryTensorCoefficient S q (coreOrdinaryTensorJet S 1 k a 1) ![i,j] z

def ordinaryOneCoefficient (hS : S.GeometryConditions) (q : ASDGeometry.Complement S.completion)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (i : Fin 4) (z : Model 4) : AdjointModel :=
  ordinaryTensorCoefficient S q (canonicalBackground S hS u) (fun _ => i) z

def ordinaryFirstCoefficient (hS : S.GeometryConditions) (q : ASDGeometry.Complement S.completion)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (i j : Fin 4) (z : Model 4) : AdjointModel :=
  ordinaryTensorCoefficient S q (canonicalDerivative S hS u) ![i,j] z

def ordinaryReferenceCoefficient (q : ASDGeometry.Complement S.completion)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 4) (z : Model 4) : AdjointModel :=
  ordinaryTensorCoefficient S q (fun x => (referenceCurvature S u x).toContinuousMultilinearMap)
    ![i,j] z

def ordinaryCurvatureCoefficient (hS : S.GeometryConditions) (q : ASDGeometry.Complement S.completion)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 4) (z : Model 4) : AdjointModel :=
  ordinaryTensorCoefficient S q (fun x => (actualCurvature S hS u x).toContinuousMultilinearMap)
    ![i,j] z

def coreOrdinaryCurvature (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm S.bundle :=
  actualWeakCurvature S.bundle a.val.val (coreOrdinaryTensorJet S 1 k a 1) (referenceCurvature S u)

def coreOrdinaryCurvatureCoefficient (q : ASDGeometry.Complement S.completion) (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (i j : Fin 4) (z : Model 4) : AdjointModel :=
  ordinaryTensorCoefficient S q (fun x => (coreOrdinaryCurvature S k a u x).toContinuousMultilinearMap)
    ![i,j] z

#print axioms ordinaryTensorCoefficient_repr
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryChartCoefficients
