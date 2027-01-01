import KnotHolonomy.ContractRevision20261029.ActualPhysicalTargetTestConstruction

/-! Supply the parallel-field and construction premises from the SAME
actual product end. The global smooth extension is selected by geometry
before any scalar/two-form test; the pointwise jet has the original
scalar sign and literal doubled two-form contraction. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalParallelTargetJet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeWeakCurvatureConstruction
open NativeProductEndSmoothOneForm NativeProductEndFields NativeProductEndInverse NativeEndParameterGeometry NativeEndTranslation
open PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
open ActualParallelTimeTargetTestJet ActualPhysicalTargetTestConstruction

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

/-- One geometric extension, chosen before every test and unknown. -/
theorem exists_actualPhysicalTargetTestField (p : NativeEndProduct K side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ Z : ASDConfiguration.VectorField (G := S.completion),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 4) _)) ∧
      Z =ᶠ[𝓝 (nativeProductEndPoint S.completion side p)]
        actualParallelEndFrame S.completion nu z0 side anchor 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact nativeProductEndPushforward_globalExtension S.completion side anchor
    (fun _ => (0,1)) (actualProductEndTimeLift_contMDiff (K := K) side)
      (nativeProductEndPoint S.completion side p) ⟨(p.1.val,p.2),rfl⟩

include hS in
theorem actualPhysicalTargetTest_firstJet
    (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (Z : ASDConfiguration.VectorField (G := S.completion))
    (hZ : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 4) _)))
    (heZ : Z =ᶠ[𝓝 (nativeProductEndPoint S.completion side p)]
      actualParallelEndFrame S.completion nu z0 side anchor 0)
    (f : Section S.bundle) (hf : SmoothSection S.bundle S.adjoint f)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel (fun x => (F x).toContinuousMultilinearMap))
    (d r : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let q := nativeProductEndPoint S.completion side p
    let e := actualParallelEndFrame S.completion nu z0 side anchor
    actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (actualTargetDualTestOneForm S.bundle S.metricData.metric Z f F) q ![e d q,e r q] =
      (if r = 0 then (1 : ℝ) else 0) • S.nativeAdjoint.val f q (e d q) + (2 : ℝ) •
        nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
          (fun x => (F x).toContinuousMultilinearMap) hF q ![e d q,e 0 q,e r q] := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let q := nativeProductEndPoint S.completion side p
  let e := actualParallelEndFrame S.completion nu z0 side anchor
  have hq : q.val ∈ actualEndOpen S.completion side := ⟨(p.1.val,p.2),rfl⟩
  have hXd := actualParallelEndFrame_contMDiffAt S.completion nu z0 side anchor
    S.metricData hS.metric d q hq
  have hYr := actualParallelEndFrame_contMDiffAt S.completion nu z0 side anchor
    S.metricData hS.metric r q hq
  have hpar : leviCivitaFormula S.metricData.metric Z (e d) q = 0 :=
    (nativeLeviCivita_germ_congr S.metricData.metric Z (e 0) (e d) (e d) q heZ
      Filter.EventuallyEq.rfl).trans
      (actualParallelEndFrame_time_derivative_zero S.completion nu z0 side anchor
        S.metricData hS.metric p ht d)
  have hm : S.metricData.metric.tensor q (e 0 q) (e r q) =
      (if r = 0 then (1 : ℝ) else 0) := by
    simpa only [eq_comm] using
      (actualParallelEndFrame_metric_germ S.completion nu z0 side anchor
        S.metricData hS.metric p ht 0 r).self_of_nhds
  have ha := actualTargetDualTestOneForm_smooth S.bundle S.adjoint S.metricData.metric Z hZ f hf F hF
  have hh := actualParallelTargetTest_firstJet S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint (actualTargetDualTestOneForm S.bundle S.metricData.metric Z f F)
    ha f hf F hF (e d) Z (e r) q hXd (hZ q) hYr hpar
    (Filter.Eventually.of_forall (fun x v =>
      actualTargetDualTestOneForm_apply S.bundle S.metricData.metric Z f F x (fun _ => v)))
  rw [heZ.self_of_nhds,hm] at hh
  exact hh

#print axioms exists_actualPhysicalTargetTestField
#print axioms actualPhysicalTargetTest_firstJet
end KnotHolonomy.ContractRevision20261029.ActualPhysicalParallelTargetJet
end
