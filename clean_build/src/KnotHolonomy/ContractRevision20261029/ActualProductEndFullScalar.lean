import KnotHolonomy.ContractRevision20261029.ActualProductEndScalarReadout
import KnotHolonomy.ContractRevision20261029.ActualProductEndTimeJetReadout

/-! Full scalar row of the original physical first jet on its actual
product end. Its time derivative and original spatial divergence are both
derived from the retained metric and EndReferenceCondition. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualProductEndFullScalar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeWeakCurvatureConstruction
open NativeProductEndFields NativeProductEndInverse NativeProductEndSmoothOneForm
open NativeProductEndElectricForm NativeProductEndAdjointFrame NativeEndTranslation
open NativeProductEndHilbertConnection
open NativeProductEndTangentBasis NativeEndParameterGeometry NativeReferenceCurvatureFromSolution
open KnotHolonomy.ContractRevision20261021.ActualProductEndTrace
open KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout
open ActualProductEndScalarReadout ActualProductEndTimeJetReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA hD in
/-- The trace of the SAME physical first jet, in its original metric frame,
is the actual time derivative plus the original boundary divergence. -/
theorem actualProductEndFirstJet_scalar_readout (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
    let q := nativeProductEndSlicePoint G side t x
    let alpha := nativeProductEndSpatialSmoothOneForm G E J a ha side t
    let cov := hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3)
      (B side).val (B side).property.1 (B side).property.2
    nativeProductEndHilbertFrame E side (x.val,t) hp
      (∑ i : Fin 4,
        actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q
          ![metricFrame D.metric q i,metricFrame D.metric q i]) =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualTimeContraction E side anchor a))
        (x.val,t) (0,1) +
      coneSmoothCoordinateDivergence (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hD.1.ne') z₀ cov hcov alpha x := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint G side t x
  let T := actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q
  have htrace := actualMetricTrace_productEndFrame G nu z₀ side (x.val,t) hp D hD ht T
  refine (congrArg (nativeProductEndHilbertFrame E side (x.val,t) hp) htrace).trans ?_
  rw [map_sum,Fin.sum_univ_succ]
  exact congrArg₂ (fun u v : SU2HilbertTrace.HilbertSU2 => u+v)
    (actualProductEndFirstJet_time_time_readout E J nu D hD Aref Dref B hA
      z₀ side anchor a ha t ht x)
    (actualProductEndSpatialJet_scalar_frame E J nu D hD Aref Dref B hA
      z₀ side a ha t ht x)

#print axioms actualProductEndFirstJet_scalar_readout
end KnotHolonomy.ContractRevision20261029.ActualProductEndFullScalar
end
