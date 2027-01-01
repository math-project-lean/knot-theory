import KnotHolonomy.ContractRevision20261029.ActualProductEndSpatialJetReadout
import KnotHolonomy.ContractRevision20261029.ActualBoundaryTraceContraction
import KnotHolonomy.ContractRevision20261021.ActualProductEndTrace

set_option maxHeartbeats 8000000

/-! The original scalar spatial trace in the actual end frame. The same
physical first tensor and the original boundary divergence are retained;
the coordinate contraction is only the proved metric dictionary. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualProductEndScalarReadout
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
open NativeProductEndTangentBasis NativeEndParameterGeometry NativeReferenceCurvatureFromSolution
open KnotHolonomy.ContractRevision20261021.ActualProductEndTrace
open ActualBoundaryRaisedCoordinates ActualBoundaryTraceContraction
open ActualProductEndSpatialJetReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA in
/-- The SAME smooth physical first jet, traced on the actual three spatial
orthonormal vectors, equals the original boundary coordinate divergence. -/
theorem actualProductEndSpatialJet_scalar_frame (z₀ : Circle) (side : Bool)
    (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
    let q := nativeProductEndSlicePoint G side t x
    let e := actualProductEndFrame G nu z₀ side (x.val,t) hp
    let alpha := nativeProductEndSpatialSmoothOneForm G E J a ha side t
    let cov := hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3)
      (B side).val (B side).property.1 (B side).property.2
    (∑ i : Fin 3, nativeProductEndHilbertFrame E side (x.val,t) hp
      (actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q
        ![e i.succ,e i.succ])) =
      coneSmoothCoordinateDivergence (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hD.1.ne') z₀ cov hcov alpha x := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint G side t x
  let L : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 4) q :=
    nativeProductEndSpatialLift (G := G) side (x.val,t) hp
  let H := (nativeProductEndHilbertFrame E side (x.val,t) hp).toContinuousLinearEquiv.toContinuousLinearMap
  let T := actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q
  let T3 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 3) x)
      SU2HilbertTrace.HilbertSU2 :=
    H.compContinuousMultilinearMap (T.compContinuousLinearMap (fun _ => L))
  have hT3 (v w : TangentSpace (𝓡 3) x) : T3 ![v,w] = H (T ![L v,L w]) := by
    change H (T (fun i => L (![v,w] i))) = H (T ![L v,L w])
    congr 2
  have htrace := actualBoundaryTwoTensor_trace_coordinate
    (ASDGeometry.endKnot (K := K) side) (Nat.cast_ne_zero.mpr hD.1.ne') z₀ x T3
  simp only [hT3] at htrace
  have hblock := actualProductEndSpatialJet_scalar_block E J nu D hD Aref Dref B hA
    z₀ side a ha t ht x
  exact htrace.trans hblock.symm

#print axioms actualProductEndSpatialJet_scalar_frame
end KnotHolonomy.ContractRevision20261029.ActualProductEndScalarReadout
end
