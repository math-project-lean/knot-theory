import KnotHolonomy.ContractRevision20261029.ActualProductEndFullScalar
import KnotHolonomy.ContractRevision20261029.ActualProductEndSpatialRows
import KnotHolonomy.ContractRevision20261029.ActualProductEndTimeComponent

set_option maxHeartbeats 8000000

/-! Correct scalar/time sign normalization of the ORIGINAL end operator.
The actual orientation multiplies the time component in the domain and the
scalar component in the target. The spatial boundary operator is exactly
the original nativeConeExtendedHessian, including its scalar divergence.
These are smooth-core identities, not a maximal-domain or spectral result. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualProductEndSignedHessian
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
open NativeProductEndCartan NativeProductEndAdjointFrame NativeEndTranslation
open NativeProductEndHilbertConnection NativeProductEndHilbertSpatial
open NativeEndParameterGeometry NativeReferenceCurvatureFromSolution NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout
open ActualProductEndFullScalar ActualProductEndSpatialRows ActualProductEndTimeComponent

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA hD in
/-- Scalar output of the SAME first jet after the required scalar target
normalization. The original scalar Hessian component is retained. -/
theorem actualProductEndFirstJet_signed_hessian_scalar (z₀ : Circle) (side : Bool)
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
    let sigma := actualProductEndOrientationSign G nu z₀ side (x.val,t) hp
    let psi := actualProductEndTimeSmoothSection E J side anchor a ha t
    let alpha := nativeProductEndSpatialSmoothOneForm G E J a ha side t
    sigma • nativeProductEndHilbertFrame E side (x.val,t) hp
      (∑ i : Fin 4,
        actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q
          ![metricFrame D.metric q i,metricFrame D.metric q i]) =
      sigma • mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualTimeContraction E side anchor a))
        (x.val,t) (0,1) +
      sigma • (nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hD.1.ne') z₀
        (B side).val (B side).property.1 (B side).property.2 (sigma • psi,alpha)).1 x := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  have h := actualProductEndFirstJet_scalar_readout E J nu D hD Aref Dref B hA
    z₀ side anchor a ha t ht x
  exact (congrArg (fun v : SU2HilbertTrace.HilbertSU2 =>
    actualProductEndOrientationSign G nu z₀ side (x.val,t) _ • v) h).trans (smul_add _ _ _)

include hA hD in
/-- With the actual sign on the SAME time input, the original three
electric rows are precisely time differentiation plus sigma times the
original native Hessian. Neither a scalar row nor a stabilizer is removed. -/
theorem actualProductEndCartan_signed_hessian_row (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (i : Fin 3) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
    let q := nativeProductEndSlicePoint G side t x
    let e := actualProductEndFrame G nu z₀ side (x.val,t) hp
    let sigma := actualProductEndOrientationSign G nu z₀ side (x.val,t) hp
    let psi := actualProductEndTimeSmoothSection E J side anchor a ha t
    let alpha := nativeProductEndSpatialSmoothOneForm G E J a ha side t
    let Y := fun y => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ y i
    nativeProductEndHilbertFrame E side (x.val,t) hp
      ((2 : ℝ) • (ASDClosedGraph.selfDualPart E D.metric
        (nativeCartanForm E J Aref Dref a ha) q) ![e 0,e i.succ]) =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualSpatialContraction E side anchor a Y))
        (x.val,t) (0,1) +
      sigma • (nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hD.1.ne') z₀
        (B side).val (B side).property.1 (B side).property.2 (sigma • psi,alpha)).2 x (Y x) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  let sigma := actualProductEndOrientationSign G nu z₀ side (x.val,t) hp
  let psi := actualProductEndTimeSmoothSection E J side anchor a ha t
  let alpha := nativeProductEndSpatialSmoothOneForm G E J a ha side t
  let cov := hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3)
    (B side).val (B side).property.1 (B side).property.2
  let Y := fun y => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ y i
  have hsign : sigma * sigma = 1 := by
    unfold sigma actualProductEndOrientationSign nativeScalarOrientationSign
    split <;> norm_num
  have hB : (nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hD.1.ne') z₀
        (B side).val (B side).property.1 (B side).property.2 (sigma • psi,alpha)).2 x (Y x) =
      -(sigma • cov psi x (Y x)) + nativeSmoothHodgeD1 (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hD.1.ne') z₀ cov hcov alpha x (Y x) := by
    change -(nativeSmoothD0 cov hcov (sigma • psi) x (Y x)) + _ = _
    rw [map_smul]
    rfl
  refine (actualProductEndCartan_electric_readout E nu D hD J Aref Dref B hA
    z₀ side anchor a ha t ht x i).trans ?_
  rw [hB,smul_add,smul_neg,smul_smul,hsign,one_smul]
  simp only [sub_eq_add_neg,add_assoc] <;> rfl

#print axioms actualProductEndFirstJet_signed_hessian_scalar
#print axioms actualProductEndCartan_signed_hessian_row
end KnotHolonomy.ContractRevision20261029.ActualProductEndSignedHessian
end
