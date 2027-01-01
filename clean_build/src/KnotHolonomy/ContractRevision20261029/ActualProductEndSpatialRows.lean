import KnotHolonomy.ContractRevision20261029.ActualProductEndTimeJetReadout

/-! The actual three electric output rows of the original selfdual
projection. The SAME time/spatial components and the literal boundary
connection are retained, with the actual product orientation sign. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualProductEndSpatialRows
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
open NativeEndParameterGeometry NativeReferenceCurvatureFromSolution
open NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (nu : ℕ)
  (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)

include hD in
/-- Twice the electric part of the original selfdual projection, with the
actual orientation and original cyclic order. No ASD premise is used. -/
theorem actualProductEndSelfDual_electric_coefficient (F : ASDClosedGraph.TwoForm E)
    (z₀ : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) (i : Fin 3) :
    let q := ASDGeometry.endPoint G side p hp
    let e := actualProductEndFrame G nu z₀ side p hp
    let sigma := actualProductEndOrientationSign G nu z₀ side p hp
    nativeProductEndHilbertFrame E side p hp
      ((2 : ℝ) • (ASDClosedGraph.selfDualPart E D.metric F q) ![e 0,e i.succ]) =
      nativeProductEndHilbertFrame E side p hp (F q ![e 0,e i.succ]) +
        sigma • nativeProductEndHilbertFrame E side p hp
          (F q ![e (coneHodgeFirst i).succ,e (coneHodgeSecond i).succ]) := by
  let q := ASDGeometry.endPoint G side p hp
  let e := actualProductEndFrame G nu z₀ side p hp
  let sigma := actualProductEndOrientationSign G nu z₀ side p hp
  let H := nativeProductEndHilbertFrame E side p hp
  have hh : (ASDGeometry.hodgeAt G D.metric q (F q)) ![e 0,e i.succ] =
      sigma • F q ![e (coneHodgeFirst i).succ,e (coneHodgeSecond i).succ] := by
    have hc := actualHodgeAt_productEndFrame G nu z₀ side p hp D hD ht (F q)
    fin_cases i
    · exact congrFun hc 0
    · exact congrFun hc 1
    · exact congrFun hc 2
  change H ((2 : ℝ) • ((1/2 : ℝ) •
      (F q ![e 0,e i.succ] + (ASDGeometry.hodgeAt G D.metric q (F q)) ![e 0,e i.succ]))) = _
  rw [hh,smul_smul,show (2 : ℝ) * (1/2) = 1 by norm_num,one_smul,map_add,map_smul]

variable (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA hD in
/-- The three original electric rows are the time derivative, the original
boundary derivative of the SAME time component, and signed original curl. -/
theorem actualProductEndCartan_electric_readout (z₀ : Circle) (side : Bool)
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
    let alpha := nativeProductEndSpatialSmoothOneForm G E J a ha side t
    let cov := hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3)
      (B side).val (B side).property.1 (B side).property.2
    let Y := fun y => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ y i
    nativeProductEndHilbertFrame E side (x.val,t) hp
      ((2 : ℝ) • (ASDClosedGraph.selfDualPart E D.metric
        (nativeCartanForm E J Aref Dref a ha) q) ![e 0,e i.succ]) =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualSpatialContraction E side anchor a Y))
        (x.val,t) (0,1) -
      cov (nativeProductEndHilbertSlice E side (actualTimeContraction E side anchor a) t)
        x (Y x) +
      sigma • nativeSmoothHodgeD1 (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hD.1.ne') z₀ cov hcov alpha x (Y x) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint G side t x
  let e := actualProductEndFrame G nu z₀ side (x.val,t) hp
  let sigma := actualProductEndOrientationSign G nu z₀ side (x.val,t) hp
  let cov := hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3)
    (B side).val (B side).property.1 (B side).property.2
  let alpha := nativeProductEndSpatialSmoothOneForm G E J a ha side t
  let Y := fun y => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ y i
  have hm := actualProductEndCartan_mixed_readout E J Aref Dref B hA side anchor a ha t ht x Y
    (patchedConeFrame_contMDiff (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_ne_zero.mpr hD.1.ne') z₀ i)
  have hs : nativeProductEndHilbertFrame E side (x.val,t) hp
      (nativeCartanForm E J Aref Dref a ha q
        ![e (coneHodgeFirst i).succ,e (coneHodgeSecond i).succ]) =
      nativeSmoothHodgeD1 (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hD.1.ne') z₀ cov hcov alpha x (Y x) := by
    rw [nativeSmoothHodgeD1_apply,patchedConeHodgeTwo_frame _ (Nat.cast_ne_zero.mpr hD.1.ne')]
    exact nativeProductEndCartan_spatial E J Aref Dref B hA side a ha t ht x _ _
  exact (actualProductEndSelfDual_electric_coefficient E nu D hD
    (nativeCartanForm E J Aref Dref a ha) z₀ side (x.val,t) hp ht i).trans
      (congrArg₂ (fun u v : SU2HilbertTrace.HilbertSU2 => u + sigma • v) hm hs)

#print axioms actualProductEndSelfDual_electric_coefficient
#print axioms actualProductEndCartan_electric_readout
end KnotHolonomy.ContractRevision20261029.ActualProductEndSpatialRows
end
