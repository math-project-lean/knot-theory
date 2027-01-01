import KnotHolonomy.ContractRevision20261029.ActualEndCompactTestExtension
import KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests

/-! The compact native test reconstructed from the actual physical end
readout is literally the same signed time section and spatial one-form.
There is no independent boundary test witness or replacement Hessian. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualEndNativeTestCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeProductEndInverse
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeEndTranslation
open NativeProductEndHilbertConnection NativeProductEndHilbertSpatial NativeEndParameterGeometry NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
open KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout
open KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
open ActualEndSmoothTestReadout ActualEndCompactTestExtension ActualProductEndTimeComponent

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) (nu : ℕ) (z₀ : Circle)

theorem actualEndSignedTestReadout_slice (c : ℝ) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    actualEndSignedTestReadout E nu z₀ c side a (x,t) =
      fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀
        (smoothNativeField (ASDGeometry.endKnot (K := K) side)
          (c • actualProductEndTimeSmoothSection E J side anchor a ha t,
            nativeProductEndSpatialSmoothOneForm G E J a ha side t)) x := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint G side t x
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change c • nativeProductEndHilbertFrame E side (x.val,t) hp
      (oneFormLinear a q (actualProductEndFrame G nu z₀ side (x.val,t) hp 0)) =
      c • nativeProductEndHilbertSlice E side (actualTimeContraction E side anchor a) t x
    apply congrArg (fun v : SU2HilbertTrace.HilbertSU2 => c • v)
    rw [nativeProductEndHilbertSlice,nativeProductEndHilbertSection_apply]
    exact congrArg (fun v => nativeProductEndHilbertFrame E side (x.val,t) hp (oneFormLinear a q v))
      (actualOutwardTimeField_atPoint G side anchor (x,t)).symm
  · fin_cases j <;> rfl

variable (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)

/-- An actual compact test in the ORIGINAL native core, constructed from
the SAME physical test and its support rather than supplied separately. -/
def actualEndPhysicalTestCore (c : ℝ) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement G)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen G side)
    (hsupp : ∀ q, q ∉ C → a q = 0) (t : ℝ) :
    nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ :=
  actualProductTestCore (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hD.1) z₀
    (actualEndRealTimeTest E nu z₀ c side a)
    (actualEndRealTimeTest_contMDiff E nu z₀ J D hD c side anchor a ha C hC hCend hsupp)
    (actualEndRealTimeTest_hasCompactSupport E nu z₀ c side anchor a C hC hCend hsupp) t

theorem actualEndPhysicalTestCore_same_slice (c : ℝ) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement G)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen G side)
    (hsupp : ∀ q, q ∉ C → a q = 0) (t : Completion.PositiveTime) :
    (actualEndPhysicalTestCore E J nu z₀ D hD c side anchor a ha C hC hCend hsupp t.val).val =
      (c • actualProductEndTimeSmoothSection E J side anchor a ha t,
        nativeProductEndSpatialSmoothOneForm G E J a ha side t) := by
  let b := actualEndPhysicalTestCore E J nu z₀ D hD c side anchor a ha C hC hCend hsupp t.val
  let v := (c • actualProductEndTimeSmoothSection E J side anchor a ha t,
    nativeProductEndSpatialSmoothOneForm G E J a ha side t)
  have hc := actualProductTestCore_coordinates (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hD.1) z₀ (actualEndRealTimeTest E nu z₀ c side a)
    (actualEndRealTimeTest_contMDiff E nu z₀ J D hD c side anchor a ha C hC hCend hsupp)
    (actualEndRealTimeTest_hasCompactSupport E nu z₀ c side anchor a C hC hCend hsupp) t.val
  have he (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
      smoothNativeField (ASDGeometry.endKnot (K := K) side) b.val x =
        smoothNativeField (ASDGeometry.endKnot (K := K) side) v x := by
    have hcoord : fiberCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ x
        (smoothNativeField (ASDGeometry.endKnot (K := K) side) b.val x) =
        fiberCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ x
          (smoothNativeField (ASDGeometry.endKnot (K := K) side) v x) :=
      (congrFun hc x).trans
        ((actualEndRealTimeTest_atPositive E nu z₀ c side a (x,t)).trans
          (actualEndSignedTestReadout_slice E J nu z₀ c side anchor a ha t x))
    have h := congrArg (fiberReconstruct (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ x) hcoord
    simpa only [fiberReconstruct_coordinates _ (Nat.cast_ne_zero.mpr hD.1.ne')] using h
  apply Prod.ext
  · apply ContMDiffSection.ext
    intro x
    exact congrArg Prod.fst (he x)
  · apply ContMDiffSection.ext
    intro x
    exact congrArg Prod.snd (he x)

#print axioms actualEndSignedTestReadout_slice
#print axioms actualEndPhysicalTestCore_same_slice
end KnotHolonomy.ContractRevision20261029.ActualEndNativeTestCore
end
