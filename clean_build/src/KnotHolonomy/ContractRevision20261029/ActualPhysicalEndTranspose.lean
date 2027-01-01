import KnotHolonomy.ContractRevision20261029.ActualPhysicalEndWeakTest
import KnotHolonomy.ContractRevision20261029.ActualMaximalEndTailWeak
import KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching

set_option maxHeartbeats 8000000

/-! The actual physical compact-test transpose with the now proved
original outer/inner sign. Its relation to the SAME physical trace and
selfdual rows retains the minus time derivative explicitly. The original
maximal equation and both L1 pairings are supplied on the literal end tail. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace LinearPMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalEndTranspose
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeProductEndSmoothOneForm NativeEndParameterGeometry
open NativeProductEndTangentBasis NativeProductEndInverse NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualEndSmoothTestReadout ActualEndCompactTestExtension ActualEndNativeTestCore
open ActualConeWeakProductIntegral ActualMaximalEndTailWeak ActualPhysicalEndWeakTest
open ActualSeamOrientationMatching

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
  (a : CovariantTensor S.bundle 1)
  (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    SmoothTensor AdjointModel a)
  (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
  (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)

def actualPhysicalEndTestTranspose (p : NativeEndProduct K side) : RealForm :=
  actualProductTestTranspose (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hS.metric.1)
    z₀ (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    (actualEndRealTimeTest S.bundle nu z₀ (if side then 1 else -1) side a)
    (actualEndRealTimeTest_contMDiff S.bundle nu z₀ S.adjoint S.metricData hS.metric
      (if side then 1 else -1) side anchor a ha C hC hCend hsupp)
    (actualEndRealTimeTest_hasCompactSupport S.bundle nu z₀ (if side then 1 else -1)
      side anchor a C hC hCend hsupp) (if side then 1 else -1) (p.1,p.2.val)

/-- The positive physical rows differ from the actual test transpose by
twice the time derivative. The sign is proved from the original seam,
rather than supplied as an additional hypothesis. -/
theorem actualPhysicalEndTestTranspose_eq_rows (p : NativeEndProduct K side) (hp : 1 < p.2.val) :
    actualPhysicalEndTestTranspose S hS z₀ side anchor a ha C hC hCend hsupp p =
      actualEndPhysicalSmoothRows S.bundle S.adjoint nu z₀ S.metricData S.reference S.nativeAdjoint
        side a ha p - (2 : ℝ) •
          actualProductTestTimeDerivative (ASDGeometry.endKnot (K := K) side)
            (actualEndRealTimeTest S.bundle nu z₀ (if side then 1 else -1) side a) (p.1,p.2.val) := by
  have hsign : (if side then (1 : ℝ) else -1) =
      actualProductEndOrientationSign S.completion nu z₀ side (p.1.val,p.2)
          ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property) :=
    (actualProductEndOrientationSign_value d S.completion nu hS.metric.1 z₀ side _ _).symm
  rw [actualEndPhysicalSmoothRows_eq_time_hessian S.bundle S.adjoint nu z₀
    S.metricData S.reference S.nativeAdjoint hS.metric S.boundary hS.ends
    (if side then 1 else -1) side anchor a ha C hC hCend hsupp p.2 hp p.1 hsign]
  change -_ + _ = (_ + _) - (2 : ℝ) • _
  rw [two_smul]
  abel

variable (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
  (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
  (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)

include hchi hchiTime hcchi in
/-- Both pairings of the literal physical test transpose are L1, from
the original maximal field's L2 and the constructed compact smooth test. -/
theorem actualPhysicalEndTestTranspose_pairings_integrable :
    Integrable (fun p : NativeEndProduct K side =>
      inner ℝ (actualConeProductField _ u chi (p.1,p.2.val))
        (actualPhysicalEndTestTranspose S hS z₀ side anchor a ha C hC hCend hsupp p))
      (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    Integrable (fun p : NativeEndProduct K side =>
      inner ℝ (actualConeProductSource _ u w chi chiTime (if side then 1 else -1) (p.1,p.2.val))
        (actualEndSignedTestReadout S.bundle nu z₀ (if side then 1 else -1) side a p))
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have h := actualMaximalGraph_positiveTail_integrable hS.metric.1 side z₀
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    (actualEndRealTimeTest S.bundle nu z₀ (if side then 1 else -1) side a)
    (actualEndRealTimeTest_contMDiff S.bundle nu z₀ S.adjoint S.metricData hS.metric
      (if side then 1 else -1) side anchor a ha C hC hCend hsupp)
    (actualEndRealTimeTest_hasCompactSupport S.bundle nu z₀ (if side then 1 else -1)
      side anchor a C hC hCend hsupp)
    u w chi chiTime hchi hchiTime hcchi (if side then 1 else -1)
  refine ⟨h.1,h.2.congr ?_⟩
  exact ae_of_all _ (fun p => by
    dsimp only
    rw [actualEndRealTimeTest_atPositive S.bundle nu z₀ (if side then 1 else -1) side a p])

include hchi hchiTime hcchi in
/-- The original maximal graph supplies the SAME full weak source on
the genuine product tail, with the actual physical test and fixed original
orientation. No H1 or self-adjointness admission occurs. -/
theorem actualMaximalGraph_physicalTranspose_integral
    (huw : (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) z₀
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    (∫ p : NativeEndProduct K side,
      inner ℝ (actualConeProductField _ u chi (p.1,p.2.val))
        (actualPhysicalEndTestTranspose S hS z₀ side anchor a ha C hC hCend hsupp p)
      ∂nativeProductEndTailMeasure K (nu : ℝ) side) =
    ∫ p : NativeEndProduct K side,
      inner ℝ (actualConeProductSource _ u w chi chiTime (if side then 1 else -1) (p.1,p.2.val))
        (actualEndSignedTestReadout S.bundle nu z₀ (if side then 1 else -1) side a p)
      ∂nativeProductEndTailMeasure K (nu : ℝ) side := by
  have h := actualMaximalGraph_positiveTailIntegral hS.metric.1 side z₀
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    (actualEndRealTimeTest S.bundle nu z₀ (if side then 1 else -1) side a)
    (actualEndRealTimeTest_contMDiff S.bundle nu z₀ S.adjoint S.metricData hS.metric
      (if side then 1 else -1) side anchor a ha C hC hCend hsupp)
    (actualEndRealTimeTest_hasCompactSupport S.bundle nu z₀ (if side then 1 else -1)
      side anchor a C hC hCend hsupp)
    u w huw chi chiTime hchi hchiTime hcchi hs (if side then 1 else -1)
  refine h.trans (integral_congr_ae ?_)
  exact ae_of_all _ (fun p => by
    dsimp only
    rw [actualEndRealTimeTest_atPositive S.bundle nu z₀ (if side then 1 else -1) side a p])

#print axioms actualPhysicalEndTestTranspose_eq_rows
#print axioms actualPhysicalEndTestTranspose_pairings_integrable
#print axioms actualMaximalGraph_physicalTranspose_integral
end KnotHolonomy.ContractRevision20261029.ActualPhysicalEndTranspose
end
