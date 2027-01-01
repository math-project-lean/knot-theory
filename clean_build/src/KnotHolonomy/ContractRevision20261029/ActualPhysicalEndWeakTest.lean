import KnotHolonomy.ContractRevision20261029.ActualEndTestTimeDerivative

set_option maxHeartbeats 8000000

/-! Actual physical compact tests in the original maximal Hessian equation.
The smooth scalar/electric operator rows, literal native Hessian and real
positive-time derivative are identified before the weak equation is used.
The nonzero maximal source and actual orientation sign are retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace LinearPMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalEndWeakTest
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeWeakCurvatureConstruction NativeFredholm
open NativeReferenceCurvatureFromSolution
open NativeProductEndSmoothOneForm NativeProductEndInverse NativeProductEndTangentBasis
open NativeProductEndAdjointFrame NativeEndTranslation NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
open KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
open ActualProductEndSignedHessian ActualEndSmoothTestReadout ActualEndCompactTestExtension
open ActualEndNativeTestCore ActualEndTestTimeDerivative

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) (nu : ℕ) (z₀ : Circle)
  (D : ASDGeometry.MetricData G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- The original physical scalar trace and twice electric selfdual Cartan
rows, with the required actual scalar orientation normalization. -/
def actualEndPhysicalSmoothRows (side : Bool) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) ×
      Completion.PositiveTime) : RealForm := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint G side p
  let r0 := ∑ i : Fin 4,
    actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q
      ![metricFrame D.metric q i,metricFrame D.metric q i]
  let v := actualProductEndTargetCoordinates G nu z₀ side (p.1.val,p.2) hp E r0
    (ASDClosedGraph.selfDualPart E D.metric (nativeCartanForm E J Aref Dref a ha) q)
  let sigma := actualProductEndOrientationSign G nu z₀ side (p.1.val,p.2) hp
  exact WithLp.toLp 2 (Fin.cases (sigma • v 0) (fun i => v i.succ))

variable (hD : ASDGeometry.MetricConditions G nu D)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA in
/-- Full smooth-core dictionary for a genuine actual compact test. The
constant c is used only on a test patch where it equals the actual sign;
local constancy of that sign is already derived from original geometry. -/
theorem actualEndPhysicalSmoothRows_eq_time_hessian (c : ℝ) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement G)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen G side)
    (hsupp : ∀ q, q ∉ C → a q = 0) (t : Completion.PositiveTime) (ht : 1 < t.val)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (hc : c = actualProductEndOrientationSign G nu z₀ side (x.val,t)
      ((nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property)) :
    actualEndPhysicalSmoothRows E J nu z₀ D Aref Dref side a ha (x,t) =
      actualProductTestTimeDerivative (ASDGeometry.endKnot (K := K) side)
        (actualEndRealTimeTest E nu z₀ c side a) (x,t.val) +
      c • nativeCompactCoreHessianCoordinateMap (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hD.1) z₀ (B side).val (B side).property.1 (B side).property.2
        (actualEndPhysicalTestCore E J nu z₀ D hD c side anchor a ha C hC hCend hsupp t.val) x := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have he := actualEndPhysicalTestCore_same_slice E J nu z₀ D hD
    c side anchor a ha C hC hCend hsupp t
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hs := actualProductEndFirstJet_signed_hessian_scalar E J nu D hD Aref Dref B hA
      z₀ side anchor a ha t ht x
    dsimp only at hs
    change _ = actualProductTestTimeDerivative (ASDGeometry.endKnot (K := K) side)
      (actualEndRealTimeTest E nu z₀ c side a) (x,t.val) 0 + c • _
    rw [actualEndTestTimeDerivative_scalar E J nu z₀ D hD c side anchor a ha C hC hCend hsupp t x,
      nativeCompactCoreHessianCoordinateMap_apply,he]
    rw [hc]
    exact hs
  · have hs := actualProductEndCartan_signed_hessian_row E J nu D hD Aref Dref B hA
      z₀ side anchor a ha t ht x j
    dsimp only at hs
    change _ = actualProductTestTimeDerivative (ASDGeometry.endKnot (K := K) side)
      (actualEndRealTimeTest E nu z₀ c side a) (x,t.val) j.succ + c • _
    rw [actualEndTestTimeDerivative_spatial E J nu z₀ D hD c side anchor a ha C hC hCend hsupp t x j,
      nativeCompactCoreHessianCoordinateMap_apply,he]
    rw [hc]
    fin_cases j <;> exact hs

/-- Every SAME physical compact test supplies an actual original maximal
weak test. Neither an H1 assumption nor zero source is imposed on u or w. -/
theorem actualMaximalGraph_physicalEndTest (c : ℝ) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement G)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen G side)
    (hsupp : ∀ q, q ∉ C → a q = 0)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (huw : (u,w) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hD.1) z₀ (B side).val (B side).property.1 (B side).property.2)†.graph)
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hchiCompact : HasCompactSupport chi) :
    (∫ t : ℝ,
      -(chi t * ∫ x, inner ℝ (u x)
        (actualProductTestTimeDerivative (ASDGeometry.endKnot (K := K) side)
          (actualEndRealTimeTest E nu z₀ c side a) (x,t))
          ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) +
      (c * chi t) * ∫ x, inner ℝ (u x)
        (nativeCompactCoreHessianCoordinateMap (ASDGeometry.endKnot (K := K) side)
          (Nat.cast_pos.mpr hD.1) z₀ (B side).val (B side).property.1 (B side).property.2
          (actualEndPhysicalTestCore E J nu z₀ D hD c side anchor a ha C hC hCend hsupp t) x)
          ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) =
      ∫ t : ℝ,
        chiTime t * (∫ x, inner ℝ (u x) (actualEndRealTimeTest E nu z₀ c side a (x,t))
          ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) +
        (c * chi t) * (∫ x, inner ℝ (w x) (actualEndRealTimeTest E nu z₀ c side a (x,t))
          ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) := by
  exact actualMaximalGraph_compactProductTest (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hD.1) z₀ (B side).val (B side).property.1 (B side).property.2 u w huw
    (actualEndRealTimeTest E nu z₀ c side a)
    (actualEndRealTimeTest_contMDiff E nu z₀ J D hD c side anchor a ha C hC hCend hsupp)
    (actualEndRealTimeTest_hasCompactSupport E nu z₀ c side anchor a C hC hCend hsupp)
    chi chiTime hchi hchiTime hchiCompact c

#print axioms actualEndPhysicalSmoothRows_eq_time_hessian
#print axioms actualMaximalGraph_physicalEndTest
end KnotHolonomy.ContractRevision20261029.ActualPhysicalEndWeakTest
end
