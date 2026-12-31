import Pro002Resume.OriginalEndRankOneFirstJet
import Pro002Resume.OriginalEndSmoothMap
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection

noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open scoped Topology Manifold ContDiff Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace Pro002Resume.OriginalEndSpatialSectionDerivative
universe u

/-- Exact original fixed-time spatial derivative of any smooth native
section in the same boundary Hilbert connection. This reuses the original
scalar-jet end theorem, without any native-return or frame premise. -/
theorem same_original_native_section_spatial_derivative_is_its_boundary_connection
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (side : Bool) (tm : ↥Completion.PositiveTime) (ht : 1 < tm.val)
    (σ : ASDAdjoint.Section S.bundle)
    (hσ : ASDAdjoint.SmoothSection S.bundle S.adjoint σ)
    (b : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) b) :
  let Kb := ASDGeometry.endKnot (K := K) side
  let B := KnotHolonomy.Family.KnotComplement.Complement Kb
  let q := actualEndSlice S.completion side tm
  let read := fun b : B => AdjointModelIdentification.modelIdentification.val
    (originalActualAdjointEndCoefficient S.bundle side (q b) (σ (q b)))
  let boundaryD := GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1
  AdjointModelIdentification.modelIdentification.val
    (originalActualAdjointEndCoefficient S.bundle side (q b)
      (S.nativeAdjoint.val σ (q b)
        (ASDGeometry.endVector S.completion side (b.val,tm)
          (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (v,0)))) =
    boundaryD read b v := by
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let Kb := ASDGeometry.endKnot (K := K) side
  let B := KnotHolonomy.Family.KnotComplement.Complement Kb
  let q := actualEndSlice S.completion side tm
  let read := fun x : B => AdjointModelIdentification.modelIdentification.val
    (originalActualAdjointEndCoefficient S.bundle side (q x) (σ (q x)))
  let boundaryD := GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1
  let T0 : ASDAdjoint.CovariantTensor S.bundle 0 :=
    fun p => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (σ p)
  have hT0 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T0 :=
    original_scalar_smooth_tensor_of_section S.bundle S.adjoint T0 hσ
  have hRow :=
    OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection.same_original_native_reference_spatial_scalar_jet_is_the_boundary_covariant_derivative
      S hGeom side tm ht T0 hT0
  let hp := Classical.choose hRow
  have hRow₁ := Classical.choose_spec hRow
  let sl := Classical.choose hRow₁
  have hRow₂ := Classical.choose_spec hRow₁
  have hValue : sl = read := by
    funext x
    exact hRow₂.1 x
  have hj := hRow₂.2 b (v,0) rfl
  have hJet := actual_scalar_first_jet_is_native_derivative S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint T0 (q b)
    ![ASDGeometry.endVector S.completion side (b.val,tm)
      (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (v,0)]
  change AdjointModelIdentification.modelIdentification.val
    (originalActualAdjointEndCoefficient S.bundle side (q b)
      (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val T0 1 (q b)
        ![ASDGeometry.endVector S.completion side (b.val,tm)
          (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (v,0)])) =
      boundaryD sl b (ASDGeometry.endSpatialVector S.completion side (b.val,tm)
        (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (v,0)) at hj
  rw [hJet] at hj
  rw [OriginalASDRegularSourcePRO002NativeEndSpatialTangent.same_original_end_spatial_tangent_is_the_actual_product_projection] at hj
  rw [hValue] at hj
  exact hj

end Pro002Resume.OriginalEndSpatialSectionDerivative
