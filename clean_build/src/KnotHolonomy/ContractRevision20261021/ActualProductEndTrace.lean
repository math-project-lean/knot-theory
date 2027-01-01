import KnotHolonomy.ContractRevision20261020.NativeMetricTraceBasis
import KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
import KnotHolonomy.ContractRevision20261020.NativeOriginalScalarTraceExpression

/-!
The SAME physical metric trace and ordinary negative codifferential in the
SAME actual product-end orthonormal frame. This is pointwise physical tensor
algebra. It neither transports an old Lp carrier nor supplies the missing
time/three-dimensional divergence connection identity or a Fredholm theorem.
DRAFT until source compilation and fresh all-owned audit.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualProductEndTrace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeProductEndTangentBasis NativeMetricTraceBasis NativeMetricCoordinates
open NativeCovariantCalculus NativeTensorTraceLast NativeWeakCurvatureConstruction
open NativeOriginalScalarTraceExpression

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (z₀ : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
  (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
  (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
  (ht : 1 < p.2.val)

include hD ht in
/-- The inverse-Gram contraction in the original actual metric frame becomes
the diagonal sum in the SAME genuine time-plus-native-spatial end frame. -/
theorem actualMetricTrace_productEndFrame
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)) W) :
    letI := G.ambientCharts; letI := G.ambientManifold
    (∑ i : Fin 4,
      T ![metricFrame D.metric (ASDGeometry.endPoint G side p hp) i,
        metricFrame D.metric (ASDGeometry.endPoint G side p hp) i]) =
      ∑ i : Fin 4,
        T ![actualProductEndFrame G nu z₀ side p hp i,
          actualProductEndFrame G nu z₀ side p hp i] := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have he := actualTwoTensor_metricFrame_trace_in_basis D.metric
    (ASDGeometry.endPoint G side p hp)
    (actualProductEndTangentBasis G nu z₀ side p hp D hD ht) T
  rw [actualProductEndTangentBasis_gram, inv_one] at he
  simpa [actualProductEndTangentBasis_apply, Matrix.one_apply] using he

universe u
variable {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)

/-- Literal ordinary negative-codifferential action in the same end frame.
The background a and smooth physical variation b are unchanged. No new
operator, replacement connection, or regularity of a is introduced. -/
theorem actualNegativeCodifferential_productEndFrame
    (hS : S.GeometryConditions)
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      SmoothTensor ASDAdjoint.AdjointModel b)
    (z₀ : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (s : S.bundle.Fiber (ASDGeometry.endPoint S.completion side p hp)) :
    ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint a b (ASDGeometry.endPoint S.completion side p hp) s =
      ∑ i : Fin 4,
        ASDLinearization.covariantAction S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint a b (ASDGeometry.endPoint S.completion side p hp)
            (actualProductEndFrame S.completion nu z₀ side p hp i)
            (actualProductEndFrame S.completion nu z₀ side p hp i) s := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let q := ASDGeometry.endPoint S.completion side p hp
  have he := originalReferenceBracketTrace_represents S a b hb q s
  rw [nativeTensorTraceLast_zero] at he
  simp only [actualMetricTraceTensor, ContinuousMultilinearMap.constOfIsEmpty_apply,
    actualTwoTensor_trace_eq_metricFrame] at he
  rw [actualMetricTrace_productEndFrame S.completion nu z₀ side p hp
    S.metricData hS.metric ht] at he
  simp only [nativeAdjointToEnd_sum_apply] at he
  calc
    _ = ∑ i : Fin 4, ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
        (originalReferenceBracketFirstTensor S a b hb q
          ![actualProductEndFrame S.completion nu z₀ side p hp i,
            actualProductEndFrame S.completion nu z₀ side p hp i]) s := he.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact originalReferenceBracketFirstTensor_represents S a b hb q
        (actualProductEndFrame S.completion nu z₀ side p hp i)
        (actualProductEndFrame S.completion nu z₀ side p hp i) s

#print axioms actualMetricTrace_productEndFrame
#print axioms actualNegativeCodifferential_productEndFrame

end KnotHolonomy.ContractRevision20261021.ActualProductEndTrace
