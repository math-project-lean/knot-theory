import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualMetricFrameNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeLocalFrame

noncomputable section
open Set Function Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open scoped Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualEndHodgeRows
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002ActualMetricFrameNorm
open OriginalASDRegularSourcePRO002HigherHodgeFrame
universe u

/-- In the same given end frame the actual Hodge star has the literal six
complementary rows and its actual nonzero orientation sign. Equating this
sign with the contract endTimeSign remains a separate seam-orientation step. -/
theorem same_actual_end_metric_frame_has_its_physical_signed_hodge_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (nu : ℝ)) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) (anchor : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let q := ASDGeometry.endPoint S.completion side p hp
    let frame := actualEndMetricFrame S side p hp anchor
    let sigma := if 0 < ASDGeometry.orientationForm S.completion q frame then (1 : ℝ) else -1
    (sigma = 1 ∨ sigma = -1) ∧
    ASDGeometry.orientationForm S.completion q frame ≠ 0 ∧
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) (l : Fin 6),
      ASDGeometry.hodgeAt S.completion S.metricData.metric q T
        ![frame (ASDGeometry.pairFirst l),frame (ASDGeometry.pairSecond l)] =
      sigma • T ![frame (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)),
        frame (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))] := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q frame sigma
  have hON := same_original_full_end_frame_is_orthonormal S hGeom hNu side p ht hp anchor
  obtain ⟨b,hb⟩ := actual_metric_frame_has_its_same_physical_orthonormal_basis
    S.metricData.metric q frame hON
  let e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q :=
    (b.repr.symm.toLinearEquiv.trans
      (PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric q)).toContinuousLinearEquiv
  have he (i : Fin 4) : e (EuclideanSpace.single i 1) = frame i := by
    change PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric q
      (b.repr.symm (EuclideanSpace.single i 1)) = frame i
    simpa using hb i
  have hEq : (fun i => e (EuclideanSpace.single i 1)) = frame := funext he
  refine ⟨?_,?_,?_⟩
  · dsimp [sigma]
    split <;> simp
  · simpa only [hEq] using same_physical_orientation_nonzero_in_any_axes S.completion q e
  · intro F _ _ T l
    have heON (i j : Fin 4) : S.metricData.metric.tensor q
        (e (EuclideanSpace.single i 1)) (e (EuclideanSpace.single j 1)) =
        if i = j then 1 else 0 := by
      rw [he,he]
      exact hON i j
    simpa only [he,hEq] using same_physical_hodge_in_any_orthonormal_axes
      S.completion S.metricData.metric q e T heON l

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualEndHodgeRows
