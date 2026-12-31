import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 1086--1227; declarations and proofs below are unchanged. -/
noncomputable section
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Pro002V004.OriginalEndActualTimeCoefficientTransport
universe u

/-- The actual time translation carries every vector of the same original
time/cone metric frame to the corresponding vector. This is the preserved
native differential theorem applied to the literal frame, including its
unchanged boundary anchor. -/
theorem same_actual_time_map_transports_the_original_end_metric_frame
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (side : Bool) (a : ℝ) (ha : 0 ≤ a) (F : P → P) (U : Set P),
      IsOpen U → (∀ q ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ F q) →
      (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint G side z hz ∈ U →
        F (ASDGeometry.endPoint G side z hz) =
          ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha)) →
    ∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉
        Set.range (Completion.surfaceMap disk)),
      ASDGeometry.endPoint G side z hz ∈ U → ∀ (anchor : Circle) (i : Fin 4),
        mfderiv (𝓡 4) (𝓡 4) F (ASDGeometry.endPoint G side z hz)
          (actualEndMetricFrame S side z hz anchor i) =
        actualEndMetricFrame S side (originalCylinderTimeShift a ha z)
          (original_actual_end_time_shift_preserves_complement G side z hz a ha) anchor i := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side a ha F U hOpen hSmooth hTime z hz hU anchor i
  let zs := originalCylinderTimeShift a ha z
  let hzs := original_actual_end_time_shift_preserves_complement G side z hz a ha
  have hBoundary : ASDGeometry.endBoundaryPoint G side zs hzs =
      ASDGeometry.endBoundaryPoint G side z hz := by
    apply Subtype.ext
    rfl
  refine Fin.cases ?_ (fun j => ?_) i
  · change mfderiv (𝓡 4) (𝓡 4) F (ASDGeometry.endPoint G side z hz)
        (ASDGeometry.endVector G side z hz (0,1)) =
      ASDGeometry.endVector G side zs hzs (0,1)
    exact original_actual_native_end_translation_differential
      G side a ha F U hOpen hSmooth hTime z hz hU (0,1)
  · change mfderiv (𝓡 4) (𝓡 4) F (ASDGeometry.endPoint G side z hz)
        (ASDGeometry.endVector G side z hz
          (SphereIntegration.patchedConeFrame (ASDGeometry.endKnot (K := K) side)
            (nu : ℝ) anchor (ASDGeometry.endBoundaryPoint G side z hz) j,0)) =
      ASDGeometry.endVector G side zs hzs
        (SphereIntegration.patchedConeFrame (ASDGeometry.endKnot (K := K) side)
          (nu : ℝ) anchor (ASDGeometry.endBoundaryPoint G side zs hzs) j,0)
    rw [hBoundary]
    exact original_actual_native_end_translation_differential
      G side a ha F U hOpen hSmooth hTime z hz hU _

/-- Every actual tensor coefficient is unchanged by the original time
pullback when read in the same anchored end frames. This keeps the full
coefficient vector, before any norm or principal contraction is taken. -/
theorem same_actual_time_tensor_pullback_keeps_every_original_end_coefficient
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (side : Bool) (a : ℝ) (ha : 0 ≤ a) (F : P → P) (U : Set P),
      IsOpen U → (∀ q ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ F q) →
      (∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint G side z hz ∈ U →
        F (ASDGeometry.endPoint G side z hz) =
          ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha)) →
    ∀ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉
        Set.range (Completion.surfaceMap disk)),
      ASDGeometry.endPoint G side z hz ∈ U → ∀ (anchor : Circle) (p : ℕ)
        (T : ASDAdjoint.CovariantTensor S.bundle p) (alpha : Fin p → Fin 4),
        let q := ASDGeometry.endPoint G side z hz
        let zs := originalCylinderTimeShift a ha z
        let hzs := original_actual_end_time_shift_preserves_complement G side z hz a ha
        let qs := ASDGeometry.endPoint G side zs hzs
        originalActualAdjointEndCoefficient S.bundle side q
          (originalActualAdjointTensorPullback S.bundle S.adjoint side F (p := p) T q
            (fun j => actualEndMetricFrame S side z hz anchor (alpha j))) =
        originalActualAdjointEndCoefficient S.bundle side qs
          (T qs (fun j => actualEndMetricFrame S side zs hzs anchor (alpha j))) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro side a ha F U hOpen hSmooth hTime z hz hU anchor p T alpha q zs hzs qs
  have hCoeff := original_actual_adjoint_tensor_pullback_end_coefficient
    S.bundle S.adjoint side F (p := p) T z hz
      (fun j => actualEndMetricFrame S side z hz anchor (alpha j))
  have hDirections :
      (fun j => mfderiv (𝓡 4) (𝓡 4) F q
        (actualEndMetricFrame S side z hz anchor (alpha j))) =
      fun j => actualEndMetricFrame S side zs hzs anchor (alpha j) := by
    funext j
    exact same_actual_time_map_transports_the_original_end_metric_frame
      S side a ha F U hOpen hSmooth hTime z hz hU anchor (alpha j)
  change originalActualAdjointEndCoefficient S.bundle side q
      (originalActualAdjointTensorPullback S.bundle S.adjoint side F (p := p) T q
        (fun j => actualEndMetricFrame S side z hz anchor (alpha j))) =
    originalActualAdjointEndCoefficient S.bundle side (F q)
      (T (F q) (fun j => mfderiv (𝓡 4) (𝓡 4) F q
        (actualEndMetricFrame S side z hz anchor (alpha j)))) at hCoeff
  rw [hDirections] at hCoeff
  have hF : F q = qs := hTime z hz hU
  rw [hF] at hCoeff
  exact hCoeff

end Pro002V004.OriginalEndActualTimeCoefficientTransport
end

