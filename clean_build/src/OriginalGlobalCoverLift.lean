import GlobalJoinedLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming716
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapComplement SourceActualIncomingUnknotCollar001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingOrdinaryCover001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingFiniteCover001
open SourceActualIncomingMetricRestriction001 SourceActualIncomingMetricDescent001

open Incoming715
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw d.disk n omega) (hn : 0<n)


open SourceSmoothMetricQuadratic

theorem actual_downstairs_quadratic_continuous (hS : S.GeometryConditions) :
    Continuous (fun z : TangentBundle (𝓡 4) incomingComplementOpen =>
      incomingDownstairsTensor x d S hn z.proj z.2 z.2) := by
  have h := (smoothMetricQuadratic_contMDiff (incomingDownstairsMetric x d S hS hn)).continuous
  exact h

/-- Arbitrary subset, arbitrary starting sheet, arbitrary finite joined physical path. -/
theorem original_downstairs_joined_lift (hS : S.GeometryConditions)
    (T : Set incomingComplementOpen) {b c : incomingComplementOpen} {l : ℝ}
    (path : ambientPathLength (𝓡 4) (incomingDownstairsTensor x d S hn) T b c l)
    (a : incomingComplementOpen) (ha : actualIncomingNativeCapProjection n a=b) :
    ∃ z, actualIncomingNativeCapProjection n z=c ∧
      ambientPathLength (𝓡 4) (incomingUpstairsTensor x d S hn)
        (actualIncomingNativeCapProjection n ⁻¹' T) a z l :=
  actual_downstairs_joined_lift x d S hn (actual_downstairs_quadratic_continuous x d S hn hS)
    T path a ha
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming716
