import Outgoing756SameR013Sensor
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricDeck001

open KnotHolonomy.ContractRevision20261109
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapFilledCompact SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod

open SourceCapPuncturedProjection SourceActualCapEvenlyCovered SourceActualCapCyclicCover
open SourceActualCapProjectionMetric001 SourceActualCapOrdinaryMetric001 SourceActualTwoCapComplement

theorem outgoing760_downstairs_smoothAt (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) (F : CapFilledCarrier x d n → ℝ) (f : ClosedBall4 → ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ (_sF : ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ F)
      (_pull : ∀ q,f (capBranchedProjection x d n q)=F q)
      (q : CapCyclicComplementCover x d n),
      ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ f (capBranchedProjection x d n (capCoverInclusion x d n q)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro sF pull q
  let a := capCoverInclusion x d n q
  let e := capProjectionLocalDiffeomorph x d n hn q
  have hs : a∈e.source := by
    rw [capProjectionLocalDiffeomorph_source]
    exact capFilledCoverChart_mem_source x d n q
  have he : e a=capBranchedProjection x d n a :=
    capProjectionLocalDiffeomorph_value x d n hn q a (by rwa [capProjectionLocalDiffeomorph_source] at hs)
  have ht : capBranchedProjection x d n a∈e.target := he ▸ e.map_source hs
  have sinv := (e.contMDiffOn_invFun _ ht).contMDiffAt (e.open_target.mem_nhds ht)
  have eqc : f =ᶠ[𝓝 (capBranchedProjection x d n a)] F ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    have hh := e.map_target hz
    have proj := capProjectionLocalDiffeomorph_value x d n hn q (e.symm z)
      (by rwa [capProjectionLocalDiffeomorph_source] at hh)
    change f z=F (e.symm z)
    calc
      f z = f (e (e.symm z)) := congrArg f (e.right_inv hz).symm
      _ = f (capBranchedProjection x d n (e.symm z)) := congrArg f proj
      _ = F (e.symm z) := pull _
  exact ((sF _).comp _ sinv).congr_of_eventuallyEq eqc
#print axioms outgoing760_downstairs_smoothAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
