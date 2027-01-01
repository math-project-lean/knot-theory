import OriginalOutgoingUniformNormalRadius
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel
open SourceCapFilledTubeDiffeomorph SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x)

def outgoingNormalTransport (q : ℝ → CapSmoothFullDomain x d p) (w : E2)
    (hw : ∀ t, (q t).2.val+w ∈ Metric.ball (0:E2) (capLocalNativeRadius x d)) :
    ℝ → CapSmoothFullDomain x d p := fun t=>((q t).1,⟨(q t).2.val+w,hw t⟩)

theorem outgoingNormalTransport_tangential (q : ℝ → CapSmoothFullDomain x d p) (w : E2)
    (hw : ∀ t, (q t).2.val+w ∈ Metric.ball (0:E2) (capLocalNativeRadius x d)) (t : ℝ) :
    (outgoingNormalTransport x d p q w hw t).1=(q t).1 := rfl

theorem outgoingNormalTransport_C1 (q : ℝ → CapSmoothFullDomain x d p)
    (hq : ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 q) (w : E2)
    (hw : ∀ t, (q t).2.val+w ∈ Metric.ball (0:E2) (capLocalNativeRadius x d)) :
    ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 (outgoingNormalTransport x d p q w hw) := by
  have hval : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) 1 (fun t => (q t).2.val+w) :=
    (contMDiff_subtype_val.comp hq.snd).add contMDiff_const
  apply hq.fst.prodMk
  intro t
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 (hval t)

theorem outgoingNormalTransport_puncture (n : ℕ) (q : ℝ → CapSmoothFullDomain x d p)
    (w : E2) (hw : ∀ t, (q t).2.val+w ∈ Metric.ball (0:E2) (capLocalNativeRadius x d)) (t : ℝ) :
    capFullChartMap x d n p (outgoingNormalTransport x d p q w hw t) ∉
      range (capBranchInclusion x d n) ↔ (q t).2.val+w≠0 :=
  originalOutgoingFullChart_puncture_iff x d n p _

theorem outgoingNormalTransport_physicalC1 (n : ℕ) (hn : 0<n)
    (q : ℝ → CapSmoothFullDomain x d p)
    (hq : ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 q) (w : E2)
    (hw : ∀ t, (q t).2.val+w ∈ Metric.ball (0:E2) (capLocalNativeRadius x d)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) 1
      (capFullChartMap x d n p ∘ outgoingNormalTransport x d p q w hw) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact ((capFullChartMap_smooth x d n hn p).of_le (by simp)).comp
    (outgoingNormalTransport_C1 x d p q hq w hw)
#print axioms outgoingNormalTransport_C1
#print axioms outgoingNormalTransport_physicalC1
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
