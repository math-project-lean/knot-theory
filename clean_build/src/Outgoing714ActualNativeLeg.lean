import OriginalOutgoingConnectorEndpoints
import Curve710FiniteLengthBudget
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel
open SourceCapFilledTubeDiffeomorph SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x) (n : ℕ)
def outgoingLocalPuncturedDomain : Set (CapFilledCarrier x d n) :=
  range (capFullChartMap x d n p) ∩ (range (capBranchInclusion x d n))ᶜ
theorem outgoingJointCurve_physicalC1 (hn : 0<n)
    (q : ℝ → CapSmoothFullDomain x d p) (b : E2×ℝ → E2) (R : ℝ)
    (tube : ∀ u : outgoingParameterTube R,(q u.val.2).2.val+b u.val∈Metric.ball (0:E2) (capLocalNativeRadius x d))
    (hq : ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 q)
    (hb : ContMDiff 𝓘(ℝ,E2×ℝ) 𝓘(ℝ,E2) 1 b) (w : Metric.ball (0:E2) R) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) 1 (outgoingJointCurve x d p n q b R tube w) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let c : ℝ → outgoingParameterTube R := fun t=>⟨(w.val,t),w.property⟩
  have hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2×ℝ) 1 c := by
    have val : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2×ℝ) 1 (fun t:ℝ=>(w.val,t)) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    intro t
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 (val t)
  exact (outgoingJointPhysical_C1 x d p q b R tube n hn hq hb).comp hc
 theorem outgoingJointCurve_actualLeg (hn : 0<n)
    (q : ℝ → CapSmoothFullDomain x d p) (b : E2×ℝ → E2) (R : ℝ)
    (tube : ∀ u : outgoingParameterTube R,(q u.val.2).2.val+b u.val∈Metric.ball (0:E2) (capLocalNativeRadius x d))
    (hq : ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 q)
    (hb : ContMDiff 𝓘(ℝ,E2×ℝ) 𝓘(ℝ,E2) 1 b) (w : Metric.ball (0:E2) R)
    (avoid : ∀ t∈Icc (0:ℝ) 1,(q t).2.val+b (w.val,t)≠0)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ambientPathLength (𝓡∂ 4) g (outgoingLocalPuncturedDomain x d p n)
      (outgoingJointCurve x d p n q b R tube w 0) (outgoingJointCurve x d p n q b R tube w 1)
      (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (outgoingJointCurve x d p n q b R tube w) t) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have sm := outgoingJointCurve_physicalC1 x d p n hn q b R tube hq hb w
  apply ambientPathLength.leg _ (fun t _=>sm t)
  intro t ht
  refine ⟨⟨outgoingJointNative x d p q b R tube ⟨(w.val,t),w.property⟩,rfl⟩,?_⟩
  exact (originalOutgoingFullChart_puncture_iff x d n p _).mpr (avoid t ht)
#print axioms outgoingJointCurve_physicalC1
#print axioms outgoingJointCurve_actualLeg
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
