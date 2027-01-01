import Outgoing714ActualNativeLeg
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
 theorem outgoing718JointCurve_actualLegWithin (hn : 0<n)
    (q : ℝ → CapSmoothFullDomain x d p) (b : E2×ℝ → E2) (R : ℝ)
    (tube : ∀ u : outgoingParameterTube R,(q u.val.2).2.val+b u.val∈Metric.ball (0:E2) (capLocalNativeRadius x d))
    (hq : ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 q)
    (hb : ContMDiff 𝓘(ℝ,E2×ℝ) 𝓘(ℝ,E2) 1 b) (w : Metric.ball (0:E2) R)
    (avoid : ∀ t∈Icc (0:ℝ) 1,(q t).2.val+b (w.val,t)≠0)
    (U : Set (CapFilledCarrier x d n))
    (within : ∀ t∈Icc (0:ℝ) 1,outgoingJointCurve x d p n q b R tube w t∈U)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ambientPathLength (𝓡∂ 4) g (U∩outgoingLocalPuncturedDomain x d p n)
      (outgoingJointCurve x d p n q b R tube w 0) (outgoingJointCurve x d p n q b R tube w 1)
      (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (outgoingJointCurve x d p n q b R tube w) t) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have sm := outgoingJointCurve_physicalC1 x d p n hn q b R tube hq hb w
  apply ambientPathLength.leg _ (fun t _=>sm t)
  intro t ht
  refine ⟨within t ht,⟨⟨outgoingJointNative x d p q b R tube ⟨(w.val,t),w.property⟩,rfl⟩,?_⟩⟩
  exact (originalOutgoingFullChart_puncture_iff x d n p _).mpr (avoid t ht)
#print axioms outgoing718JointCurve_actualLegWithin
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
