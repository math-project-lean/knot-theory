import OriginalOutgoingNativeCostLimits
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x) (n : ℕ)

theorem outgoingNativeConnector_start
    (a : CapSmoothFullDomain x d p) (χ : ℝ→ℝ) (hχ : χ 0=0) (R : ℝ)
    (tube : ∀ u : outgoingParameterTube R, a.2.val+χ u.val.2 • u.val.1 ∈
      Metric.ball (0:E2) (capLocalNativeRadius x d)) (w : Metric.ball (0:E2) R) :
    outgoingJointCurve x d p n (fun _=>a) (fun z : E2 × ℝ=>χ z.2 • z.1) R tube w 0 =
      capFullChartMap x d n p a := by
  simp only [outgoingJointCurve,outgoingJointNative,hχ,zero_smul,add_zero]

theorem outgoingNativeConnector_end
    (a : CapSmoothFullDomain x d p) (χ : ℝ→ℝ) (hχ : χ 1=1) (R : ℝ)
    (tube : ∀ u : outgoingParameterTube R, a.2.val+χ u.val.2 • u.val.1 ∈
      Metric.ball (0:E2) (capLocalNativeRadius x d)) (w : Metric.ball (0:E2) R)
    (hw : a.2.val+w.val∈Metric.ball (0:E2) (capLocalNativeRadius x d)) :
    outgoingJointCurve x d p n (fun _=>a) (fun z : E2 × ℝ=>χ z.2 • z.1) R tube w 1 =
      capFullChartMap x d n p (a.1,⟨a.2.val+w.val,hw⟩) := by
  simp only [outgoingJointCurve,outgoingJointNative,hχ,one_smul]

theorem outgoingNativeTranslation_readback
    (q : ℝ → CapSmoothFullDomain x d p) (R : ℝ)
    (tube : ∀ u : outgoingParameterTube R, (q u.val.2).2.val+u.val.1 ∈
      Metric.ball (0:E2) (capLocalNativeRadius x d)) (w : Metric.ball (0:E2) R) :
    outgoingJointCurve x d p n q Prod.fst R tube w =
      capFullChartMap x d n p ∘ outgoingNormalTransport x d p q w.val
        (fun t=>tube ⟨(w.val,t),w.property⟩) := rfl
#print axioms outgoingNativeConnector_start
#print axioms outgoingNativeConnector_end
#print axioms outgoingNativeTranslation_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
