import OriginalOutgoingNormalTransport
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

/-- Applies to all-real cutoff pieces once their normal values have a common compact envelope. -/
theorem originalOutgoing_allRealFamily_radius {J : Type*}
    (q : J → ℝ → CapSmoothFullDomain x d p)
    (K : Set E2) (hK : IsCompact K)
    (inside : K ⊆ Metric.ball (0:E2) (capLocalNativeRadius x d))
    (bounded : ∀ i t, (q i t).2.val∈K) :
    ∃ ε : ℝ, 0<ε ∧ ∀ w : E2, ‖w‖<ε → ∀ i t,
      (q i t).2.val+w∈Metric.ball (0:E2) (capLocalNativeRadius x d) := by
  obtain ⟨ε,he,hε⟩ := compactNormal_uniformTranslationRadius K hK id continuousOn_id
    (capLocalNativeRadius x d) (fun a ha=>by simpa only [id_eq,Metric.mem_ball,dist_zero_right] using inside ha)
  exact ⟨ε,he,fun w hw i t=>hε _ (bounded i t) w hw⟩

theorem outgoingNormalTransport_samePhysicalSpeed (n : ℕ) (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (q : ℝ → CapSmoothFullDomain x d p)
    (hq : ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 q) (w : E2)
    (hw : ∀ t, (q t).2.val+w ∈ Metric.ball (0:E2) (capLocalNativeRadius x d)) (t : ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    let α := outgoingNormalTransport x d p q w hw
    let f := (capFullChartMap x d n p : CapSmoothFullDomain x d p → CapFilledCarrier x d n)
    let v := mfderiv 𝓘(ℝ,ℝ) NativeCapProductModel α t 1
    Real.sqrt (g (f (α t)) (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (f∘α) t 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (f∘α) t 1)) =
      Real.sqrt (g (f (α t)) (mfderiv NativeCapProductModel (𝓡∂ 4) f (α t) v) (mfderiv NativeCapProductModel (𝓡∂ 4) f (α t) v)) := by
  exact originalOutgoingChart_physicalSpeed x d n hn p g _ t
    (outgoingNormalTransport_C1 x d p q hq w hw t)
#print axioms originalOutgoing_allRealFamily_radius
#print axioms outgoingNormalTransport_samePhysicalSpeed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
