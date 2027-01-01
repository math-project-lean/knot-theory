import OriginalOutgoingNativeLength
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel
open SourceCapFilledTubeDiffeomorph SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x) (n : ℕ) (hn : 0<n)

theorem outgoingNativeOffset_length_tendsto
    (q : ℝ → CapSmoothFullDomain x d p) (hq : ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 q)
    (b : E2 × ℝ → E2) (hb : ContMDiff 𝓘(ℝ,E2 × ℝ) 𝓘(ℝ,E2) 1 b)
    (bzero : ∀ t, b (0,t)=0) (R : ℝ) (hR : 0<R)
    (tube : ∀ u : outgoingParameterTube R, (q u.val.2).2.val+b u.val ∈
      Metric.ball (0:E2) (capLocalNativeRadius x d))
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    Tendsto (fun w : Metric.ball (0:E2) R=>
      ∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (outgoingJointCurve x d p n q b R tube w) t)
      (𝓝 (⟨0,Metric.mem_ball_self hR⟩ : Metric.ball (0:E2) R))
      (𝓝 (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (capFullChartMap x d n p ∘ q) t)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro cg
  have h := (outgoingJointCurve_lengthContinuous x d p n hn q b R tube hR hq hb g cg).continuousAt
    (x:=(⟨0,Metric.mem_ball_self hR⟩ : Metric.ball (0:E2) R))
  have eq : outgoingJointCurve x d p n q b R tube ⟨0,Metric.mem_ball_self hR⟩ = capFullChartMap x d n p ∘ q := by
    funext t
    simp only [outgoingJointCurve,outgoingJointNative,bzero,add_zero]
    rfl
  exact eq ▸ h

theorem outgoingNativeTranslation_length_tendsto
    (q : ℝ → CapSmoothFullDomain x d p) (hq : ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 q)
    (R : ℝ) (hR : 0<R)
    (tube : ∀ u : outgoingParameterTube R, (q u.val.2).2.val+u.val.1 ∈
      Metric.ball (0:E2) (capLocalNativeRadius x d))
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    Tendsto (fun w : Metric.ball (0:E2) R=>
      ∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (outgoingJointCurve x d p n q Prod.fst R tube w) t)
      (𝓝 (⟨0,Metric.mem_ball_self hR⟩ : Metric.ball (0:E2) R))
      (𝓝 (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (capFullChartMap x d n p ∘ q) t)) :=
  outgoingNativeOffset_length_tendsto x d p n hn q hq Prod.fst contDiff_fst.contMDiff (fun _=>rfl) R hR tube g

theorem outgoingNativeConnector_length_tendsto_zero
    (a : CapSmoothFullDomain x d p) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (R : ℝ) (hR : 0<R)
    (tube : ∀ u : outgoingParameterTube R, a.2.val+χ u.val.2 • u.val.1 ∈
      Metric.ball (0:E2) (capLocalNativeRadius x d))
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    Tendsto (fun w : Metric.ball (0:E2) R=>
      ∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g
        (outgoingJointCurve x d p n (fun _=>a) (fun z : E2 × ℝ=>χ z.2 • z.1) R tube w) t)
      (𝓝 (⟨0,Metric.mem_ball_self hR⟩ : Metric.ball (0:E2) R)) (𝓝 (0:ℝ)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro cg
  have hb : ContMDiff 𝓘(ℝ,E2 × ℝ) 𝓘(ℝ,E2) 1 (fun z : E2 × ℝ=>χ z.2 • z.1) :=
    ((hχ.comp contDiff_snd).smul contDiff_fst).contMDiff
  have h := outgoingNativeOffset_length_tendsto x d p n hn (fun _=>a) contMDiff_const
    (fun z : E2 × ℝ=>χ z.2 • z.1) hb (fun t=>smul_zero _) R hR tube g cg
  simpa only [Function.comp_def,actualConstantPhysicalLength_zero] using h
#print axioms outgoingNativeTranslation_length_tendsto
#print axioms outgoingNativeConnector_length_tendsto_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
