import OriginalOutgoingJointMap
import NativeSmoothParameterVelocity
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x)
    (n : ℕ) (hn : 0<n) (q : ℝ → CapSmoothFullDomain x d p) (b : E2 × ℝ → E2) (R : ℝ)
    (tube : ∀ u : outgoingParameterTube R, (q u.val.2).2.val+b u.val ∈
      Metric.ball (0:E2) (capLocalNativeRadius x d))
def outgoingJointCurve (w : Metric.ball (0:E2) R) (t : ℝ) : CapFilledCarrier x d n :=
  capFullChartMap x d n p (outgoingJointNative x d p q b R tube ⟨(w.val,t),w.property⟩)

theorem outgoingJointCurve_velocityContinuous (hR : 0<R)
    (hq : ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 q)
    (hb : ContMDiff 𝓘(ℝ,E2 × ℝ) 𝓘(ℝ,E2) 1 b) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : Metric.ball (0:E2) R × ℝ=>
      ambientVelocity (𝓡∂ 4) (outgoingJointCurve x d p n q b R tube z.1) z.2) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨f,hf,heq⟩ := outgoingJointPhysical_extension x d p q b R tube n hn hR hq hb
  let c := fun (w : Metric.ball (0:E2) R) (t : ℝ)=>(w.val,t)
  have sc (w : Metric.ball (0:E2) R) : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2 × ℝ) 1 (c w) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have cc : Continuous (uncurry c) := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have cv : Continuous (fun z : Metric.ball (0:E2) R × ℝ=>
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2 × ℝ) (c z.1) z.2 1) := by
    have he (z : Metric.ball (0:E2) R × ℝ) :
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2 × ℝ) (c z.1) z.2 1 = ((0:E2),(1:ℝ)) := by
      rw [mfderiv_eq_fderiv]
      have hd : HasFDerivAt (fun t : ℝ=>(z.1.val,t)) ((0 : ℝ →L[ℝ] E2).prod (ContinuousLinearMap.id ℝ ℝ)) z.2 :=
        (hasFDerivAt_const z.1.val z.2).prodMk (hasFDerivAt_id z.2)
      rw [show fderiv ℝ (c z.1) z.2 = (0 : ℝ →L[ℝ] E2).prod (ContinuousLinearMap.id ℝ ℝ) from hd.fderiv]
      rfl
    simpa only [he] using (continuous_const : Continuous (fun _ : Metric.ball (0:E2) R × ℝ=>((0:E2),(1:ℝ))))
  have h := smoothParameterVelocity_continuous (𝓡∂ 4) f (outgoingParameterTube R) hf
    (outgoingParameterTube R).isOpen.uniqueMDiffOn c sc (fun w t=>w.property) cc cv
  have eq : (fun w t=>f (c w t))=outgoingJointCurve x d p n q b R tube := by
    funext w t
    exact heq ⟨(w.val,t),w.property⟩
  apply h.congr
  intro z
  rw [show (fun t=>f (c z.1 t))=outgoingJointCurve x d p n q b R tube z.1 from congrFun eq z.1]

theorem outgoingJointCurve_lengthContinuous (hR : 0<R)
    (hq : ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 q)
    (hb : ContMDiff 𝓘(ℝ,E2 × ℝ) 𝓘(ℝ,E2) 1 b)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    Continuous (fun w : Metric.ball (0:E2) R=>
      ∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (outgoingJointCurve x d p n q b R tube w) t) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro cg
  exact actualPhysicalLength_continuous (𝓡∂ 4) g cg _
    (outgoingJointCurve_velocityContinuous x d p n hn q b R tube hR hq hb)
#print axioms outgoingJointCurve_velocityContinuous
#print axioms outgoingJointCurve_lengthContinuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
