import OriginalOutgoing725NativeTwoSided
import OriginalOutgoingRelativeFamilyTube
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

theorem originalOutgoing725RelativeNativeTwoSided
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x) (n : ℕ) (hn : 0<n)
    (m : ℕ) (q : Fin m → ℝ → CapSmoothFullDomain x d p)
    (hq : ∀ i,ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 (q i))
    (a b : CapSmoothFullDomain x d p) (ha : a.2.val≠0) (hb : b.2.val≠0)
    (K : Set (CapSmoothFullDomain x d p)) (hK : IsCompact K)
    (aK : a∈K) (bK : b∈K) (qK : ∀ i t,q i t∈K)
    (U : Set (CapFilledCarrier x d n)) (hU : IsOpen U)
    (inside : ∀ z∈K,capFullChartMap x d n p z∈U)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (eps : ℝ) (he : 0<eps) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    ∃ R : ℝ, ∃ hR : 0<R,
    ∃ T : ∀ i,∀ u : outgoingParameterTube R, (q i u.val.2).2.val+u.val.1 ∈ Metric.ball (0:E2) (capLocalNativeRadius x d),
    ∃ A : ∀ u : outgoingParameterTube R, a.2.val+Real.smoothTransition u.val.2 • u.val.1 ∈ Metric.ball (0:E2) (capLocalNativeRadius x d),
    ∃ B : ∀ u : outgoingParameterTube R, b.2.val+Real.smoothTransition u.val.2 • u.val.1 ∈ Metric.ball (0:E2) (capLocalNativeRadius x d),
    let L := fun γ : ℝ→CapFilledCarrier x d n=>∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g γ t
    let qa := outgoingJointCurve x d p n (fun _=>a) (fun z : E2 × ℝ=>Real.smoothTransition z.2 • z.1) R A
    let qb := outgoingJointCurve x d p n (fun _=>b) (fun z : E2 × ℝ=>Real.smoothTransition z.2 • z.1) R B
    let qs := fun i=>outgoingJointCurve x d p n (q i) Prod.fst R (T i)
    ∃ w : Metric.ball (0:E2) R,
      |L (qa w)+L (qb w)+∑ i,L (qs i w) - (∑ i,L (capFullChartMap x d n p ∘ q i))|<eps ∧
      (∀ i,∀ t∈Icc (0:ℝ) 1,qs i w t∉range (capBranchInclusion x d n)) ∧
      (∀ t : ℝ,qa w t∉range (capBranchInclusion x d n)) ∧
      (∀ t : ℝ,qb w t∉range (capBranchInclusion x d n)) ∧
      (∀ i t,qs i w t∈U) ∧ (∀ t,qa w t∈U) ∧ (∀ t,qb w t∈U) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro cg
  obtain ⟨R,hR,near⟩ := originalOutgoingRelativeFamilyTube x d p n hn q a b K hK aK bK qK U hU inside
  have un (u : outgoingParameterTube R) : ‖u.val.1‖<R := by
    have h : u.val.1∈Metric.ball (0:E2) R := u.property
    simpa only [Metric.mem_ball,dist_zero_right] using h
  let T := fun i (u : outgoingParameterTube R)=>((near u.val.1 (un u)).1 i u.val.2).1
  let A := fun u : outgoingParameterTube R=>((near u.val.1 (un u)).2.1 u.val.2).1
  let B := fun u : outgoingParameterTube R=>((near u.val.1 (un u)).2.2 u.val.2).1
  refine ⟨R,hR,T,A,B,?_⟩
  dsimp only
  obtain ⟨w,bd,av,aa,ab⟩ := originalOutgoing725NativeFamilyTwoSided x d p n hn m q hq a b ha hb R hR T A B g eps he cg
  have hw : ‖w.val‖<R := by simpa only [Metric.mem_ball,dist_zero_right] using w.property
  refine ⟨w,bd,av,aa,ab,?_,?_,?_⟩
  · intro i t
    exact ((near w.val hw).1 i t).2 (T i ⟨(w.val,t),w.property⟩)
  · intro t
    exact ((near w.val hw).2.1 t).2 (A ⟨(w.val,t),w.property⟩)
  · intro t
    exact ((near w.val hw).2.2 t).2 (B ⟨(w.val,t),w.property⟩)
#print axioms originalOutgoing725RelativeNativeTwoSided
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
