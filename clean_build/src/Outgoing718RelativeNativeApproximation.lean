import Outgoing718RelativeEndpointReassembly
import OriginalOutgoingRelativeNativeBudget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel
open SourceCapFilledTubeDiffeomorph SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x) (n : ℕ)
theorem outgoing718_relative_native_endpoint_approximation (hn : 0<n) (N : ℕ)
    (q : Fin (N+1) → ℝ → CapSmoothFullDomain x d p)
    (hq : ∀ i,ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 (q i))
    (adj : ∀ i : Fin N,q i.castSucc 1=q i.succ 0)
    (a b : CapSmoothFullDomain x d p) (start : q 0 0=a) (stop : q (Fin.last N) 1=b)
    (ha : a.2.val≠0) (hb : b.2.val≠0)
    (K : Set (CapSmoothFullDomain x d p)) (hK : IsCompact K)
    (aK : a∈K) (bK : b∈K) (bounded : ∀ i t,q i t∈K)
    (U : Set (CapFilledCarrier x d n)) (hU : IsOpen U)
    (inside : ∀ z∈K,capFullChartMap x d n p z∈U)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (ε : ℝ) (he : 0<ε) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    ∃ L : ℝ,ambientPathLength (𝓡∂ 4) g (U∩outgoingLocalPuncturedDomain x d p n)
      (capFullChartMap x d n p a) (capFullChartMap x d n p b) L ∧
      L<(∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (capFullChartMap x d n p ∘ q i) t)+ε := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro cg
  obtain ⟨R,hR,T,A,B,w,budget,av,aa,bb,vu,va,vb⟩ := originalOutgoingRelativeNativeBudget x d p n hn
    (N+1) q hq a b ha hb K hK aK bK bounded U hU inside g ε he cg
  have leg := outgoing718_native_endpoint_reassembly_within x d p n hn N q a b Real.smoothTransition
    Real.smoothTransition.contDiff (by simp) (by simp) R T A B hq adj start stop w
    (fun i t ht=>(originalOutgoingFullChart_puncture_iff x d n p
      (outgoingJointNative x d p (q i) Prod.fst R (T i) ⟨(w.val,t),w.property⟩)).mp (av i t ht))
    (fun t _=>(originalOutgoingFullChart_puncture_iff x d n p
      (outgoingJointNative x d p (fun _=>a) (fun z:E2×ℝ=>Real.smoothTransition z.2 • z.1) R A ⟨(w.val,t),w.property⟩)).mp (aa t))
    (fun t _=>(originalOutgoingFullChart_puncture_iff x d n p
      (outgoingJointNative x d p (fun _=>b) (fun z:E2×ℝ=>Real.smoothTransition z.2 • z.1) R B ⟨(w.val,t),w.property⟩)).mp (bb t)) U (fun i t _=>vu i t) (fun t _=>va t) (fun t _=>vb t) g
  refine ⟨_,leg,?_⟩
  simpa only [add_assoc,add_comm,add_left_comm] using budget
#print axioms outgoing718_relative_native_endpoint_approximation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
