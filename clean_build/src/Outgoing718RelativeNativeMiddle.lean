import Outgoing718RelativeActualLeg
import Outgoing714FiniteActualJoin
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel
open SourceCapFilledTubeDiffeomorph SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x) (n : ℕ)
theorem outgoing718_native_middle_join_within (hn : 0<n) (N : ℕ)
    (q : Fin (N+1) → ℝ → CapSmoothFullDomain x d p) (R : ℝ)
    (tube : ∀ i,∀ u : outgoingParameterTube R,(q i u.val.2).2.val+u.val.1∈Metric.ball (0:E2) (capLocalNativeRadius x d))
    (hq : ∀ i,ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 (q i))
    (adj : ∀ i : Fin N,q i.castSucc 1=q i.succ 0)
    (w : Metric.ball (0:E2) R) (avoid : ∀ i,∀ t∈Icc (0:ℝ) 1,(q i t).2.val+w.val≠0)
    (U : Set (CapFilledCarrier x d n))
    (within : ∀ i,∀ t∈Icc (0:ℝ) 1,outgoingJointCurve x d p n (q i) Prod.fst R (tube i) w t∈U)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    let γ := fun i=>outgoingJointCurve x d p n (q i) Prod.fst R (tube i) w
    ambientPathLength (𝓡∂ 4) g (U∩outgoingLocalPuncturedDomain x d p n)
      (γ 0 0) (γ (Fin.last N) 1)
      (∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (γ i) t) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let γ := fun i=>outgoingJointCurve x d p n (q i) Prod.fst R (tube i) w
  have legs := fun i=>outgoing718JointCurve_actualLegWithin x d p n hn (q i) Prod.fst R (tube i)
    (hq i) contDiff_fst.contMDiff w (avoid i) U (within i) g
  have joined : ∀ i : Fin N,γ i.castSucc 1=γ i.succ 0 := by
    intro i
    apply congrArg (capFullChartMap x d n p)
    apply Prod.ext
    · exact congrArg (fun a=>a.1) (adj i)
    · apply Subtype.ext
      exact congrArg (fun a:CapSmoothFullDomain x d p=>a.2.val+w.val) (adj i)
  exact finite_actualLegs_join (𝓡∂ 4) g (U∩outgoingLocalPuncturedDomain x d p n) N
    (fun i=>γ i 0) (fun i=>γ i 1) _ legs joined
#print axioms outgoing718_native_middle_join_within
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
