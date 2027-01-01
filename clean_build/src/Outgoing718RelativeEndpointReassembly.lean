import Outgoing718RelativeNativeMiddle
import FullCapIntrinsicMetricLaws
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
theorem outgoing718_native_endpoint_reassembly_within (hn : 0<n) (N : ℕ)
    (q : Fin (N+1) → ℝ → CapSmoothFullDomain x d p) (a b : CapSmoothFullDomain x d p)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hχ0 : χ 0=0) (hχ1 : χ 1=1) (R : ℝ)
    (T : ∀ i,∀ u : outgoingParameterTube R,(q i u.val.2).2.val+u.val.1∈Metric.ball (0:E2) (capLocalNativeRadius x d))
    (A : ∀ u : outgoingParameterTube R,a.2.val+χ u.val.2 • u.val.1∈Metric.ball (0:E2) (capLocalNativeRadius x d))
    (B : ∀ u : outgoingParameterTube R,b.2.val+χ u.val.2 • u.val.1∈Metric.ball (0:E2) (capLocalNativeRadius x d))
    (hq : ∀ i,ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 (q i))
    (adj : ∀ i : Fin N,q i.castSucc 1=q i.succ 0)
    (start : q 0 0=a) (stop : q (Fin.last N) 1=b)
    (w : Metric.ball (0:E2) R)
    (avoid : ∀ i,∀ t∈Icc (0:ℝ) 1,(q i t).2.val+w.val≠0)
    (avoidA : ∀ t∈Icc (0:ℝ) 1,a.2.val+χ t • w.val≠0)
    (avoidB : ∀ t∈Icc (0:ℝ) 1,b.2.val+χ t • w.val≠0)
    (U : Set (CapFilledCarrier x d n))
    (within : ∀ i,∀ t∈Icc (0:ℝ) 1,outgoingJointCurve x d p n (q i) Prod.fst R (T i) w t∈U)
    (withinA : ∀ t∈Icc (0:ℝ) 1,outgoingJointCurve x d p n (fun _=>a) (fun z:E2×ℝ=>χ z.2 • z.1) R A w t∈U)
    (withinB : ∀ t∈Icc (0:ℝ) 1,outgoingJointCurve x d p n (fun _=>b) (fun z:E2×ℝ=>χ z.2 • z.1) R B w t∈U)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    let qa:=outgoingJointCurve x d p n (fun _=>a) (fun z:E2×ℝ=>χ z.2 • z.1) R A w
    let qb:=outgoingJointCurve x d p n (fun _=>b) (fun z:E2×ℝ=>χ z.2 • z.1) R B w
    let qs:=fun i=>outgoingJointCurve x d p n (q i) Prod.fst R (T i) w
    ambientPathLength (𝓡∂ 4) g (U∩outgoingLocalPuncturedDomain x d p n)
      (capFullChartMap x d n p a) (capFullChartMap x d n p b)
      (((∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g qa t)+
        ∑ i,∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g (qs i) t)+
        (∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g qb t)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let qa:=outgoingJointCurve x d p n (fun _=>a) (fun z:E2×ℝ=>χ z.2 • z.1) R A w
  let qb:=outgoingJointCurve x d p n (fun _=>b) (fun z:E2×ℝ=>χ z.2 • z.1) R B w
  let qs:=fun i=>outgoingJointCurve x d p n (q i) Prod.fst R (T i) w
  have cb : ContMDiff 𝓘(ℝ,E2×ℝ) 𝓘(ℝ,E2) 1 (fun z:E2×ℝ=>χ z.2 • z.1) :=
    ((hχ.comp contDiff_snd).smul contDiff_fst).contMDiff
  have left := outgoing718JointCurve_actualLegWithin x d p n hn (fun _=>a) (fun z:E2×ℝ=>χ z.2 • z.1) R A contMDiff_const cb w avoidA U withinA g
  have right := ambientPathLength_reverse (𝓡∂ 4) g (U∩outgoingLocalPuncturedDomain x d p n)
    (outgoing718JointCurve_actualLegWithin x d p n hn (fun _=>b) (fun z:E2×ℝ=>χ z.2 • z.1) R B contMDiff_const cb w avoidB U withinB g)
  have middle := outgoing718_native_middle_join_within x d p n hn N q R T hq adj w avoid U within g
  have ha : qa 1=qs 0 0 := by
    apply congrArg (capFullChartMap x d n p)
    apply Prod.ext
    · exact congrArg (fun z=>z.1) start.symm
    · apply Subtype.ext
      change a.2.val+χ 1 • w.val=(q 0 0).2.val+w.val
      rw [hχ1,one_smul,start]
  have hb : qs (Fin.last N) 1=qb 1 := by
    apply congrArg (capFullChartMap x d n p)
    apply Prod.ext
    · exact congrArg (fun z=>z.1) stop
    · apply Subtype.ext
      change (q (Fin.last N) 1).2.val+w.val=b.2.val+χ 1 • w.val
      rw [hχ1,one_smul,stop]
  change ambientPathLength (𝓡∂ 4) g _ (qa 0) (qa 1) _ at left
  change ambientPathLength (𝓡∂ 4) g _ (qb 1) (qb 0) _ at right
  change ambientPathLength (𝓡∂ 4) g _ (qs 0 0) (qs (Fin.last N) 1) _ at middle
  rw [←ha,hb] at middle
  have result := (left.join middle).join right
  have ha0 : qa 0=capFullChartMap x d n p a := outgoingNativeConnector_start x d p n a χ hχ0 R A w
  have hb0 : qb 0=capFullChartMap x d n p b := outgoingNativeConnector_start x d p n b χ hχ0 R B w
  rw [ha0,hb0] at result
  exact result
#print axioms outgoing718_native_endpoint_reassembly_within
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
