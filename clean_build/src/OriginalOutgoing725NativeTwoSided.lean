import Native725TwoSidedAvoidance
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel
open SourceCapFilledTubeDiffeomorph SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

theorem originalOutgoing725NativeFamilyTwoSided
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x) (n : ℕ) (hn : 0<n)
    (m : ℕ) (q : Fin m → ℝ → CapSmoothFullDomain x d p)
    (hq : ∀ i,ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 (q i))
    (a b : CapSmoothFullDomain x d p) (ha : a.2.val≠0) (hb : b.2.val≠0)
    (R : ℝ) (hR : 0<R)
    (T : ∀ i,∀ u : outgoingParameterTube R, (q i u.val.2).2.val+u.val.1 ∈ Metric.ball (0:E2) (capLocalNativeRadius x d))
    (A : ∀ u : outgoingParameterTube R, a.2.val+Real.smoothTransition u.val.2 • u.val.1 ∈ Metric.ball (0:E2) (capLocalNativeRadius x d))
    (B : ∀ u : outgoingParameterTube R, b.2.val+Real.smoothTransition u.val.2 • u.val.1 ∈ Metric.ball (0:E2) (capLocalNativeRadius x d))
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (eps : ℝ) (he : 0<eps) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    let L := fun γ : ℝ→CapFilledCarrier x d n=>∫ t in (0:ℝ)..1,ambientSpeed (𝓡∂ 4) g γ t
    let qa := outgoingJointCurve x d p n (fun _=>a) (fun z : E2 × ℝ=>Real.smoothTransition z.2 • z.1) R A
    let qb := outgoingJointCurve x d p n (fun _=>b) (fun z : E2 × ℝ=>Real.smoothTransition z.2 • z.1) R B
    let qs := fun i=>outgoingJointCurve x d p n (q i) Prod.fst R (T i)
    ∃ w : Metric.ball (0:E2) R,
      |L (qa w)+L (qb w)+∑ i,L (qs i w) - (∑ i,L (capFullChartMap x d n p ∘ q i))|<eps ∧
      (∀ i,∀ t∈Icc (0:ℝ) 1,qs i w t∉range (capBranchInclusion x d n)) ∧
      (∀ t : ℝ,qa w t∉range (capBranchInclusion x d n)) ∧
      (∀ t : ℝ,qb w t∉range (capBranchInclusion x d n)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro cg L qa qb qs
  let cost := fun w : Metric.ball (0:E2) R=>L (qa w)+L (qb w)+∑ i,L (qs i w)
  have sc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have sh : ContMDiff 𝓘(ℝ,E2 × ℝ) 𝓘(ℝ,E2) 1 (fun z : E2 × ℝ=>Real.smoothTransition z.2 • z.1) :=
    ((sc.comp contDiff_snd).smul contDiff_fst).contMDiff
  trace "before cost continuity"
  have cc : Continuous cost := by
    apply Continuous.add
    · exact (outgoingJointCurve_lengthContinuous x d p n hn (fun _=>a) (fun z : E2 × ℝ=>Real.smoothTransition z.2 • z.1) R A hR contMDiff_const sh g cg).add
        (outgoingJointCurve_lengthContinuous x d p n hn (fun _=>b) (fun z : E2 × ℝ=>Real.smoothTransition z.2 • z.1) R B hR contMDiff_const sh g cg)
    · apply continuous_finsetSum
      intro i _
      exact outgoingJointCurve_lengthContinuous x d p n hn (q i) Prod.fst R (T i) hR (hq i) contDiff_fst.contMDiff g cg
  trace "after cost continuity"
  have sn (i : Fin m) : DifferentiableOn ℝ (fun t=>(q i t).2.val) (Icc 0 1) := by
    have hh : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) 1 (fun t=>(q i t).2.val) := contMDiff_subtype_val.comp (hq i).snd
    exact ((contMDiff_iff_contDiff.mp hh).differentiable (by simp)).differentiableOn
  trace "after normal derivative"
  obtain ⟨w,bd,av,aa,ab⟩ := nativeBall725NormalAvoidanceTwoSided m (fun i t=>(q i t).2.val) sn a.2.val b.2.val ha hb R hR cost cc eps he
  trace "after avoidance"
  have cz : cost ⟨0,Metric.mem_ball_self hR⟩ = ∑ i,L (capFullChartMap x d n p ∘ q i) := by
    have az : qa ⟨0,Metric.mem_ball_self hR⟩ = fun _=>capFullChartMap x d n p a := by
      funext t
      simp only [qa,outgoingJointCurve,outgoingJointNative,smul_zero,add_zero]
    have bz : qb ⟨0,Metric.mem_ball_self hR⟩ = fun _=>capFullChartMap x d n p b := by
      funext t
      simp only [qb,outgoingJointCurve,outgoingJointNative,smul_zero,add_zero]
    have qz (i : Fin m) : qs i ⟨0,Metric.mem_ball_self hR⟩ = capFullChartMap x d n p ∘ q i := by
      funext t
      simp only [qs,outgoingJointCurve,outgoingJointNative,add_zero]
      rfl
    change L (qa ⟨0,Metric.mem_ball_self hR⟩)+L (qb ⟨0,Metric.mem_ball_self hR⟩)+_=_
    rw [az,bz]
    have za : L (fun _=>capFullChartMap x d n p a)=0 := actualConstantPhysicalLength_zero (𝓡∂ 4) g _
    have zb : L (fun _=>capFullChartMap x d n p b)=0 := actualConstantPhysicalLength_zero (𝓡∂ 4) g _
    rw [za,zb,zero_add,zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg L (qz i)
  trace "after zero cost"
  rw [cz] at bd
  refine ⟨w,bd,?_,?_,?_⟩
  · intro i t ht
    exact (originalOutgoingFullChart_puncture_iff x d n p _).2 (av i t ht)
  · intro t
    exact (originalOutgoingFullChart_puncture_iff x d n p _).2 (aa t)
  · intro t
    exact (originalOutgoingFullChart_puncture_iff x d n p _).2 (ab t)
#print axioms originalOutgoing725NativeFamilyTwoSided
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
