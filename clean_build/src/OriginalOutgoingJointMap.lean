import OriginalOutgoingCutoffEnvelope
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
open KnotHolonomy.ContractRevision20261110.SourceOpenInclusionSmooth001

def outgoingParameterTube (R : ℝ) : TopologicalSpace.Opens (E2 × ℝ) :=
  ⟨Prod.fst ⁻¹' Metric.ball (0:E2) R,Metric.isOpen_ball.preimage continuous_fst⟩
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x)
    (q : ℝ → CapSmoothFullDomain x d p) (b : E2 × ℝ → E2) (R : ℝ)
    (tube : ∀ u : outgoingParameterTube R, (q u.val.2).2.val+b u.val ∈
      Metric.ball (0:E2) (capLocalNativeRadius x d))
def outgoingJointNative : outgoingParameterTube R → CapSmoothFullDomain x d p :=
  fun u=>((q u.val.2).1,⟨(q u.val.2).2.val+b u.val,tube u⟩)

theorem outgoingJointNative_C1
    (hq : ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 q)
    (hb : ContMDiff 𝓘(ℝ,E2 × ℝ) 𝓘(ℝ,E2) 1 b) :
    ContMDiff 𝓘(ℝ,E2 × ℝ) NativeCapProductModel 1 (outgoingJointNative x d p q b R tube) := by
  have ht : ContMDiff 𝓘(ℝ,E2 × ℝ) 𝓘(ℝ,ℝ) 1 (fun u : outgoingParameterTube R=>u.val.2) :=
    contDiff_snd.contMDiff.comp contMDiff_subtype_val
  have hn : ContMDiff 𝓘(ℝ,E2 × ℝ) 𝓘(ℝ,E2) 1
      (fun u : outgoingParameterTube R=>(q u.val.2).2.val+b u.val) :=
    ((contMDiff_subtype_val.comp hq.snd).comp ht).add (hb.comp contMDiff_subtype_val)
  apply (hq.fst.comp ht).prodMk
  intro u
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 (hn u)

theorem outgoingJointPhysical_C1 (n : ℕ) (hn : 0<n)
    (hq : ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 q)
    (hb : ContMDiff 𝓘(ℝ,E2 × ℝ) 𝓘(ℝ,E2) 1 b) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff 𝓘(ℝ,E2 × ℝ) (𝓡∂ 4) 1
      (capFullChartMap x d n p ∘ outgoingJointNative x d p q b R tube) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact ((capFullChartMap_smooth x d n hn p).of_le (by simp)).comp
    (outgoingJointNative_C1 x d p q b R tube hq hb)

/-- A genuine C1 parameter extension through the original open-inclusion inverse.
The parameter space has dimension three; the outgoing manifold still has its true halfspace model. -/
theorem outgoingJointPhysical_extension (n : ℕ) (hn : 0<n) (hR : 0<R)
    (hq : ContMDiff 𝓘(ℝ,ℝ) NativeCapProductModel 1 q)
    (hb : ContMDiff 𝓘(ℝ,E2 × ℝ) 𝓘(ℝ,E2) 1 b) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ f : E2 × ℝ → CapFilledCarrier x d n,
      ContMDiffOn 𝓘(ℝ,E2 × ℝ) (𝓡∂ 4) 1 f (outgoingParameterTube R) ∧
      ∀ u : outgoingParameterTube R,
        f u.val=capFullChartMap x d n p (outgoingJointNative x d p q b R tube u) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let a : outgoingParameterTube R := ⟨(0,0),Metric.mem_ball_self hR⟩
  let e := openInclusionPartialDiffeomorph 𝓘(ℝ,E2 × ℝ) (outgoingParameterTube R) a
  let f := (capFullChartMap x d n p ∘ outgoingJointNative x d p q b R tube) ∘ e.symm
  refine ⟨f,?_,?_⟩
  · have he : ContMDiffOn 𝓘(ℝ,E2 × ℝ) 𝓘(ℝ,E2 × ℝ) 1 e.symm (outgoingParameterTube R) := by
      change ContMDiffOn 𝓘(ℝ,E2 × ℝ) 𝓘(ℝ,E2 × ℝ) 1 e.invFun _
      rw [← openInclusionPartialDiffeomorph_target 𝓘(ℝ,E2 × ℝ) (outgoingParameterTube R) a]
      exact e.contMDiffOn_invFun.of_le (by simp)
    exact (outgoingJointPhysical_C1 x d p q b R tube n hn hq hb).contMDiffOn (s:=univ) |>.comp he (fun _ _=>mem_univ _)
  · intro u
    change (capFullChartMap x d n p ∘ outgoingJointNative x d p q b R tube) (e.symm u.val)=_
    rw [show e.symm u.val=u from openInclusionPartialDiffeomorph_inverse _ _ _ _]
    rfl
#print axioms outgoingJointNative_C1
#print axioms outgoingJointPhysical_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
