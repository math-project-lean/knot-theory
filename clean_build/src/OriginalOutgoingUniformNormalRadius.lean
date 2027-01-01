import OriginalOutgoingNormalPacket
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph

theorem compactNormal_uniformTranslationRadius {A : Type*} [TopologicalSpace A]
    (K : Set A) (hK : IsCompact K) (v : A → E2) (hv : ContinuousOn v K)
    (r : ℝ) (inside : ∀ a∈K, ‖v a‖<r) :
    ∃ ε : ℝ, 0<ε ∧ ∀ a∈K, ∀ w : E2, ‖w‖<ε → v a+w∈Metric.ball (0:E2) r := by
  by_cases hne : K.Nonempty
  · obtain ⟨a,ha,hmax⟩ := hK.exists_isMaxOn hne hv.norm
    refine ⟨r-‖v a‖,sub_pos.mpr (inside a ha),?_⟩
    intro b hb w hw
    rw [Metric.mem_ball,dist_zero_right]
    calc ‖v b+w‖ ≤ ‖v b‖+‖w‖ := norm_add_le _ _
      _ ≤ ‖v a‖+‖w‖ := by have hh : ‖v b‖ ≤ ‖v a‖ := hmax hb; linarith
      _ < r := by linarith
  · refine ⟨1,by norm_num,?_⟩
    intro a ha
    exact False.elim (hne ⟨a,ha⟩)

theorem originalOutgoing_compactUniformNormalRadius
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x)
    {A : Type*} [TopologicalSpace A] (K : Set A) (hK : IsCompact K)
    (q : A → CapSmoothFullDomain x d p) (hq : ContinuousOn q K) :
    ∃ ε : ℝ, 0<ε ∧ ∀ a∈K, ∀ w : E2, ‖w‖<ε →
      (q a).2.val+w∈Metric.ball (0:E2) (capLocalNativeRadius x d) := by
  apply compactNormal_uniformTranslationRadius K hK (fun a=>(q a).2.val)
    (continuous_subtype_val.continuousOn.comp hq.snd (fun _ _=>mem_univ _))
  intro a ha
  have hm : (q a).2.val ∈ Metric.ball (0:E2) (capLocalNativeRadius x d) := (q a).2.property
  simpa only [Metric.mem_ball,dist_zero_right] using hm
#print axioms compactNormal_uniformTranslationRadius
#print axioms originalOutgoing_compactUniformNormalRadius
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
