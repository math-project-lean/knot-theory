import OriginalOutgoingCompactFamily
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

theorem originalOutgoing_finiteCutoffFamily_radius
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x)
    {J : Type*} [Finite J] (q : J → ℝ → CapSmoothFullDomain x d p)
    (a b : ℝ) (hq : ∀ i, ContinuousOn (q i) (Icc a b))
    (ρ : ℝ → ℝ) (hρ : ∀ t, ρ t∈Icc a b) :
    ∃ ε : ℝ, 0<ε ∧ ∀ w : E2, ‖w‖<ε → ∀ i t,
      (q i (ρ t)).2.val+w∈Metric.ball (0:E2) (capLocalNativeRadius x d) := by
  let v : J → ℝ → E2 := fun i t=>(q i t).2.val
  let K : Set E2 := ⋃ i, v i '' Icc a b
  have hv (i : J) : ContinuousOn (v i) (Icc a b) :=
    continuous_subtype_val.continuousOn.comp (hq i).snd (fun _ _=>mem_univ _)
  have hK : IsCompact K := isCompact_iUnion (fun i=>isCompact_Icc.image_of_continuousOn (hv i))
  apply originalOutgoing_allRealFamily_radius x d p (fun i t=>q i (ρ t)) K hK
  · intro z hz
    obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hz
    exact (q i t).2.property
  · intro i t
    exact mem_iUnion.mpr ⟨i,ρ t,hρ t,rfl⟩
#print axioms originalOutgoing_finiteCutoffFamily_radius
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
