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
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph

theorem originalOutgoingRelativeCutoff_compactEnvelope
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x) (n : ℕ)
    {J : Type*} [Finite J] (q : J → ℝ → CapSmoothFullDomain x d p)
    (s t : ℝ) (hq : ∀ i,ContinuousOn (q i) (Icc s t))
    (ρ : ℝ → ℝ) (hρ : ∀ r,ρ r∈Icc s t) (a b : CapSmoothFullDomain x d p)
    (U : Set (CapFilledCarrier x d n))
    (aU : capFullChartMap x d n p a∈U) (bU : capFullChartMap x d n p b∈U)
    (qU : ∀ i,∀ r∈Icc s t,capFullChartMap x d n p (q i r)∈U) :
    ∃ K : Set (CapSmoothFullDomain x d p),IsCompact K ∧ a∈K ∧ b∈K ∧
      (∀ i r,q i (ρ r)∈K) ∧ (∀ z∈K,capFullChartMap x d n p z∈U) := by
  let K : Set (CapSmoothFullDomain x d p) := insert a (insert b (⋃ i,q i '' Icc s t))
  have hk : IsCompact K := ((isCompact_iUnion fun i=>isCompact_Icc.image_of_continuousOn (hq i)).insert b).insert a
  refine ⟨K,hk,Or.inl rfl,Or.inr (Or.inl rfl),?_,?_⟩
  · intro i r
    exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i,ρ r,hρ r,rfl⟩))
  · intro z hz
    rcases hz with rfl | hz
    · exact aU
    rcases hz with rfl | hz
    · exact bU
    obtain ⟨i,r,hr,rfl⟩ := mem_iUnion.mp hz
    exact qU i r hr
#print axioms originalOutgoingRelativeCutoff_compactEnvelope
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
