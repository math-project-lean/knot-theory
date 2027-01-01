import OriginalOutgoingActualOpenCover
import Outgoing718RelativeArbitraryJoined
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceActualCapNormalCharts SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledTubeDiffeomorph
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
theorem originalOutgoingActualCover_localDeletion
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n)) (i : Unit ⊕ CapSurface x)
    (a b : CapFilledCarrier x d n)
    (ha : a ∉ range (capBranchInclusion x d n)) (hb : b ∉ range (capBranchInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n) => g z.proj z.2 z.2) →
    ∀ l : ℝ, ambientPathLength (𝓡∂ 4) g (originalOutgoingActualCover x d n hn U i) a b l →
    ∀ ε : ℝ, 0<ε → ∃ j : ℝ,
      ambientPathLength (𝓡∂ 4) g
        ((originalOutgoingActualCover x d n hn U i : Set _) ∩ (range (capBranchInclusion x d n))ᶜ) a b j ∧ j<l+ε := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro cg l path ε he
  cases i with
  | inl z =>
    refine ⟨l,?_,by linarith⟩
    have eq : ((originalOutgoingActualCover x d n hn U (Sum.inl z) : Set _) ∩
        (range (capBranchInclusion x d n))ᶜ) = originalOutgoingActualCover x d n hn U (Sum.inl z) := by
      ext q
      change (q ∈ U ∧ q ∈ range (capCoverInclusion x d n)) ∧
        q ∉ range (capBranchInclusion x d n) ↔ q ∈ U ∧ q ∈ range (capCoverInclusion x d n)
      rw [originalOutgoingPuncture_range_readback]
      simp
    rwa [eq]
  | inr p =>
    obtain ⟨j,hj,hcost⟩ := outgoing718_relative_arbitrary_joined_endpointApprox x d p n hn g
      U U.isOpen a b ha hb cg l path ε he
    refine ⟨j,?_,hcost⟩
    simpa only [originalOutgoingActualCover, TopologicalSpace.Opens.coe_inf,
      capFilledSmoothTubeImage, TopologicalSpace.Opens.coe_mk, outgoingLocalPuncturedDomain,
      inter_assoc] using hj
#print axioms originalOutgoingActualCover_localDeletion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
