import Dense719RelativeShortPath
import OriginalOutgoingCoverDomainReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapPuncturedDensity
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledCompact SourceCapFilledHausdorff
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem outgoing719_regular_cutpoint (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (pos : ∀ z v,v≠0 → 0<g z v v)
    (U V : Set (CapFilledCarrier x d n)) (hU : IsOpen U) (hV : IsOpen V)
    (q : CapFilledCarrier x d n) (qU : q∈U) (qV : q∈V) (ε : ℝ) (he : 0<ε) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    ∃ y∈U∩V, y∉range (capBranchInclusion x d n) ∧ ∃ l : ℝ,0≤l ∧ l<ε ∧
      ambientPathLength (𝓡∂ 4) g (U∩V) q y l ∧
      ambientPathLength (𝓡∂ 4) g (U∩V) y q l := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
  intro cg
  have dense : Dense ((range (capBranchInclusion x d n))ᶜ) := by
    rw [←originalOutgoingPuncture_range_readback x d n]
    exact capCoverInclusion_dense x d n
  exact dense719_relative_shortPath (𝓡∂ 4) g pos cg _ dense (U∩V) (hU.inter hV) q ⟨qU,qV⟩ ε he
#print axioms outgoing719_regular_cutpoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
