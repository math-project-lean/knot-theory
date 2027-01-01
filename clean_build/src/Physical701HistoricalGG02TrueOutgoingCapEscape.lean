import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
import Physical701HistoricalGG02AmbientCompactEscape
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem trueOutgoingCapEscape (hn : 0<n)
    (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (∀ z,∀ v : TangentSpace (𝓡∂ 4) z,v≠0 → 0<g z v v) →
    ContMDiff (𝓡∂ 4).tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    ∀ (p : CapFilledCarrier x d n) (U : Set (CapFilledCarrier x d n)), IsOpen U → p∈U →
      ∃ V : Set (CapFilledCarrier x d n), IsOpen V ∧ p∈V ∧ V⊆U ∧ ∃ eps : ℝ,0<eps ∧
      ∀ a∈V,∀ b l,ambientPathLength (𝓡∂ 4) g univ a b l → l<eps → ambientPathLength (𝓡∂ 4) g U a b l := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
  intro pos sm
  exact compactManifoldActualEscape (𝓡∂ 4) g pos sm.continuous
#print axioms trueOutgoingCapEscape
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
