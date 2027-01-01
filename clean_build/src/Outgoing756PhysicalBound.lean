import Outgoing756LocalizedCutoff
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricDeck001

open KnotHolonomy.ContractRevision20261109
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapFilledCompact SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod


theorem outgoing756_physical_bound (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n)
    (g : ∀ _q : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ (_pos : ∀ q v,v≠0 → 0<g q v v)
      (_cg : Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2))
      (F : CapFilledCarrier x d n → ℝ),
      ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ F →
    ∃ K : ℝ,0<K ∧ ∀ q v,abs (α:=ℝ) (mfderiv (𝓡∂ 4) 𝓘(ℝ,ℝ) F q v) ≤
      K*Real.sqrt (g q v v) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := SourceCapFilledHausdorff.capFilled_t2Space x d n
  intro pos cg F sf
  have sf1 : ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℝ) 1 F := sf.of_le (by simp)
  have cl : Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>
      mfderiv (𝓡∂ 4) 𝓘(ℝ,ℝ) F z.proj z.2) :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).continuous).comp
      (sf1.continuous_tangentMap (by simp))
  exact compactSupportedPhysicalDualBound (𝓡∂ 4) g pos cg
    (mfderiv (𝓡∂ 4) 𝓘(ℝ,ℝ) F) cl univ isCompact_univ (by simp)
#print axioms outgoing756_physical_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
