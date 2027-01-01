import Outgoing760OrdinaryDual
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


open SourceActualCapOrdinaryMetric001 SourceActualTwoCapComplement
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
universe u
local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) : MeasurableSpace (CapFilledCarrier x d n) := borel _

theorem outgoing760_sameR013_ordinary_sensor (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hn : 0<n) (k : Circle) (y : ClosedBall4)
    (U : Set ClosedBall4) (hU : IsOpen U) (hy : y∈U)
    (g : ∀ _q : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
    (tuple : ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ (F : CapFilledCarrier x d n → ℝ) (f : ClosedBall4 → ℝ) (C : Set ClosedBall4) (K : ℝ),
      ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ F ∧ Continuous f ∧
      (∀ q,f (capBranchedProjection x d n q)=F q) ∧
      (∀ q,F (capFilledPositiveDeck x d n q)=F q) ∧
      f y=0 ∧ IsCompact C ∧ C⊆U ∧ (∀ q∉C,f q=1) ∧ 0<K ∧
      (∀ q v,abs (α:=ℝ) (mfderiv (𝓡∂ 4) 𝓘(ℝ,ℝ) F q v) ≤ K*Real.sqrt (g q v v)) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (f ∘ actualOutgoingClosedBallPoint x d) ∧
      ∀ q v,abs (α:=ℝ) (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (f ∘ actualOutgoingClosedBallPoint x d) q v) ≤
        K*Real.sqrt (actualOutgoingMetricTensor x d n hn g q v v) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨F,f,C,K,sF,cf,pull,inv,fy,hC,cU,out,hK,bd⟩ :=
    outgoing756_sameR013_neighborhood_sensor x d n S hn k y U hU hy g sigma nu W V tuple
  obtain ⟨sf,bdf⟩ := outgoing760_ordinary_dual x d n hn F f g K sF pull tuple.2.2.2.1 bd
  exact ⟨F,f,C,K,sF,cf,pull,inv,fy,hC,cU,out,hK,bd,sf,bdf⟩
#print axioms outgoing760_sameR013_ordinary_sensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
