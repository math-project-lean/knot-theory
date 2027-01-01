import Incoming717OriginalDownstairsMetric
import OriginalIncomingTrueOrbitEquality
import IncomingAxisPunctureDense
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u
open SourceActualTwoCapComplement SourceActualIncomingMetricDeck001 SourceActualIncomingNativeCapDescent001
open SourceActualIncomingMetricDescent001 SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
theorem originalIncomingMetric_extendsTrueDownstairs (x : TargetSpectralPoint) (d:SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S:ASDSetup.Raw.{u} d.disk n omega) (hS:S.GeometryConditions) (hn:0<n) :
    ∃ D:MetricSpace incomingCapBall,
      D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace incomingCapBall) ∧
      (∀ a b:incomingComplementOpen,D.toEMetricSpace.edist a.val b.val=
        ambientIntrinsic 𝓘(ℝ,E4) (incomingDownstairsTensor x d S hn) univ a b) ∧
      (∀ a b:incomingCapBall,D.toEMetricSpace.edist (incomingNativeBallMap n a) (incomingNativeBallMap n b)=
        finiteDeckDistance n (incomingMetricDeck n 1) (ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) univ) a b) ∧
      @Dense incomingCapBall D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (incomingCapDivisorᶜ : Set incomingCapBall) := by
  obtain ⟨D,pull,top,_⟩:=originalIncomingOrbitMetricRealization x d S hS hn
  refine ⟨D,top,?_,pull,by rw [top];exact originalIncoming_regular_dense⟩
  intro a b
  obtain ⟨v,hv⟩:=actualIncomingNativeCapProjection_surjective n hn a
  obtain ⟨z,hz⟩:=actualIncomingNativeCapProjection_surjective n hn b
  have ev : incomingNativeBallMap n v.val=a.val := congrArg Subtype.val hv
  have ez : incomingNativeBallMap n z.val=b.val := congrArg Subtype.val hz
  have eq:=actualIncoming_downstairsDistance_eq_filledOrbit x d S hS hn univ isOpen_univ v z (mem_univ _) (mem_univ _)
  dsimp only at eq
  rw [hv,hz] at eq
  simp only [preimage_univ] at eq
  rw [←ev,←ez,pull]
  exact eq.symm
#print axioms originalIncomingMetric_extendsTrueDownstairs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
