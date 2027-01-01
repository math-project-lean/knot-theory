import OriginalIncomingFiniteFibres
import OriginalIncomingDeckImage
import OriginalIncomingAnyOpen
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
open SourceActualIncomingMetricDeck001
theorem actualIncoming_minFibrePunctured (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS:S.GeometryConditions) (hn:0<n)
    (T:Set incomingCapBall) (ot:IsOpen T) (a b:incomingCapBall)
    (atT:incomingNativeBallMap n a∈T) (btT:incomingNativeBallMap n b∈T)
    (ha:a∉incomingCapDivisor) (hb:b∉incomingCapDivisor) :
    let I:=𝓘(ℝ,E4)
    let G:=incomingGlobalTensor x d S hn
    let prj:=incomingNativeBallMap n
    let U:=prj ⁻¹' T
    let D:=incomingMetricDeck n 1
    let δ:=finiteDeckDistance n D (ambientIntrinsic I G U) a b
    δ=(⨅ c : {z:incomingCapBall // prj z=prj b}, ambientIntrinsic I G (U \ incomingCapDivisor) a c.val) ∧
    ∃ c : incomingCapBall, prj c=prj b ∧ c∈U ∧ c∉incomingCapDivisor ∧
      δ=ambientIntrinsic I G (U \ incomingCapDivisor) a c := by
  let I:=𝓘(ℝ,E4)
  let G:=incomingGlobalTensor x d S hn
  let prj:=incomingNativeBallMap n
  let U:=prj ⁻¹' T
  let D:=incomingMetricDeck n 1
  let δ:=finiteDeckDistance n D (ambientIntrinsic I G U) a b
  have ou : IsOpen U := ot.preimage prj.continuous
  have reg (c:incomingCapBall) (eq:prj c=prj b) : c∈U ∧ c∉incomingCapDivisor := by
    refine ⟨?_,?_⟩
    · change prj c∈T;rw [eq];exact btT
    · obtain ⟨k,rfl⟩:=(actualIncomingBallProjection_fibre_int n hn b c).mp eq
      exact fun bad => hb ((incomingMetricBallRotation_divisor_iff _ b).mp bad)
  have coinc (c:incomingCapBall) (eq:prj c=prj b) : ambientIntrinsic I G (U \ incomingCapDivisor) a c=ambientIntrinsic I G U a c :=
    originalIncoming_anyOpenAxisDistance x d S hS hn U ou a c atT (reg _ eq).1 ha (reg _ eq).2
  obtain ⟨j,hj⟩:=finiteDeckDistance_attained n hn D (ambientIntrinsic I G U) a b
  let c:=D^[j.val] b
  have cp : prj c=prj b := (actualIncomingBallProjection_fibre_fin n hn b c).2 ⟨j,rfl⟩
  have minc : δ=ambientIntrinsic I G (U \ incomingCapDivisor) a c := hj.trans (coinc c cp).symm
  refine ⟨le_antisymm ?_ ?_,c,cp,(reg _ cp).1,(reg _ cp).2,minc⟩
  · apply le_iInf
    intro z
    rw [coinc _ z.property]
    obtain ⟨i,hi⟩:=(actualIncomingBallProjection_fibre_fin n hn b z.val).1 z.property
    rw [hi]
    exact iInf_le (fun t:Fin n=>ambientIntrinsic I G U a (D^[t.val] b)) i
  · exact (iInf_le (fun z:{q:incomingCapBall // prj q=prj b}=>ambientIntrinsic I G (U \ incomingCapDivisor) a z.val) ⟨c,cp⟩).trans_eq minc.symm
#print axioms actualIncoming_minFibrePunctured
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
