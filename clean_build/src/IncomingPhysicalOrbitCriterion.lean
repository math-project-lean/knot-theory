import OriginalIncomingPhysicalOrbitBound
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
open SourceActualIncomingMetricRestriction001 SourceActualTwoCapComplement SourceActualIncomingMetricDeck001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingMetricDescent001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingNativeDeckIsotropy001
theorem actualIncoming_orbitEquality_of_joinedCoverLift (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS:S.GeometryConditions) (hn:0<n)
    (V:Set incomingCapBall) (ov:IsOpen V) (a b:incomingComplementOpen)
    (ha:incomingNativeBallMap n a.val∈V) (hb:incomingNativeBallMap n b.val∈V)
    (lift : ∀ l,ambientPathLength 𝓘(ℝ,E4) (incomingDownstairsTensor x d S hn) (Subtype.val ⁻¹' V)
      (actualIncomingNativeCapProjection n a) (actualIncomingNativeCapProjection n b) l →
      ∃ z:incomingComplementOpen,actualIncomingNativeCapProjection n z=actualIncomingNativeCapProjection n b ∧
      ambientPathLength 𝓘(ℝ,E4) (incomingUpstairsTensor x d S hn) (actualIncomingNativeCapProjection n ⁻¹' (Subtype.val ⁻¹' V)) a z l) :
    let I:=𝓘(ℝ,E4)
    let G:=incomingGlobalTensor x d S hn
    let prj:=incomingNativeBallMap n
    let dn:=actualIncomingNativeCapProjection n
    ambientIntrinsic I (incomingDownstairsTensor x d S hn) (Subtype.val ⁻¹' V) (dn a) (dn b)=
      finiteDeckDistance n (incomingMetricDeck n 1) (ambientIntrinsic I G (prj ⁻¹' V)) a.val b.val := by
  let I:=𝓘(ℝ,E4)
  let G:=incomingGlobalTensor x d S hn
  let prj:=incomingNativeBallMap n
  let dn:=actualIncomingNativeCapProjection n
  let T:Set incomingComplementOpen:=Subtype.val ⁻¹' V
  let U:=prj ⁻¹' V
  let D:=incomingMetricDeck n 1
  apply le_antisymm (actualIncoming_downstairs_le_filledOrbit x d S hS hn V ov a b ha hb)
  apply le_iInf
  intro j
  obtain ⟨z,ez,up⟩:=lift j.val j.property
  have fp : prj z.val=prj b.val := congrArg Subtype.val ez
  have hfull := actualIncomingSubtype_projectJoined x d S hn (dn ⁻¹' T) up
  have sub : Subtype.val '' (dn ⁻¹' T) ⊆ U := by
    rw [show Subtype.val '' (dn ⁻¹' T)=U \ incomingCapDivisor from actualIncomingPunctCover_fullDomain n V]
    exact sdiff_subset
  have full:=ambientPathLength_mono I sub hfull
  obtain ⟨i,hi⟩:=(actualIncomingBallProjection_fibre_fin n hn b.val z.val).1 fp
  calc
    finiteDeckDistance n D (ambientIntrinsic I G U) a.val b.val ≤ ambientIntrinsic I G U a.val (D^[i.val] b.val) :=
      iInf_le (fun k:Fin n=>ambientIntrinsic I G U a.val (D^[k.val] b.val)) i
    _ = ambientIntrinsic I G U a.val z.val := congrArg (ambientIntrinsic I G U a.val) hi.symm
    _ ≤ ENNReal.ofReal j.val := iInf_le (fun s : {l:ℝ // ambientPathLength I G U a.val z.val l}=>ENNReal.ofReal s.val) ⟨j.val,full⟩
#print axioms actualIncoming_orbitEquality_of_joinedCoverLift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
