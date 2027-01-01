import IncomingPuncturedSubtypeExactLift
import OriginalIncomingFiniteFibreCost
import IncomingRelativeCoverForward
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
theorem actualIncomingPunctCover_value (n:ℕ) (a:incomingComplementOpen) :
    (actualIncomingNativeCapProjection n a).val=incomingNativeBallMap n a.val := rfl
theorem actualIncomingPunctCover_fullDomain (n:ℕ) (V:Set incomingCapBall) :
    Subtype.val '' ((actualIncomingNativeCapProjection n) ⁻¹' (Subtype.val ⁻¹' V))=
      ((incomingNativeBallMap n) ⁻¹' V) \ incomingCapDivisor := by
  ext q
  constructor
  · rintro ⟨s,h,rfl⟩
    exact ⟨h,s.property⟩
  · rintro ⟨h,off⟩
    exact ⟨⟨q,off⟩,h,rfl⟩
theorem actualIncoming_downstairs_le_filledOrbit (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS:S.GeometryConditions) (hn:0<n)
    (V:Set incomingCapBall) (ov:IsOpen V) (a b:incomingComplementOpen)
    (ha:incomingNativeBallMap n a.val∈V) (hb:incomingNativeBallMap n b.val∈V) :
    let I:=𝓘(ℝ,E4)
    let G:=incomingGlobalTensor x d S hn
    let prj:=incomingNativeBallMap n
    let dn:=actualIncomingNativeCapProjection n
    ambientIntrinsic I (incomingDownstairsTensor x d S hn) (Subtype.val ⁻¹' V) (dn a) (dn b) ≤
      finiteDeckDistance n (incomingMetricDeck n 1) (ambientIntrinsic I G (prj ⁻¹' V)) a.val b.val := by
  let I:=𝓘(ℝ,E4)
  let dn:=actualIncomingNativeCapProjection n
  let T:Set incomingComplementOpen:=Subtype.val ⁻¹' V
  obtain ⟨_,c,ec,_,off,minimum⟩:=actualIncoming_minFibrePunctured x d S hS hn V ov a.val b.val ha hb a.property b.property
  let v:incomingComplementOpen:=⟨c,off⟩
  have eq:dn v=dn b := Subtype.ext ec
  have upper:=Incoming715.actualCover_relativeIntrinsic_le x d S hn T a v
  have same:=actualIncomingSubtype_intrinsic x d S hS hn (dn ⁻¹' T) a v
  have dom : Subtype.val '' (dn ⁻¹' T)=_ := actualIncomingPunctCover_fullDomain n V
  rw [dom] at same
  change ambientIntrinsic I (incomingDownstairsTensor x d S hn) T (dn a) (dn v) ≤ _ at upper
  rw [eq] at upper
  exact upper.trans_eq (same.trans minimum.symm)
#print axioms actualIncoming_downstairs_le_filledOrbit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
