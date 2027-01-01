import GG02PhysicalDeckTransport
import OriginalIncomingActualAxisDistance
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
theorem actualIncomingDeckUndo (n:ℕ) (k:ℤ) (a:incomingCapBall) :
    incomingMetricDeck n (-k) (incomingMetricDeck n k a)=a := by
  have h:=congrFun (incomingMetricDeck_add n (-k) k) a
  simpa only [neg_add_cancel,incomingMetricDeck_zero,id_eq,Function.comp_apply] using h.symm
theorem actualIncomingDeck_cost_image_iff (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hn:0<n)
    (k:ℤ) (U:Set incomingCapBall) (a b:incomingCapBall) (l:ℝ) :
    let I:=𝓘(ℝ,E4)
    let G:=incomingGlobalTensor x d S hn
    let D:=incomingMetricDeck n k
    ambientPathLength I G (D '' U) (D a) (D b) l ↔ ambientPathLength I G U a b l := by
  let I:=𝓘(ℝ,E4)
  let G:=incomingGlobalTensor x d S hn
  let D:=incomingMetricDeck n k
  let D':=incomingMetricDeck n (-k)
  have back (y:incomingCapBall) : D' (D y)=y := actualIncomingDeckUndo n k y
  constructor
  · intro path
    have stay : MapsTo D' (D '' U) U := by
      rintro _ ⟨q,hq,rfl⟩
      simpa only [back] using hq
    have h:=ambientPathLength_physical_map I G D' D'.contMDiff (incomingGlobalTensor_deck_metric x d S hn (-k)) stay path
    rw [back,back] at h
    exact h
  · exact ambientPathLength_physical_map I G D D.contMDiff (incomingGlobalTensor_deck_metric x d S hn k)
      (show MapsTo D U (D '' U) from fun q hq=>⟨q,hq,rfl⟩)
theorem actualIncomingDeck_intrinsic_image (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hn:0<n)
    (k:ℤ) (U:Set incomingCapBall) (a b:incomingCapBall) :
    let I:=𝓘(ℝ,E4)
    let G:=incomingGlobalTensor x d S hn
    let D:=incomingMetricDeck n k
    ambientIntrinsic I G (D '' U) (D a) (D b)=ambientIntrinsic I G U a b := by
  let I:=𝓘(ℝ,E4)
  let G:=incomingGlobalTensor x d S hn
  let D:=incomingMetricDeck n k
  have sets : (fun l=>ambientPathLength I G (D '' U) (D a) (D b) l)=(fun l=>ambientPathLength I G U a b l) :=
    funext fun l=>propext (actualIncomingDeck_cost_image_iff x d S hn k U a b l)
  change ambientIntrinsic I G (D '' U) (D a) (D b)=ambientIntrinsic I G U a b
  unfold ambientIntrinsic
  rw [sets]
#print axioms actualIncomingDeck_intrinsic_image
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
