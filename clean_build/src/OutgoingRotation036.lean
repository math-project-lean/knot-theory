import OutgoingWindow036
import Meridian036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapNormalCharts SourceActualCapInteriorModel
open SourceCapFullDiskTransition SourceCapFilledProjectionNeighborhood SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open SourceFiniteFourier SourceCapHalfspaceModel

private def readComplex (v : Axis2) : ℂ := Complex.orthonormalBasisOneI.repr.symm v

private theorem full_disk_rotate (r : ℝ) (v : ↥(Metric.ball (0:Axis2) r)) :
    readComplex (nativeFullDiskPositiveDeck n r v).val =
      deckRoot n * readComplex v.val := by
  change Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr (deckRoot n * readComplex v.val)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

include hn in
private theorem iterate_disk (p : CapSurface x) (a : CapFullChartDomain x d p) (m : ℕ) :
    ∃ a' : CapFullChartDomain x d p,
      (capFilledPositiveDeck x d n)^[m] (capFullChartMap x d n p a) =
        capFullChartMap x d n p a' ∧ a'.1 = a.1 ∧
          readComplex a'.2.val = (deckRoot n)^m * readComplex a.2.val := by
  induction m with
  | zero => exact ⟨a,rfl,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨w,he,hb,hv⟩ := ih
    let v := nativeFullDiskPositiveDeck n (capLocalNativeRadius x d) w.2
    refine ⟨(w.1,v), ?_, hb, ?_⟩
    · rw [Function.iterate_succ_apply', he]
      exact capFilledPositiveDeck_chart x d n hn p w.1 w.2
    · change readComplex v.val = _
      unfold v
      rw [full_disk_rotate,hv,pow_succ',mul_assoc]

private theorem model_action (p : CapSurface x) (a a' : CapFullChartDomain x d p)
    (k : ZMod n) (hb : a'.1 = a.1)
    (hv : readComplex a'.2.val = (deckRoot n)^k.val * readComplex a.2.val) :
    (capFullModelEmbedding x d p a').val =
      turnBy n k (capFullModelEmbedding x d p a).val := by
  let v := (capFullModelEmbedding x d p a).val
  let u := (capFullModelEmbedding x d p a').val
  have hu (b : CapFullChartDomain x d p) :
      let y := (capFullModelEmbedding x d p b).val
      y 0 = (capContractibleModelMap x d p b.1).val 0 ∧
      y 1 = (capContractibleModelMap x d p b.1).val 1 ∧
      y 2 = (readComplex b.2.val).re ∧ y 3 = (readComplex b.2.val).im := by
    dsimp only
    refine ⟨rfl,rfl,?_,?_⟩
    · change b.2.val 0 = _
      simp [readComplex]
    · change b.2.val 1 = _
      simp [readComplex]
  obtain ⟨a0,a1,a2,a3⟩ := hu a
  obtain ⟨b0,b1,b2,b3⟩ := hu a'
  obtain ⟨h0,h1,h2,h3⟩ := rot_action (turnBy n k) _ _
    (retained_rotation n (k.val:ℤ)) v
  rw [turn_power] at hv
  rw [hb] at b0 b1
  change u = turnBy n k v
  apply PiLp.ext
  intro j
  fin_cases j
  · exact b0.trans (a0.symm.trans h0.symm)
  · exact b1.trans (a1.symm.trans h1.symm)
  · change u 2 = turnBy n k v 2
    rw [h2]
    change u 2 = _ * (capFullModelEmbedding x d p a).val 2 - _ * (capFullModelEmbedding x d p a).val 3
    rw [a2,a3,← Complex.mul_re,← hv]
    exact b2
  · change u 3 = turnBy n k v 3
    rw [h3]
    change u 3 = _ * (capFullModelEmbedding x d p a).val 2 + _ * (capFullModelEmbedding x d p a).val 3
    rw [a2,a3,add_comm,← Complex.mul_im,← hv]
    exact b3

theorem outgoing_rotation (p : CapSurface x) (q : ↥(actual962FullPiece x d n))
    (hq : (q : CapFilledCarrier x d n) = Sum.inr p)
    (k : ZMod n) : EqOn (actual962Deck x d n hn q k) (turnBy n k)
      (actual962NativeDomain x d n hn q) := by
  intro y hy
  have hq' : capFilledPositiveDeck x d n q.val = q.val := by
    rw [hq]
    exact capFilledPositiveDeck_axis x d n p
  obtain ⟨hBack,hD⟩ := actual962_deck_readback x d n hn q hq' k y hy
  obtain ⟨a,ha,hv⟩ := outgoing_read x d n hn p q hq y hy.1
  obtain ⟨b,hb,hu⟩ := outgoing_read x d n hn p q hq _ hD.1
  obtain ⟨a',he,haa,hvv⟩ := iterate_disk x d n hn p a k.val
  rw [ha,hb,he] at hBack
  have hba := capFullChartMap_injective x d n hn p hBack
  exact hu.trans (by rw [hba,hv]; exact model_action x d n p a a' k haa hvv)

#print axioms outgoing_rotation
end Knot036.Chart
end
