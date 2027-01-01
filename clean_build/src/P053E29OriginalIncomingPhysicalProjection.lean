import P053E29OriginalIncomingDeckOrientation
import P026GG28CapAssociatedFibre
import Mathlib.Topology.Maps.Basic
/-! Exact full-space quotient facts for the original incoming branched
physical cap. The proof extends the preserved unit-ball orbit theorem by
the original positive homogeneity; no new finite-cover premise is used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalProjection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingFiniteCover001
open P037IncomingGeometry P037IncomingDeckOrientation P037GlobalCalibration
open P037IncomingAuxiliary

variable (n : ℕ) [NeZero n]

theorem linearAction_ball (k : ZMod n) (p : incomingCapBall) :
    originalLinearAction n k p.val =
      ((P026GG28CapAssociated.incomingAction n (NeZero.pos n)).act k p).val := by
  have h : Semiconj (Subtype.val : incomingCapBall → E4)
      (incomingMetricDeck n 1)
      (incomingMetricRotationIsometry (deckCircle n 1)) := fun _ => rfl
  change linearIterate
    (incomingMetricRotationIsometry (deckCircle n 1)).toContinuousLinearEquiv k.val p.val = _
  rw [linearIterate_value]
  calc
    _ = (((incomingMetricDeck n 1)^[k.val]) p).val :=
      (h.iterate_right k.val p).symm
    _ = _ := by rw [incomingMetricDeck_iterate]; rfl

theorem linearAction_projection (k : ZMod n) (z : E4) :
    incomingNativeCover n (originalLinearAction n k z)=incomingNativeCover n z := by
  have h : Semiconj (incomingNativeCover n)
      (incomingMetricRotationIsometry (deckCircle n 1)) id :=
    incomingNativeCover_original_deck n (NeZero.pos n) 1
  change incomingNativeCover n (linearIterate
    (incomingMetricRotationIsometry (deckCircle n 1)).toContinuousLinearEquiv k.val z)=_
  rw [linearIterate_value]
  simpa using h.iterate_right k.val z

theorem full_fibre (z w : E4) :
    incomingNativeCover n z=incomingNativeCover n w ↔
      ∃ k : ZMod n, originalLinearAction n k z=w := by
  constructor
  · intro hzw
    let c : ℝ := 1+‖z‖+‖w‖
    have hc : 0<c := by dsimp [c]; positivity
    have hzi : ‖c⁻¹ • z‖ < 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
      rw [inv_mul_eq_div,div_lt_one hc]
      dsimp [c]
      linarith [norm_nonneg w]
    have hwi : ‖c⁻¹ • w‖ < 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
      rw [inv_mul_eq_div,div_lt_one hc]
      dsimp [c]
      linarith [norm_nonneg z]
    let p : incomingCapBall := ⟨c⁻¹ • z,by
      change c⁻¹ • z ∈ Metric.ball (0 : E4) 1
      simpa only [Metric.mem_ball,dist_zero_right] using hzi⟩
    let q : incomingCapBall := ⟨c⁻¹ • w,by
      change c⁻¹ • w ∈ Metric.ball (0 : E4) 1
      simpa only [Metric.mem_ball,dist_zero_right] using hwi⟩
    have hpq : incomingNativeBallMap n q=incomingNativeBallMap n p := by
      apply Subtype.ext
      change incomingNativeCover n (c⁻¹ • w)=incomingNativeCover n (c⁻¹ • z)
      rw [incomingNativeCover_nonneg_smul n _ (inv_pos.mpr hc).le,
        incomingNativeCover_nonneg_smul n _ (inv_pos.mpr hc).le,hzw]
    obtain ⟨k,hk⟩ := P026GG28CapAssociated.incomingAction_fibre n (NeZero.pos n) p q hpq
    have he : originalLinearAction n k (c⁻¹ • z)=c⁻¹ • w :=
      (linearAction_ball n k p).trans (congrArg Subtype.val hk)
    refine ⟨k,?_⟩
    have he' := congrArg (fun v : E4 => c • v) he
    simpa only [map_smul,smul_smul,mul_inv_cancel₀ hc.ne',one_smul] using he'
  · rintro ⟨k,rfl⟩
    exact (linearAction_projection n k z).symm

theorem cover_isOpenMap : IsOpenMap (incomingNativeCover n) := by
  have hq := (incomingNativeCover_isClosedMap n).isQuotientMap
    (incomingNativeCover_continuous n) (incomingNativeCover_surjective n (NeZero.pos n))
  intro U hU
  apply hq.isCoinducing.isOpen_preimage.mp
  have he : incomingNativeCover n ⁻¹' (incomingNativeCover n '' U) =
      ⋃ k : ZMod n, originalLinearAction n k '' U := by
    ext z
    constructor
    · rintro ⟨w,hw,h⟩
      obtain ⟨k,hk⟩ := (full_fibre n w z).mp h
      exact mem_iUnion.mpr ⟨k,⟨w,hw,hk⟩⟩
    · intro hz
      obtain ⟨k,w,hw,rfl⟩ := mem_iUnion.mp hz
      exact ⟨w,hw,(linearAction_projection n k w).symm⟩
  rw [he]
  exact isOpen_iUnion (fun k => (originalLinearAction n k).toHomeomorph.isOpenMap U hU)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def projection (z : NativeE 4) : ActualIncomingNativeCap x d :=
  (radialHomeomorph x d).symm (incomingNativeCover n z)

theorem projection_continuous : Continuous (projection n x d) :=
  (radialHomeomorph x d).symm.continuous.comp (incomingNativeCover_continuous n)

theorem projection_open : IsOpenMap (projection n x d) :=
  (radialHomeomorph x d).symm.isOpenMap.comp (cover_isOpenMap n)

theorem projection_surjective : Surjective (projection n x d) :=
  (radialHomeomorph x d).symm.surjective.comp
    (incomingNativeCover_surjective n (NeZero.pos n))

theorem projection_deck (k : ZMod n) (z : E4) :
    projection n x d (originalLinearAction n k z)=projection n x d z :=
  congrArg (radialHomeomorph x d).symm (linearAction_projection n k z)

theorem projection_fibres (z w : E4) :
    projection n x d z=projection n x d w ↔
      ∃ k : ZMod n, originalLinearAction n k z=w := by
  exact (radialHomeomorph x d).symm.injective.eq_iff.trans (full_fibre n z w)

theorem projection_original (p : ActualIncomingNativeCap x d) :
    projection n x d (radialHomeomorph x d p)=physicalProjection x d n p := rfl

#print axioms full_fibre
#print axioms cover_isOpenMap
#print axioms projection_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalProjection
