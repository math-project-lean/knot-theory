import P037SignedNativeBundle
import P026GG28MixedIncomingLie
import P026GG28MixedPhysicalOutgoing

/-! Equality of the new flat initial-fibre reference with the original
physical reference in every true tangent direction on the two actual frame
windows. The variable-section identity is proved by differentiation, rather
than assumed as a frame or flatness input. Late hReduction remains an input
only to the incoming original frame at its original position. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
open Set Function Filter
open scoped ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat

section Calculus
universe u v w
variable {E : Type u} {V : Type v} {W : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A proved parallel frame intertwines the actual variable-section
covariant derivative and the literal flat derivative. -/
theorem flatFrame_intertwines (J : E → V →L[ℝ] W) (p w : E)
    (hJ : DifferentiableAt ℝ J p) (Gamma : E → W →L[ℝ] W)
    (parallel : ∀ v : V,
      fderiv ℝ (fun y => J y v) p w + Gamma w (J p v) = 0)
    (s : E → V) (hs : DifferentiableAt ℝ s p) :
    fderiv ℝ (fun y => J y (s y)) p w + Gamma w (J p (s p)) =
      J p (fderiv ℝ s p w) := by
  rw [fderiv_clm_apply hJ hs]
  have hconstant := parallel (s p)
  rw [fderiv_clm_apply hJ (differentiableAt_const (s p))] at hconstant
  have hz : fderiv ℝ (fun _ : E => s p) p = 0 := (hasFDerivAt_const (s p) p).fderiv
  rw [hz] at hconstant
  change J p 0 + (fderiv ℝ J p w) (s p) + Gamma w (J p (s p)) = 0 at hconstant
  simp only [map_zero, zero_add] at hconstant
  change J p (fderiv ℝ s p w) + (fderiv ℝ J p w) (s p) + Gamma w (J p (s p)) = _
  rw [add_assoc, hconstant, add_zero]

end Calculus

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open GG01 GG13 GG16 GG17 GG25Canonical GG26CanonicalFibre
open P026GG28MixedPhysical P012Original Window812
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualTwoCapAdjointParallelGauge SourceActualTwoCapEndFrameSmooth SourceActualTwoCapEndFrame
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)

/-- Exact outgoing original reference equality, including all four tangent
slots and arbitrary variable coefficient sections. -/
theorem outgoing_actual_reference_intertwines
    (T : TruePhysicalFrameChart x d S hS hAb anchor) (t : Model 4)
    (ht : t ∈ outgoingSource x d S hS hAb anchor T)
    (sectionV : Model 4 → V S hS hAb anchor)
    (hsection : DifferentiableAt ℝ sectionV t) (w : Model 4) :
    fderiv ℝ (fun y => outgoingOperator x d S hS hAb anchor T y (sectionV y)) t w +
      actualReferenceCoverCoefficients S hS T.p t w
        (outgoingOperator x d S hS hAb anchor T t (sectionV t)) =
      outgoingIsometry x d S hS hAb anchor T t ht (fderiv ℝ sectionV t w) := by
  exact flatFrame_intertwines (outgoingOperator x d S hS hAb anchor T) t w
    (((outgoingOperator_smooth x d S hS hAb anchor T).contDiffAt
      ((outgoingSource_open x d S hS hAb anchor T).mem_nhds ht)).differentiableAt (by simp))
    (actualReferenceCoverCoefficients S hS T.p t)
    (fun v => outgoingOperator_all_slots x d S hS hAb anchor T t ht w v)
    sectionV hsection

/-- Exact incoming original reference equality with the actual late
ReductionEndCondition, original native full-axis frame and all tangent slots. -/
theorem incoming_actual_reference_intertwines
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (s : Completion.Surface d.disk) {a : axisPlane} {delta : ℝ}
    {L : C(axisBox a delta, IncomingNativeFilledSeam x d n)}
    (D : P012IncomingAxisFrame x d S hS anchor hR hAb s a delta L)
    (t : Model 4) (ht : t ∈ Metric.ball (a : Model 4) D.radius)
    (sectionV : Model 4 → V S hS hAb anchor)
    (hsection : DifferentiableAt ℝ sectionV t) (w : Model 4) :
    fderiv ℝ (fun y => incomingOperator x d S hS hAb anchor hR s D y (sectionV y)) t w +
      referenceCoverCoefficients S hS s t w
        (incomingOperator x d S hS hAb anchor hR s D t (sectionV t)) =
      incomingIsometry x d S hS hAb anchor hR s D t ht (fderiv ℝ sectionV t w) := by
  exact flatFrame_intertwines (incomingOperator x d S hS hAb anchor hR s D) t w
    (((incomingOperator_smooth x d S hS hAb anchor hR s D).contDiffAt
      (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by simp))
    (referenceCoverCoefficients S hS s t)
    (fun v => incomingOperator_all_slots x d S hS hAb anchor hR s D t ht w v)
    sectionV hsection

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
