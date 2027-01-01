import GG40ActualOutgoingClosedRadialLiftSelection
import P015SameOutgoingCollarMeasure

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Topology MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedTopology
open SourceActualCapSphereCoordinates SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01 Geometry.GG41Original
open Geometry.GG41OutgoingPhysicalMeasure
open KnotHolonomy.Family.KnotComplement

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (β : ℝ) (hβ : β ≤ capAttachmentWidth x d)

/-- Both original carriers and the positive raw time are literal aliases,
so no homeomorphism or measure transport has to be chosen. -/
theorem actualGG40P015Boundary_is_literal :
    OutgoingBoundary x d n = originalFullBoundary x d n := rfl

def actualGG40P015ClosedInput (z : OutgoingBoundary x d n × outgoingSmallTime β) :
    OriginalClosedNativeBoundaryBand x d n :=
  (z.1,⟨z.2.val,z.2.property.1.le,(z.2.property.2.trans_le hβ).le⟩)

def actualGG40P015WindowCap (z : OutgoingBoundary x d n × outgoingSmallTime β) :
    CapFilledCarrier x d n :=
  originalClosedNativeCapFamily x d n (actualGG40P015ClosedInput x d n β hβ z)

private theorem actualGG40P015WindowCap_project (hn : 0 < n)
    (z : OutgoingBoundary x d n × outgoingSmallTime β) :
    (capBranchedProjection x d n (actualGG40P015WindowCap x d n β hβ z)).val =
      (capAttachmentCapPoint x d (z.1.val.2,outgoingSmallTimeToAttachment x d β hβ z.2)).val := by
  change (capBranchedProjection x d n
    (originalClosedNativeCapFamily x d n (actualGG40P015ClosedInput x d n β hβ z))).val = _
  rw [originalClosedNativeCapFamily_same_original x d n hn
    (actualGG40P015ClosedInput x d n β hβ z) z.2.property.1
    (z.2.property.2.trans_le hβ)]
  exact (actualFullCollarHomeomorph x d n hn
    (z.1,outgoingSmallTimeToAttachment x d β hβ z.2)).property

/-- P015's regular branch is the *same* radial lift from the native boundary
anchor; its endpoint agrees with CP004B on every sheet, including the divisor. -/
theorem actualGG40P015Accepted_eq_cp004b (hn : 0 < n)
    (z : OutgoingBoundary x d n × outgoingSmallTime β) :
    outgoingAcceptedProductCap x d n β hβ z = actualGG40P015WindowCap x d n β hβ z := by
  classical
  let s : OriginalClosedCapTime x d := (actualGG40P015ClosedInput x d n β hβ z).2
  let t := outgoingSmallTimeToAttachment x d β hβ z.2
  by_cases haxis : z.1.val.2 ∈ range d.representative
  · have hP : (capBranchedProjection x d n (outgoingAcceptedProductCap x d n β hβ z)).val =
        (capAttachmentCapPoint x d (z.1.val.2,t)).val :=
      congrArg Subtype.val (outgoingAcceptedProductCap_projection x d n β hβ z)
    have hdiv :
        (capBranchedProjection x d n (outgoingAcceptedProductCap x d n β hβ z)).val ∈
          sourceCapDivisor x d := by
      rw [hP]
      exact outgoingCapPoint_axis x d (z.1.val.2,t) haxis
    exact capProjection_axis_fiber_unique x d n _ _ hdiv
      (hP.trans (actualGG40P015WindowCap_project x d n β hβ hn z).symm)
  · let y : OutgoingRegularBoundary x d n := ⟨z.1,haxis⟩
    let v : Geometry.GG22.ActualBoundaryCover x d n := (outgoingRegularBoundaryEquiv x d n).symm y
    let q := outgoingRegularInitialReorder x d n (v,t)
    let cov := capCyclicCoverProjection_isCovering x d n
    let H := actualCollarToBoundary x d
    let L := Geometry.GG41CoverTransport.liftedHomotopy (capCyclicCoverProjection x d n) cov H
    let J : C(unitInterval,CapCyclicComplementCover x d n) :=
      L.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ q))
    let A : C(unitInterval,CapFilledCarrier x d n) :=
      ⟨fun u => capCoverInclusion x d n (J u),(capCoverInclusion_continuous x d n).comp J.continuous⟩
    have hF : capCoverInclusion x d n v.val.1 = z.1.val.1 := by
      exact congrArg (fun b : OutgoingRegularBoundary x d n => b.val.val.1)
        ((outgoingRegularBoundaryEquiv x d n).apply_symm_apply y)
    have hA0 : A (0:unitInterval) = z.1.val.1 := by
      change capCoverInclusion x d n (L ((0:unitInterval),q)) = _
      rw [show L ((0:unitInterval),q) = q.val.2 from
        Geometry.GG41CoverTransport.liftedHomotopy_zero (capCyclicCoverProjection x d n) cov H q]
      exact hF
    have hAπ (u : unitInterval) :
        capBranchedProjection x d n (A u) = originalClosedCapTrace x d (u,(z.1.val.2,s)) := by
      apply Subtype.ext
      change (capCyclicCoverProjection x d n (L (u,q))).val.val =
        capSphereTimeMap x d (z.1.val.2,(u:ℝ)*z.2.val)
      rw [show capCyclicCoverProjection x d n (L (u,q)) = H (u,q.val.1) from
        Geometry.GG41CoverTransport.liftedHomotopy_projection
          (capCyclicCoverProjection x d n) cov H u q]
      change capSphereTimeMap x d (v.val.2.val,(u:ℝ)*z.2.val) = _
      rw [show v.val.2.val = z.1.val.2 from outgoingRegularBoundaryEquiv_symm_base x d n y]
    have hA1 : outgoingAcceptedProductCap x d n β hβ z = A (1:unitInterval) := by
      unfold outgoingAcceptedProductCap outgoingFullProductMap
      rw [dif_neg haxis]
      rfl
    exact hA1.trans (originalClosedNativeRadialLift_terminal_eq x d n z.1 s A hA0 hAπ)

/-- The original raw attachment clock is 2−t on the actual inward signed
piece, t=−s. This is not an independently scaled or negated cap clock. -/
theorem actualGG40P015Clock_signed (s : outgoingSmallTime β) :
    (capAttachmentShift x d (outgoingSmallTimeToAttachment x d β hβ s)).val =
      (2:ℝ) - (-s.val) := by
  change (2:ℝ) + s.val = _
  rw [sub_neg_eq_add]

universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

include hS in
/-- Original cap sigma on the actual CP004B positive window, exactly the
audited P015 same-B product, without an assumed hσ or changed width. -/
theorem actualGG40P015WindowCap_measure :
    Measure.map (actualGG40P015WindowCap x d n B.gamma B.gamma_lt_width.le)
      ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod
        (outgoingAcceptedRawTimeMeasure B.gamma)) =
    B.sigma.restrict (range (actualGG40P015WindowCap x d n B.gamma B.gamma_lt_width.le)) := by
  have h :
      outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le =
        actualGG40P015WindowCap x d n B.gamma B.gamma_lt_width.le :=
    funext (actualGG40P015Accepted_eq_cp004b x d n B.gamma B.gamma_lt_width.le hn)
  rw [← h]
  exact sameOutgoingMetricVolume_product_pushforward x d n S hn anchor B hS

#print axioms actualGG40P015Boundary_is_literal
#print axioms actualGG40P015Accepted_eq_cp004b
#print axioms actualGG40P015Clock_signed
#print axioms actualGG40P015WindowCap_measure
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
