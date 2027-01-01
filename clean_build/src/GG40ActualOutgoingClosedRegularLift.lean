import GG40ActualOutgoingAuxiliaryNative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedTopology
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01
open KnotHolonomy.Family.KnotComplement

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

abbrev OriginalClosedCapTime := Icc (0 : ℝ) (capAttachmentWidth x d)
abbrev OriginalClosedCapBase := UnitS3 × OriginalClosedCapTime x d

def originalClosedTraceValue (p : unitInterval × OriginalClosedCapBase x d) : E4 :=
  capSphereTimeMap x d (p.2.1,(p.1:ℝ)*p.2.2.val)

theorem originalClosedTraceValue_continuous :
    Continuous (originalClosedTraceValue x d) :=
  (capSphereTimeMap_contMDiff x d).continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))

theorem originalCapSphereFlow_zero (y : UnitS3) :
    capSphereTimeMap x d (y,(0:ℝ)) = y.val := by
  change capFlow x d _ 0 = _
  exact (actualCapSphereFlowData x d).zero ↑(y, 0).1

private theorem originalClosedTrace_time_positive_bound
    (p : unitInterval × OriginalClosedCapBase x d) (h0 : (p.1:ℝ)*p.2.2.val ≠ 0) :
    0 < (p.1:ℝ)*p.2.2.val ∧ (p.1:ℝ)*p.2.2.val < capFlowWidth x d := by
  have nneg := mul_nonneg p.1.property.1 p.2.2.property.1
  have hle := mul_le_of_le_one_left p.2.2.property.1 p.1.property.2
  exact ⟨lt_of_le_of_ne nneg h0.symm,(hle.trans p.2.2.property.2).trans_lt
    (capAttachmentWidth_lt x d)⟩

theorem originalClosedTraceValue_in_cap
    (p : unitInterval × OriginalClosedCapBase x d) :
    originalClosedTraceValue x d p ∈ closedBall (0:E4) 1 := by
  by_cases h0 : (p.1:ℝ)*p.2.2.val = 0
  · unfold originalClosedTraceValue
    rw [h0,originalCapSphereFlow_zero]
    exact sphere_subset_closedBall p.2.1.property
  · let q : capInteriorParameterOpen x d :=
      ⟨(p.2.1,(p.1:ℝ)*p.2.2.val),originalClosedTrace_time_positive_bound x d p h0⟩
    exact ball_subset_closedBall
      (capInteriorCollar_inside_ball x d (capInteriorCollarDiffeomorph x d q))

theorem originalClosedTraceValue_off_divisor
    (p : unitInterval × OriginalClosedCapBase x d)
    (hreg : p.2.1 ∉ range d.representative) :
    originalClosedTraceValue x d p ∉ sourceCapDivisor x d := by
  by_cases h0 : (p.1:ℝ)*p.2.2.val = 0
  · unfold originalClosedTraceValue
    rw [h0,originalCapSphereFlow_zero]
    exact (sourceCapBoundaryInclusion x d ⟨p.2.1,hreg⟩).property
  · let q : capInteriorParameterOpen x d :=
      ⟨(p.2.1,(p.1:ℝ)*p.2.2.val),originalClosedTrace_time_positive_bound x d p h0⟩
    intro e
    exact hreg ((capInteriorCollar_divisor_iff x d q).mp e)

def originalClosedCapTrace : C(unitInterval × OriginalClosedCapBase x d, ClosedBall4) :=
  ⟨fun p => ⟨originalClosedTraceValue x d p,originalClosedTraceValue_in_cap x d p⟩,
    (originalClosedTraceValue_continuous x d).subtype_mk _⟩

abbrev OriginalRegularNativeBoundary :=
  {y : originalFullBoundary x d n // y.val.2 ∉ range d.representative}

abbrev ActualClosedRegularCapBase :=
  OriginalRegularNativeBoundary x d n × OriginalClosedCapTime x d

private def closedRegularForget (p : unitInterval × ActualClosedRegularCapBase x d n) :
    unitInterval × OriginalClosedCapBase x d :=
  (p.1,(p.2.1.val.val.2,p.2.2))

private theorem closedRegularForget_continuous :
    Continuous (closedRegularForget x d n) :=
  continuous_fst.prodMk
    ((continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).prodMk
         (continuous_snd.comp continuous_snd))

def originalClosedRegularCapTrace :
    C(unitInterval × ActualClosedRegularCapBase x d n, SourceCapComplement x d) :=
  ⟨fun p => ⟨originalClosedCapTrace x d (closedRegularForget x d n p),
      originalClosedTraceValue_off_divisor x d (closedRegularForget x d n p) p.2.1.property⟩,
    ((originalClosedCapTrace x d).continuous.comp (closedRegularForget_continuous x d n)).subtype_mk _⟩

private theorem originalRegularBoundary_not_branch (y : OriginalRegularNativeBoundary x d n) :
    y.val.val.1 ∉ range (capBranchInclusion x d n) := by
  intro hr
  have h := (capBranchedProjection_divisor_iff x d n y.val.val.1).mpr hr
  have eq : (capBranchedProjection x d n y.val.val.1).val = y.val.val.2.val := y.val.property
  rw [eq] at h
  exact y.property ((sphereKnot_divisor x d y.val.val.2).mp h)

def originalClosedRegularInitial : C(ActualClosedRegularCapBase x d n, CapCyclicComplementCover x d n) :=
  ⟨fun z => capUnfill x d n z.1.val.val.1 (originalRegularBoundary_not_branch x d n z.1),
    capUnfill_cont x d n _ (continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst))) (fun z =>
        originalRegularBoundary_not_branch x d n z.1)⟩

theorem originalClosedRegularInitial_is_boundary (z : ActualClosedRegularCapBase x d n) :
    capCoverInclusion x d n (originalClosedRegularInitial x d n z) = z.1.val.val.1 :=
  capUnfill_read x d n _ _

theorem originalClosedRegularCapTrace_zero (z : ActualClosedRegularCapBase x d n) :
    originalClosedRegularCapTrace x d n (0,z) =
      capCyclicCoverProjection x d n (originalClosedRegularInitial x d n z) := by
  have hh := congrArg (fun a : CapFilledCarrier x d n => (capBranchedProjection x d n a).val)
    (originalClosedRegularInitial_is_boundary x d n z)
  change (capCyclicCoverProjection x d n (originalClosedRegularInitial x d n z)).val.val =
    (capBranchedProjection x d n z.1.val.val.1).val at hh
  apply Subtype.ext
  apply Subtype.ext
  change capSphereTimeMap x d (z.1.val.val.2,(0:ℝ)*z.2.val) =
    (capCyclicCoverProjection x d n (originalClosedRegularInitial x d n z)).val.val
  rw [zero_mul,originalCapSphereFlow_zero]
  exact z.1.val.property.symm.trans hh.symm

def originalClosedRegularActualLift :
    C(unitInterval × ActualClosedRegularCapBase x d n, CapCyclicComplementCover x d n) :=
  (capCyclicCoverProjection_isCovering x d n).liftHomotopy
    (originalClosedRegularCapTrace x d n) (originalClosedRegularInitial x d n)
    (originalClosedRegularCapTrace_zero x d n)

theorem originalClosedRegularActualLift_proj (p : unitInterval × ActualClosedRegularCapBase x d n) :
    capCyclicCoverProjection x d n (originalClosedRegularActualLift x d n p) =
      originalClosedRegularCapTrace x d n p := by
  let cov := capCyclicCoverProjection_isCovering x d n
  have h := cov.liftHomotopy_lifts (originalClosedRegularCapTrace x d n)
    (originalClosedRegularInitial x d n) (originalClosedRegularCapTrace_zero x d n)
  first
  | exact h p
  | exact congrFun h p
  | exact DFunLike.congr_fun h p

def originalClosedRegularEnd :
    C(ActualClosedRegularCapBase x d n, CapCyclicComplementCover x d n) :=
  (originalClosedRegularActualLift x d n).comp
    ((ContinuousMap.const _ (1:unitInterval)).prodMk (ContinuousMap.id _))

theorem originalClosedRegularEnd_proj (p : ActualClosedRegularCapBase x d n) :
    capCyclicCoverProjection x d n (originalClosedRegularEnd x d n p) =
      originalClosedRegularCapTrace x d n (1,p) :=
  originalClosedRegularActualLift_proj x d n (1,p)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.OriginalClosedCapTime
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.OriginalClosedCapBase
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedTraceValue
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedTraceValue_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalCapSphereFlow_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedTraceValue_in_cap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedTraceValue_off_divisor
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedCapTrace
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.OriginalRegularNativeBoundary
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.ActualClosedRegularCapBase
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularCapTrace
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularInitial
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularInitial_is_boundary
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularCapTrace_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularActualLift
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularActualLift_proj
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularEnd
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalClosedRegularEnd_proj
