import P037OutgoingBandSourceFibre
import KnotHolonomy.ContractRevision20261125.P003.BoundaryEndColour

/- Read exact original incoming axis APIs during this necessary native
verification; these commands add no declarations or assumptions. -/
open Lean Elab Command in
run_cmd do
  for n in #[
    `KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallParameter001.incomingRootSphereVector_axis,
    `KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallParameter001.incomingRootSphereVector_branch,
    `KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallParameter001.incomingRootSphereVector_normal,
    `KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001.incomingNativeCover_fixes_axis,
    `KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001.incomingNormalRotation_fixes_axis] do
    if (← getEnv).contains n then
      elabCommand (← `(command| #check $(mkIdent n)))
    else
      logInfo m!"REQUESTED_AXIS_REFERENCE_MISSING {n}"

/- Original module P053OriginalDeepEndFibre; source SHA256 5ff70ce6f4bdf5f1dce23c0d7f5474f7e37d950333a28ce264fb00c5e101fa3e. -/
/-! The actual original product-end fibre at every positive outward time.
The fixed band frame supplies its original initial fibre once. Transport
in time uses only the literal original end colour frame, so its end-frame
coefficient is independent of time. The band parameter is not extended
beyond its actual domain. No flatness or Sobolev estimate is asserted here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open Geometry.GG41Original Geometry.GG26CanonicalFibre
open P037OriginalProduct P037OriginalFlat P037SameWitness P037BandPoints
open KnotHolonomy.ContractRevision20261125.P003 BoundaryEndColour
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)



private theorem half_mem_band (gamma : ℝ) (hgamma : 0 < gamma) :
    gamma / 2 ∈ Ioo (gamma / 3) (2 * gamma / 3) := by
  constructor <;> linarith

def referenceOffset : BandOffset w.B.gamma :=
  ⟨w.B.gamma / 2, half_mem_band w.B.gamma w.B.gamma_pos⟩

def incomingColour (p : Complement unknotRepresentative × Completion.PositiveTime) :
    Fiber S.bundle (incomingSourcePoint x d n S p) ≃ₗᵢ[ℝ] HilbertSU2 :=
  endColour S.bundle false p.2 (incomingNativeBoundaryMap n p.1)

def outgoingColour (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) :
    Fiber S.bundle (outgoingSourcePoint x d n S p) ≃ₗᵢ[ℝ] HilbertSU2 :=
  endColour S.bundle true p.2 (outgoingRegularBoundarySphere x d n p.1)

def incomingReference (hR : ReductionEndCondition S.bundle S.normalReduction)
    (y : Complement unknotRepresentative) :
    InitialFibre x d S hS hAb anchor ≃ₗᵢ[ℝ] HilbertSU2 :=
  (incomingRegularBandFibre x d n S hn anchor w hS hAb hR y
      (referenceOffset x d n S hn anchor w)).trans
    (incomingColour x d n S (y,bandPositiveTime x d n S hn anchor w
      (referenceOffset x d n S hn anchor w)))

def incomingFibre (hR : ReductionEndCondition S.bundle S.normalReduction)
    (y : Complement unknotRepresentative) (t : Completion.PositiveTime) :
    InitialFibre x d S hS hAb anchor ≃ₗᵢ[ℝ] Fiber S.bundle (incomingSourcePoint x d n S (y,t)) :=
  (incomingReference x d n S hn anchor w hS hAb hR y).trans
    (incomingColour x d n S (y,t)).symm

def outgoingReference (y : outgoingRegularBoundaryOpen x d n) :
    InitialFibre x d S hS hAb anchor ≃ₗᵢ[ℝ] HilbertSU2 :=
  (outgoingRegularBandFibre x d n S hn anchor w hS hAb y
      (referenceOffset x d n S hn anchor w)).trans
    (outgoingColour x d n S (y,bandPositiveTime x d n S hn anchor w
      (referenceOffset x d n S hn anchor w)))

def outgoingFibre (y : outgoingRegularBoundaryOpen x d n) (t : Completion.PositiveTime) :
    InitialFibre x d S hS hAb anchor ≃ₗᵢ[ℝ] Fiber S.bundle (outgoingSourcePoint x d n S (y,t)) :=
  (outgoingReference x d n S hn anchor w hS hAb y).trans
    (outgoingColour x d n S (y,t)).symm

theorem incoming_reference_eq (hR : ReductionEndCondition S.bundle S.normalReduction)
    (y : Complement unknotRepresentative) :
    incomingReference x d n S hn anchor w hS hAb hR y =
      (incomingRegularBandFibre x d n S hn anchor w hS hAb hR y
          (referenceOffset x d n S hn anchor w)).trans
        (incomingColour x d n S (y,bandPositiveTime x d n S hn anchor w
          (referenceOffset x d n S hn anchor w))) := rfl


theorem incoming_reference_apply (hR : ReductionEndCondition S.bundle S.normalReduction)
    (y : Complement unknotRepresentative) (v : InitialFibre x d S hS hAb anchor) :
    incomingReference x d n S hn anchor w hS hAb hR y v =
      incomingColour x d n S (y,bandPositiveTime x d n S hn anchor w
        (referenceOffset x d n S hn anchor w))
        (incomingRegularBandFibre x d n S hn anchor w hS hAb hR y
          (referenceOffset x d n S hn anchor w) v) := by
  rw [incoming_reference_eq]
  exact LinearIsometryEquiv.trans_apply
    (incomingRegularBandFibre x d n S hn anchor w hS hAb hR y
      (referenceOffset x d n S hn anchor w))
    (incomingColour x d n S (y,bandPositiveTime x d n S hn anchor w
      (referenceOffset x d n S hn anchor w))) v

theorem outgoing_reference_apply (y : outgoingRegularBoundaryOpen x d n)
    (v : InitialFibre x d S hS hAb anchor) :
    outgoingReference x d n S hn anchor w hS hAb y v =
      outgoingColour x d n S (y,bandPositiveTime x d n S hn anchor w
        (referenceOffset x d n S hn anchor w))
        (outgoingRegularBandFibre x d n S hn anchor w hS hAb y
          (referenceOffset x d n S hn anchor w) v) :=
  LinearIsometryEquiv.trans_apply
    (outgoingRegularBandFibre x d n S hn anchor w hS hAb y
      (referenceOffset x d n S hn anchor w))
    (outgoingColour x d n S (y,bandPositiveTime x d n S hn anchor w
      (referenceOffset x d n S hn anchor w))) v

theorem incoming_coefficient_reference
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (y : Complement unknotRepresentative) (t : Completion.PositiveTime)
    (v : InitialFibre x d S hS hAb anchor) :
    incomingColour x d n S (y,t) (incomingFibre x d n S hn anchor w hS hAb hR y t v) =
      incomingReference x d n S hn anchor w hS hAb hR y v :=
  (incomingColour x d n S (y,t)).apply_symm_apply _

theorem outgoing_coefficient_reference (y : outgoingRegularBoundaryOpen x d n)
    (t : Completion.PositiveTime) (v : InitialFibre x d S hS hAb anchor) :
    outgoingColour x d n S (y,t) (outgoingFibre x d n S hn anchor w hS hAb y t v) =
      outgoingReference x d n S hn anchor w hS hAb y v :=
  (outgoingColour x d n S (y,t)).apply_symm_apply _

theorem incoming_coefficient_stationary
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (y : Complement unknotRepresentative) (t : Completion.PositiveTime)
    (v : InitialFibre x d S hS hAb anchor) :
    incomingColour x d n S (y,t) (incomingFibre x d n S hn anchor w hS hAb hR y t v) =
      incomingColour x d n S (y,bandPositiveTime x d n S hn anchor w
        (referenceOffset x d n S hn anchor w))
        (incomingRegularBandFibre x d n S hn anchor w hS hAb hR y
          (referenceOffset x d n S hn anchor w) v) :=
  (incoming_coefficient_reference x d n S hn anchor w hS hAb hR y t v).trans
    (incoming_reference_apply x d n S hn anchor w hS hAb hR y v)

theorem outgoing_coefficient_stationary
    (y : outgoingRegularBoundaryOpen x d n) (t : Completion.PositiveTime)
    (v : InitialFibre x d S hS hAb anchor) :
    outgoingColour x d n S (y,t) (outgoingFibre x d n S hn anchor w hS hAb y t v) =
      outgoingColour x d n S (y,bandPositiveTime x d n S hn anchor w
        (referenceOffset x d n S hn anchor w))
        (outgoingRegularBandFibre x d n S hn anchor w hS hAb y
          (referenceOffset x d n S hn anchor w) v) :=
  (outgoing_coefficient_reference x d n S hn anchor w hS hAb y t v).trans
    (outgoing_reference_apply x d n S hn anchor w hS hAb y v)

theorem incoming_at_reference (hR : ReductionEndCondition S.bundle S.normalReduction)
    (y : Complement unknotRepresentative) (v : InitialFibre x d S hS hAb anchor) :
    incomingFibre x d n S hn anchor w hS hAb hR y
      (bandPositiveTime x d n S hn anchor w (referenceOffset x d n S hn anchor w)) v =
      incomingRegularBandFibre x d n S hn anchor w hS hAb hR y
        (referenceOffset x d n S hn anchor w) v := by
  apply (incomingColour x d n S (y,bandPositiveTime x d n S hn anchor w
    (referenceOffset x d n S hn anchor w))).injective
  exact incoming_coefficient_stationary x d n S hn anchor w hS hAb hR y _ v

theorem outgoing_at_reference (y : outgoingRegularBoundaryOpen x d n)
    (v : InitialFibre x d S hS hAb anchor) :
    outgoingFibre x d n S hn anchor w hS hAb y
      (bandPositiveTime x d n S hn anchor w (referenceOffset x d n S hn anchor w)) v =
      outgoingRegularBandFibre x d n S hn anchor w hS hAb y
        (referenceOffset x d n S hn anchor w) v := by
  apply (outgoingColour x d n S (y,bandPositiveTime x d n S hn anchor w
    (referenceOffset x d n S hn anchor w))).injective
  exact outgoing_coefficient_stationary x d n S hn anchor w hS hAb y _ v

#print axioms incomingFibre
#print axioms outgoingFibre
#print axioms incoming_coefficient_stationary
#print axioms outgoing_coefficient_stationary
#print axioms incoming_at_reference
#print axioms outgoing_at_reference
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalDeepEnd
end

/- Original module P053OriginalEndProductReadback; source SHA256 7ceadfe9107a7081d70eda40a5aa4f1365e4e079e66773f721eed091b03c4fd3. -/
/-! Literal end-domain, boundary and clock readback for the original
physical product posting. The result applies to every positive time; the
later connection equation separately requires time greater than one. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalEndFull
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open NativeProductEndSmoothOneForm NativeProductEndCoordinateChart
open NativeEndHilbertAlongMap
open KnotHolonomy.ContractRevision20261109.SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameSmooth SourceActualCapAttachment SourceActualTwoCapComplement
universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem productPoint_mem (side : Bool)
    (p : Complement (endKnot (K := K) side) × Completion.PositiveTime) :
    (nativeProductEndPoint G side p).val ∈ actualEndOpen G side :=
  (actualEndDiffeomorph G side (p.1.val,p.2)).property

theorem productPoint_parameter (side : Bool) (a : physicalEndOpen G side)
    (p : Complement (endKnot (K := K) side) × Completion.PositiveTime) :
    endParameter G side a (nativeProductEndPoint G side p) = (p.1.val,p.2) := by
  apply (actualEndDiffeomorph G side).injective
  apply Subtype.ext
  exact endParameter_base G side a (nativeProductEndPoint G side p)
    (productPoint_mem G side p)

theorem productPoint_boundary (side : Bool) (a : physicalEndOpen G side)
    (p : Complement (endKnot (K := K) side) × Completion.PositiveTime) :
    endBoundary G side a (nativeProductEndPoint G side p) = p.1 := by
  apply Subtype.ext
  rw [endBoundary_eq G side a (nativeProductEndPoint G side p)
    (productPoint_mem G side p)]
  exact congrArg Prod.fst (productPoint_parameter G side a p)

theorem productPoint_clock (side : Bool)
    (p : Complement (endKnot (K := K) side) × Completion.PositiveTime) :
    PositiveWeightSupply.actualAttachedTime d (nativeProductEndPoint G side p).val = p.2.val := by
  change PositiveWeightSupply.actualAttachedTime d
    (ASDGeometry.openEndMap (d := d) side (p.1.val,p.2)) = p.2.val
  rw [PositiveWeightSupply.actualAttachedTime_openEnd_all]

#print axioms productPoint_mem
#print axioms productPoint_parameter
#print axioms productPoint_boundary
#print axioms productPoint_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalEndFull
end

/- Original module P053IncomingBandParameterReadback; source SHA256 6500f61941f44a37749633baec59eedf7520bba43d8ce682174e0b349e8517ac. -/
/-! The stored original incoming seam has exactly its original native
boundary point and attachment clock.  This reads the actual P015 lift;
it does not choose a new collar parameter. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingAttachment001 SourceActualIncomingBallNative001
open SourceActualIncomingRadialProjection001 SourceActualTwoCapComplement
open Geometry.GG01 Geometry.GG02 Geometry.GG41 Geometry.GG41Original Window812
open Geometry.GG02.Incoming809 Incoming809
open SourceActualIncomingUnknotCollar001
open P037OriginalProduct P037OriginalFlat P037SameWitness P037BandPoints
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]


theorem original_regular_lift (y : Complement unknotRepresentative)
    (s : BandOffset w.B.gamma) :
    incoming773RegularLift x d n
      (incomingOriginalSeam x d n hn S anchor w.B (y.val,s)).val
      (incomingRegularBandSeam_normal x d n S hn anchor w y s) =
    incomingAttachmentComplementPoint x d
      (y,bandAttachmentTime x d n hn S anchor w.B s) := by
  apply Subtype.ext
  change incoming773LiftPoint x d n
    (incomingProductToSeam x d n (y.val,bandAttachmentTime x d n hn S anchor w.B s)) =
    incomingAttachmentCapPoint x d (y.val,bandAttachmentTime x d n hn S anchor w.B s)
  exact incomingProductToSeam_lift x d n _

theorem original_regular_parameter (y : Complement unknotRepresentative)
    (s : BandOffset w.B.gamma) :
    p012IncomingRegularParameter x d n
      (incomingOriginalSeam x d n hn S anchor w.B (y.val,s)).val
      (incomingRegularBandSeam_normal x d n S hn anchor w y s) =
    (y,bandAttachmentTime x d n hn S anchor w.B s) := by
  apply P026IncomingCollarParameter.posting_injective x d
  exact (p012IncomingRegularParameter_cap x d
    (incomingOriginalSeam x d n hn S anchor w.B (y.val,s)).val
    (incomingRegularBandSeam_normal x d n S hn anchor w y s)).trans
      (original_regular_lift x d n S hn anchor w y s)

#print axioms original_regular_lift
#print axioms original_regular_parameter
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd
end
