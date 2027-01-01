import P053ActualCastValueBridge
import P053OriginalDeepEndGeometry
import P053OriginalEndFrameTransport

/- Original source: P053OutgoingDeepEndCover.lean. Public names and proof bodies preserved. -/
#check "P053OutgoingDeepEndCover_IMPORTS_READY"

/-! Keep the actual GG24 boundary-cover sheet of the fixed reference band
and move only its physical end time through the original end product
homeomorphism.  This constructs an actual pulled cover at every positive
time; no inverse branch or cover law is an external input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapComplement
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature
open NativeProductEndSmoothOneForm PositiveWeightSupply
open Geometry.GG20 Geometry.GG22 Geometry.GG24 Geometry.GG25Canonical Geometry.GG41Original
open P037OriginalProduct P037OriginalFlat P037SameWitness P037BandPoints P053OriginalDeepEnd

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]

#check "P053OutgoingDeepEndCover_referenceCover_BEGIN"


def referenceCover (y : outgoingRegularBoundaryOpen x d n) : ActualPulledEndCover x d S :=
  actualGG24FromRegularSeam x d n S.completion
    (outgoingRegularBandSeam x d n S hn anchor w y
      (referenceOffset x d n S hn anchor w))

#check "P053OutgoingDeepEndCover_referenceCover_point_BEGIN"


theorem referenceCover_point (y : outgoingRegularBoundaryOpen x d n) :
    (referenceCover x d n S hn anchor w y).val.2.val =
      outgoingSourcePoint x d n S
        (y,bandPositiveTime x d n S hn anchor w (referenceOffset x d n S hn anchor w)) :=
  outgoingRegularBandSourcePoint_eq x d n S hn anchor w y
    (referenceOffset x d n S hn anchor w)

#check "P053OutgoingDeepEndCover_retimeCover_BEGIN"


def retimeCover (e : ActualPulledEndCover x d S) (t : Completion.PositiveTime) :
    ActualPulledEndCover x d S := by
  let H := actualPhysicalEndProduct S.completion true
  refine ⟨(e.val.1, H.symm ((H e.val.2).1, t)), ?_⟩
  change actualBoundaryCoverProjection x d n e.val.1 =
    (H (H.symm ((H e.val.2).1, t))).1
  rw [H.apply_symm_apply]
  exact e.property

#check "P053OutgoingDeepEndCover_retimeCover_sheet_BEGIN"


theorem retimeCover_sheet (e : ActualPulledEndCover x d S) (t : Completion.PositiveTime) :
    (retimeCover x d n S e t).val.1 = e.val.1 := rfl

#check "P053OutgoingDeepEndCover_product_point_BEGIN"


theorem product_point (p : Complement d.representative × Completion.PositiveTime) :
    ((actualPhysicalEndProduct S.completion true).symm p).val =
      nativeProductEndPoint S.completion true p := by
  apply Subtype.ext
  rfl

#check "P053OutgoingDeepEndCover_referenceCover_parameter_BEGIN"


theorem referenceCover_parameter (y : outgoingRegularBoundaryOpen x d n) :
    actualPhysicalEndProduct S.completion true (referenceCover x d n S hn anchor w y).val.2 =
      (outgoingRegularBoundarySphere x d n y,
        bandPositiveTime x d n S hn anchor w (referenceOffset x d n S hn anchor w)) := by
  let H := actualPhysicalEndProduct S.completion true
  have hp : (referenceCover x d n S hn anchor w y).val.2 =
      H.symm (outgoingRegularBoundarySphere x d n y,
        bandPositiveTime x d n S hn anchor w (referenceOffset x d n S hn anchor w)) := by
    apply Subtype.ext
    exact (outgoingRegularBandSourcePoint_eq x d n S hn anchor w y
      (referenceOffset x d n S hn anchor w)).trans (product_point x d n S _).symm
  rw [hp, H.apply_symm_apply]

#check "P053OutgoingDeepEndCover_outgoingCover_BEGIN"


def outgoingCover (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) :
    ActualPulledEndCover x d S :=
  retimeCover x d n S (referenceCover x d n S hn anchor w p.1) p.2

#check "P053OutgoingDeepEndCover_outgoingCover_sheet_BEGIN"


theorem outgoingCover_sheet (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) :
    (outgoingCover x d n S hn anchor w p).val.1 =
      (referenceCover x d n S hn anchor w p.1).val.1 := rfl

#check "P053OutgoingDeepEndCover_outgoingCover_point_BEGIN"


theorem outgoingCover_point (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) :
    (outgoingCover x d n S hn anchor w p).val.2.val = outgoingSourcePoint x d n S p := by
  change ((actualPhysicalEndProduct S.completion true).symm
    ((actualPhysicalEndProduct S.completion true
      (referenceCover x d n S hn anchor w p.1).val.2).1,p.2)).val = _
  rw [referenceCover_parameter x d n S hn anchor w, product_point]
  rfl

#check "P053OutgoingDeepEndCover_outgoingSourcePoint_mem_BEGIN"


include hn anchor w in
theorem outgoingSourcePoint_mem (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) :
    (outgoingSourcePoint x d n S p).val ∈ actualEndOpen S.completion true := by
  rw [← outgoingCover_point x d n S hn anchor w p]
  exact (outgoingCover x d n S hn anchor w p).val.2.property

#check "P053OutgoingDeepEndCover_outgoingSourcePoint_time_BEGIN"


theorem outgoingSourcePoint_time (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) :
    actualAttachedTime d.disk (outgoingSourcePoint x d n S p).val = p.2.val :=
  actualAttachedTime_openEnd_all d.disk true
    ((outgoingRegularBoundarySphere x d n p.1).val,p.2)

#check "P053OutgoingDeepEndCover_referenceCover_continuous_BEGIN"


theorem referenceCover_continuous : Continuous (referenceCover x d n S hn anchor w) := by
  have hseam : Continuous (fun y : outgoingRegularBoundaryOpen x d n =>
      outgoingRegularBandSeam x d n S hn anchor w y (referenceOffset x d n S hn anchor w)) := by
    apply Continuous.subtype_mk
    change Continuous (fun y : outgoingRegularBoundaryOpen x d n =>
      outgoingFullProductHomeomorph x d n hn
        (y.val,bandAttachmentTime x d n hn S anchor w.B (referenceOffset x d n S hn anchor w)))
    exact (outgoingFullProductHomeomorph x d n hn).continuous.comp
      (continuous_subtype_val.prodMk continuous_const)
  exact (actualGG24FromRegularSeam_cont x d n S.completion).comp hseam

#check "P053OutgoingDeepEndCover_outgoingCover_continuous_BEGIN"


theorem outgoingCover_continuous : Continuous (outgoingCover x d n S hn anchor w) := by
  let H := actualPhysicalEndProduct S.completion true
  have he : Continuous (fun p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime =>
      referenceCover x d n S hn anchor w p.1) :=
    (referenceCover_continuous x d n S hn anchor w).comp continuous_fst
  have hs : Continuous (fun p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime =>
      (referenceCover x d n S hn anchor w p.1).val.1) :=
    (continuous_fst.comp continuous_subtype_val).comp he
  have hq : Continuous (fun p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime =>
      (referenceCover x d n S hn anchor w p.1).val.2) :=
    (continuous_snd.comp continuous_subtype_val).comp he
  have hp : Continuous (fun p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime =>
      H.symm ((H (referenceCover x d n S hn anchor w p.1).val.2).1,p.2)) :=
    H.symm.continuous.comp ((H.continuous.comp hq).fst.prodMk continuous_snd)
  exact (hs.prodMk hp).subtype_mk _

#print axioms outgoingCover
#print axioms referenceCover_parameter
#print axioms outgoingCover_point
#print axioms outgoingCover_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd

end -- original top-level noncomputable section

/- Original source: P053OutgoingDeepEndFibreSmooth.lean. Public names and proof bodies preserved. -/
#check "P053OutgoingDeepEndFibreSmooth_IMPORTS_READY"

/-! The reference-band/end-colour definition of the outgoing fibre is
exactly the original GG24 physical frame on the unchanged cover sheet.
Its global original-frame coordinates and inverse are therefore smooth
along every smooth genuine product-end parameter map. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDNormalConventions
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature PositiveWeightSupply
open Geometry.GG20 Geometry.GG22 Geometry.GG24 Geometry.GG25Canonical Geometry.GG26CanonicalFibre
open Geometry.GG41Original Geometry.GG41Product P026Ordinary
open P037OriginalProduct P037OriginalFlat P037SameWitness P037BandPoints P053OriginalDeepEnd
open KnotHolonomy.ContractRevision20261125.P003 BoundaryEndColour BoundaryConnectionRestriction
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)

local instance outgoingDeepBoundaryCharts : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance outgoingDeepBoundarySmooth : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

private theorem originalGlobal_heq {p q : Complement S.completion} (h : p = q)
    {a : Fiber S.bundle q} {b : Fiber S.bundle p} (hh : HEq a b) :
    (actualOriginalFrame S.bundle q).symm a =
      (actualOriginalFrame S.bundle p).symm b := by
  subst q
  exact congrArg (actualOriginalFrame S.bundle p).symm (eq_of_heq hh)

theorem actual_fibre_value_readback (y : outgoingRegularBoundaryOpen x d n)
    (s : BandOffset w.B.gamma) (v : InitialFibre x d S hS hAb anchor) :
    HEq (outgoingRegularBandFibre x d n S hn anchor w hS hAb y s v)
      (actualCanonicalPhysicalFrame x d S hS hAb anchor
        (actualGG24FromRegularSeam x d n S.completion
          (outgoingRegularBandSeam x d n S hn anchor w y s)) v) := by
  p053_actual_cast_neutral_bridge
    KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct.outgoingRegularBandFibre
    using P053.ActualCastValueBridge.dependent_cast_readback

theorem physicalFrame_global_coordinates (e : ActualPulledEndCover x d S) (A : AdjointModel) :
    (actualOriginalFrame S.bundle (P026OutgoingGlobal.point x d S e)).symm
      (actualCanonicalPhysicalFrame x d S hS hAb anchor e (initialFrame S hS hAb anchor A)) =
    P026OutgoingGlobal.isometry x d S hS hAb anchor e A :=
  (congrArg (actualOriginalFrame S.bundle (P026OutgoingGlobal.point x d S e)).symm
    (P026OutgoingGlobal.physical_read x d S hS hAb anchor e A)).symm.trans
      (LinearIsometryEquiv.symm_apply_apply _ _)

include hn anchor w in
theorem outgoingColour_global_coordinates
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (a : Fiber S.bundle (outgoingSourcePoint x d n S p)) :
    outgoingColour x d n S p a =
      BoundaryAdjointModel.modelIdentification.val
        (actualGlobalToEndFrame S.bundle true (outgoingSourcePoint x d n S p)
          ((actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p)).symm a)) :=
  P053OriginalEndColour.endColour_global_coordinates S.bundle true p.2
    (outgoingRegularBoundarySphere x d n p.1)
    (outgoingSourcePoint_mem x d n S hn anchor w p) a

theorem cover_isometry_end_coordinates (e : ActualPulledEndCover x d S) (A : AdjointModel) :
    actualGlobalToEndFrame S.bundle true (P026OutgoingGlobal.point x d S e)
      (P026OutgoingGlobal.isometry x d S hS hAb anchor e A) =
    actualChosenCoverModelFrame x d S hAb e.val.1
      (actualCanonicalInitialCoefficient x d S hS hAb anchor (initialFrame S hS hAb anchor A)) :=
  (congrArg (actualGlobalToEndFrame S.bundle true (P026OutgoingGlobal.point x d S e))
    (P026OutgoingGlobal.isometry_end_read x d S hS hAb anchor e A)).trans
      (LinearIsometryEquiv.apply_symm_apply _ _)

theorem isometry_end_coordinates
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (A : AdjointModel) :
    actualGlobalToEndFrame S.bundle true (outgoingSourcePoint x d n S p)
      (P026OutgoingGlobal.isometry x d S hS hAb anchor (outgoingCover x d n S hn anchor w p) A) =
    actualChosenCoverModelFrame x d S hAb (referenceCover x d n S hn anchor w p.1).val.1
      (actualCanonicalInitialCoefficient x d S hS hAb anchor (initialFrame S hS hAb anchor A)) :=
  ((congrArg (fun q : Complement S.completion => actualGlobalToEndFrame S.bundle true q
    (P026OutgoingGlobal.isometry x d S hS hAb anchor (outgoingCover x d n S hn anchor w p) A))
    (outgoingCover_point x d n S hn anchor w p)).symm.trans
      (cover_isometry_end_coordinates x d n S anchor hS hAb
        (outgoingCover x d n S hn anchor w p) A)).trans
    (congrArg (fun e => actualChosenCoverModelFrame x d S hAb e
      (actualCanonicalInitialCoefficient x d S hS hAb anchor (initialFrame S hS hAb anchor A)))
      (outgoingCover_sheet x d n S hn anchor w p))

#check "P053OutgoingDeepEndFibreSmooth_referenceBand_global_coordinates_BEGIN"


theorem referenceBand_global_coordinates (y : outgoingRegularBoundaryOpen x d n) (A : AdjointModel) :
    (actualOriginalFrame S.bundle (outgoingSourcePoint x d n S
      (y,bandPositiveTime x d n S hn anchor w (referenceOffset x d n S hn anchor w)))).symm
      (outgoingRegularBandFibre x d n S hn anchor w hS hAb y
        (referenceOffset x d n S hn anchor w) (initialFrame S hS hAb anchor A)) =
      P026OutgoingGlobal.isometry x d S hS hAb anchor (referenceCover x d n S hn anchor w y) A := by
  have hp := outgoingRegularBandSourcePoint_eq x d n S hn anchor w y
    (referenceOffset x d n S hn anchor w)
  have hc := originalGlobal_heq x d n S hp
    (actual_fibre_value_readback x d n S hn anchor w hS hAb y
      (referenceOffset x d n S hn anchor w) (initialFrame S hS hAb anchor A))
  exact hc.trans (physicalFrame_global_coordinates x d n S anchor hS hAb
    (referenceCover x d n S hn anchor w y) A)


#check "P053OutgoingDeepEndFibreSmooth_referenceBand_end_coordinates_BEGIN"


theorem referenceBand_end_coordinates (y : outgoingRegularBoundaryOpen x d n) (A : AdjointModel) :
    outgoingColour x d n S
      (y,bandPositiveTime x d n S hn anchor w (referenceOffset x d n S hn anchor w))
      (outgoingRegularBandFibre x d n S hn anchor w hS hAb y
        (referenceOffset x d n S hn anchor w) (initialFrame S hS hAb anchor A)) =
      BoundaryAdjointModel.modelIdentification.val
        (actualChosenCoverModelFrame x d S hAb (referenceCover x d n S hn anchor w y).val.1
          (actualCanonicalInitialCoefficient x d S hS hAb anchor (initialFrame S hS hAb anchor A))) := by
  let p := (y,bandPositiveTime x d n S hn anchor w (referenceOffset x d n S hn anchor w))
  exact (outgoingColour_global_coordinates x d n S hn anchor w p
    (outgoingRegularBandFibre x d n S hn anchor w hS hAb y
      (referenceOffset x d n S hn anchor w) (initialFrame S hS hAb anchor A))).trans
    ((congrArg (fun a => BoundaryAdjointModel.modelIdentification.val
        (actualGlobalToEndFrame S.bundle true (outgoingSourcePoint x d n S p) a))
      (referenceBand_global_coordinates x d n S hn anchor w hS hAb y A)).trans
      (congrArg BoundaryAdjointModel.modelIdentification.val
        ((congrArg (fun q : Complement S.completion => actualGlobalToEndFrame S.bundle true q
          (P026OutgoingGlobal.isometry x d S hS hAb anchor (referenceCover x d n S hn anchor w y) A))
          (referenceCover_point x d n S hn anchor w y)).symm.trans
          (cover_isometry_end_coordinates x d n S anchor hS hAb
            (referenceCover x d n S hn anchor w y) A))))


#print axioms actual_fibre_value_readback
#print axioms referenceBand_global_coordinates
#print axioms referenceBand_end_coordinates
#print axioms isometry_end_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
end
