import P015OutgoingRegularSmooth
import P015OutgoingCapHomeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapPuncturedProjection
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The actual regular part of the full filled-cap collar, with its original cap structure. -/
def outgoingRegularFilledCollarOpen : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  (outgoingFilledCapCollarOpen x d n) ⊓
    ⟨{c | (capBranchedProjection x d n c).val ∉ sourceCapDivisor x d},
      (sourceCapDivisor_closed x d).isOpen_compl.preimage
        (continuous_subtype_val.comp (capBranchedProjection_continuous x d n))⟩

def outgoingRegularCapToCollar (z : outgoingRegularFilledCollarOpen x d n) :
    outgoingFilledCapCollarOpen x d n := ⟨z.val,z.property.1⟩

def outgoingRegularProductInverse (z : outgoingRegularFilledCollarOpen x d n) :
    OutgoingProductCollar x d n :=
  (outgoingFullCapHomeomorph x d n hn).symm (outgoingRegularCapToCollar x d n z)

theorem outgoingRegularProductInverse_continuous :
    Continuous (outgoingRegularProductInverse x d n hn) :=
  (outgoingFullCapHomeomorph x d n hn).symm.continuous.comp (by
    unfold outgoingRegularCapToCollar
    fun_prop)

def outgoingFullCollarPhysicalPoint (z : outgoingFilledCapCollarOpen x d n) :
    capInteriorCollarOpen x d :=
  ⟨(capBranchedProjection x d n z.val).val,by
    obtain ⟨b,hb⟩ := z.property
    rw [hb]
    exact (capInteriorCollarDiffeomorph x d (capAttachmentParameter x d b)).property⟩

/-- The physical inverse recovers the exact same boundary readout and raw time
from the genuine full native cap inverse. -/
theorem outgoingFullCap_inverse_physical (z : outgoingFilledCapCollarOpen x d n) :
    ((capInteriorCollarDiffeomorph x d).symm (outgoingFullCollarPhysicalPoint x d n z)).val =
      (((outgoingFullCapHomeomorph x d n hn).symm z).1.val.2,
        ((outgoingFullCapHomeomorph x d n hn).symm z).2.val) := by
  let p := (outgoingFullCapHomeomorph x d n hn).symm z
  have he := congrArg Subtype.val ((outgoingFullCapHomeomorph x d n hn).apply_symm_apply z)
  change (outgoingFullProductMap x d n p).val.2 = z.val at he
  have hp := (outgoingFullProductMap x d n p).property
  rw [outgoingFullProductMap_parameter] at hp
  have hv : outgoingFullCollarPhysicalPoint x d n z =
      capInteriorCollarDiffeomorph x d (capAttachmentParameter x d (p.1.val.2,p.2)) := by
    apply Subtype.ext
    exact (congrArg (fun c => (capBranchedProjection x d n c).val) he).symm.trans hp
  rw [hv,Diffeomorph.symm_apply_apply]
  rfl

theorem outgoingRegularCollarPhysicalPoint_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) (𝓡 4) ∞
      (fun z : outgoingRegularFilledCollarOpen x d n =>
        outgoingFullCollarPhysicalPoint x d n (outgoingRegularCapToCollar x d n z)) := by
  letI := capFilledChartedSpace x d n hn
  apply (ContMDiff.subtypeVal_comp_iff (capInteriorCollarOpen x d) _).mp
  intro z
  obtain ⟨e,he⟩ := capRegular_has_cover x d n z.val z.property.2
  have hp := capBranchedProjection_ambient_smoothAt_cover x d n hn e
  rw [he] at hp
  exact hp.comp z (contMDiff_subtype_val
    (I := modelWithCornersEuclideanHalfSpace 4) (U := outgoingRegularFilledCollarOpen x d n)).contMDiffAt

theorem outgoingRegularInversePhysical_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) SphereTimeModel ∞
      (fun z : outgoingRegularFilledCollarOpen x d n =>
        ((outgoingRegularProductInverse x d n hn z).1.val.2,
          (outgoingRegularProductInverse x d n hn z).2.val)) := by
  letI := capFilledChartedSpace x d n hn
  have hp := (capInteriorCollarInverse_smooth x d).comp
    (outgoingRegularCollarPhysicalPoint_smooth x d n hn)
  have hv := (contMDiff_subtype_val (I := SphereTimeModel)
    (U := capInteriorParameterOpen x d)).comp hp
  have he : (fun z : outgoingRegularFilledCollarOpen x d n =>
      (capInteriorCollarInverse x d
        (outgoingFullCollarPhysicalPoint x d n (outgoingRegularCapToCollar x d n z))).val) =
      (fun z => ((outgoingRegularProductInverse x d n hn z).1.val.2,
        (outgoingRegularProductInverse x d n hn z).2.val)) :=
    funext (fun z => outgoingFullCap_inverse_physical x d n hn (outgoingRegularCapToCollar x d n z))
  exact he ▸ hv

theorem outgoingRegularProductInverse_boundary_regular (z : outgoingRegularFilledCollarOpen x d n) :
    (outgoingRegularProductInverse x d n hn z).1.val.2 ∉ range d.representative := by
  have hi := capInteriorCollar_inverse_divisor_iff x d
    (outgoingFullCollarPhysicalPoint x d n (outgoingRegularCapToCollar x d n z))
  have he := congrArg Prod.fst
    (outgoingFullCap_inverse_physical x d n hn (outgoingRegularCapToCollar x d n z))
  rw [he] at hi
  exact mt hi.mpr z.property.2

theorem outgoingRegularProductInverse_cap_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun z : outgoingRegularFilledCollarOpen x d n =>
        (outgoingRegularProductInverse x d n hn z).1.val.1) := by
  letI := capFilledChartedSpace x d n hn
  have hf : Continuous (fun z : outgoingRegularFilledCollarOpen x d n =>
      (outgoingRegularProductInverse x d n hn z).1.val.1) :=
    (continuous_fst.comp continuous_subtype_val).comp
      (outgoingRegularProductInverse_continuous x d n hn).fst
  have hemb : ContMDiff (𝓡 3) (𝓡 4) ∞ (fun y : UnitS3 => y.val) := contMDiff_coe_sphere
  have hp := hemb.comp (outgoingRegularInversePhysical_smooth x d n hn).fst
  have he : (fun z : outgoingRegularFilledCollarOpen x d n =>
      (capBranchedProjection x d n (outgoingRegularProductInverse x d n hn z).1.val.1).val) =
      (fun z => (outgoingRegularProductInverse x d n hn z).1.val.2.val) :=
    funext (fun z => (outgoingRegularProductInverse x d n hn z).1.property)
  intro z
  apply capRegular_contMDiffAt_lift x d n hn (modelWithCornersEuclideanHalfSpace 4) _ z hf.continuousAt
  · apply capRegular_has_cover x d n
    have hnot : (outgoingRegularProductInverse x d n hn z).1.val.2.val ∉ sourceCapDivisor x d :=
      mt (sourceCap_boundary_iff x d _).mp
        (outgoingRegularProductInverse_boundary_regular x d n hn z)
    exact fun hc => hnot ((congrFun he z) ▸ hc)
  · rw [he]
    exact hp z

/-- The genuine full native inverse is smooth on the entire regular collar,
at every original attachment time, while retaining its native sheet. -/
theorem outgoingRegularProductInverse_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := capFilledChartedSpace x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) OutgoingNativeProductModel ∞
      (outgoingRegularProductInverse x d n hn) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  let b : outgoingRegularFilledCollarOpen x d n → GC01.actualBoundary x d n hn :=
    fun z => (outgoingBoundaryHomeomorph x d n hn).symm
      (outgoingRegularProductInverse x d n hn z).1
  have hb : ContMDiff (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersEuclideanHalfSpace 4) ∞ (fun z => (b z).val) := by
    simpa only [b,outgoingBoundaryHomeomorph,
      GG40OriginalCollar.gc01ActualBoundaryOriginalGG25Homeomorph_symm_cap] using
      outgoingRegularProductInverse_cap_smooth x d n hn
  have hy := outgoingBoundary_factor_smooth x d n hn (modelWithCornersEuclideanHalfSpace 4) b hb
  have hys : ContMDiff (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
      (fun z : outgoingRegularFilledCollarOpen x d n =>
        (outgoingRegularProductInverse x d n hn z).1) := by
    simpa only [b,Homeomorph.apply_symm_apply] using hy
  have ht : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : outgoingRegularFilledCollarOpen x d n =>
        (outgoingRegularProductInverse x d n hn z).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp
    exact (outgoingRegularInversePhysical_smooth x d n hn).snd
  exact hys.prodMk ht

#print axioms outgoingFullCap_inverse_physical
#print axioms outgoingRegularProductInverse_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
