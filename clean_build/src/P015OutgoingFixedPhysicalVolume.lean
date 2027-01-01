import P015OutgoingFixedBoundarySphereSmooth
import P015FixedSpherePhysicalVolumeCore
import P015OutgoingBoundaryPhysicalDerivative
import P015OutgoingCollarSaturation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration (sphereAmbientTangent)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapTubeProjectionOrientation
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceOriginalAxisAmbientOrientation
open GG41Product GG41ProductMeasure GG41CollarMeasure GG41OutgoingPhysicalMeasure
local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def outgoingFixedPhysicalBoundary (i : OutgoingChartIndex x d n hn) (u : BoundaryCoord) : UnitS3 :=
  ((outgoingFixedBoundaryChart x d n hn i).symm u).val.2

theorem outgoingFixedPhysicalBoundary_smoothAt (i : OutgoingChartIndex x d n hn)
    (u : BoundaryCoord) (hu : u∈(outgoingFixedBoundaryChart x d n hn i).target)
    (hr : outgoingBoundaryParameter x d n hn i u∈range (capCoverInclusion x d n)) :
    ContMDiffAt (modelWithCornersSelf ℝ BoundaryCoord) (𝓡 3) ∞
      (outgoingFixedPhysicalBoundary x d n hn i) u := by
  exact outgoingFixedBoundarySphere_smoothAt x d n hn i u hu hr

theorem outgoingFixedPhysicalBoundary_tangent (i : OutgoingChartIndex x d n hn)
    (u v : BoundaryCoord) (hu : u∈(outgoingFixedBoundaryChart x d n hn i).target)
    (hr : outgoingBoundaryParameter x d n hn i u∈range (capCoverInclusion x d n)) :
    sphereAmbientTangent (outgoingFixedPhysicalBoundary x d n hn i u)
      (mfderiv (modelWithCornersSelf ℝ BoundaryCoord) (𝓡 3)
        (outgoingFixedPhysicalBoundary x d n hn i) u v) =
      fderiv ℝ (outgoingBoundaryPhysicalParameter x d n hn i) u v := by
  have hq := (outgoingFixedPhysicalBoundary_smoothAt x d n hn i u hu hr).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 3) (𝓡 4) (fun q : UnitS3 => q.val)
      (outgoingFixedPhysicalBoundary x d n hn i u) :=
    (contMDiff_coe_sphere : ContMDiff (𝓡 3) (𝓡 4) ∞ (fun q : UnitS3 => q.val)).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply u hc hq v
  rw [mfderiv_eq_fderiv] at h
  exact h.symm

variable (β : ℝ) (hβ : 0<β) (hβb : β≤capAttachmentWidth x d)

theorem outgoingFixedCapParameter_physical_value
    (i : OutgoingChartIndex x d n hn) (w : E4)
    (hw : w∈(outgoingFixedCapParameter x d n hn β hβ hβb i).source) :
    capAmbientProjection x d n (outgoingFixedCapParameter x d n hn β hβ hβb i w) =
      capSphereTimeMap x d (outgoingFixedPhysicalBoundary x d n hn i (originalProductCoordinates w).1,
        (originalProductCoordinates w).2) := by
  let a : outgoingFixedParameterSource x d n hn β i :=
    ⟨w,by rwa [outgoingFixedCapParameter_source] at hw⟩
  have he := congrArg (capAmbientProjection x d n)
    (outgoingFixedCapParameter_apply x d n hn β hβ hβb i a)
  have hp := congrArg Subtype.val (outgoingAcceptedProductCap_projection x d n β hβb
    (outgoingFixedParameterProduct x d n hn β i a))
  exact he.trans hp

/-- Exact physical four-volume of the actual fixed native cap parameter.
The spatial slots are its original boundary inverse-chart derivatives; the
last slot is the unchanged raw time, with no coordinate-order substitution. -/
theorem outgoingFixedCapParameter_physical_volume
    (i : OutgoingChartIndex x d n hn) (w : E4)
    (hw : w∈(outgoingFixedCapParameter x d n hn β hβ hβb i).source)
    (hr : outgoingBoundaryParameter x d n hn i (originalProductCoordinates w).1∈
      range (capCoverInclusion x d n)) :
    physicalFourVolume (fun j => fderiv ℝ
      (fun z => capAmbientProjection x d n (outgoingFixedCapParameter x d n hn β hβ hβb i z)) w
      (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
      ((outgoingPhysicalFlowTangent x d
        (outgoingBoundaryPhysicalParameter x d n hn i (originalProductCoordinates w).1)
        (originalProductCoordinates w).2).toLinearMap.det / 2) *
      physicalFourVolume (Fin.cons
        (outgoingBoundaryPhysicalParameter x d n hn i (originalProductCoordinates w).1)
        (fun j => fderiv ℝ (outgoingBoundaryPhysicalParameter x d n hn i)
          (originalProductCoordinates w).1 (Pi.basisFun ℝ (Fin 3) j))) := by
  have hws : w∈outgoingFixedParameterSource x d n hn β i := by
    rwa [outgoingFixedCapParameter_source] at hw
  have hu := (outgoingFixedParameterSource_mem x d n hn β i ⟨w,hws⟩).1
  have hq := (outgoingFixedPhysicalBoundary_smoothAt x d n hn i _ hu hr).mdifferentiableAt (by simp)
  have he : (fun z => capAmbientProjection x d n (outgoingFixedCapParameter x d n hn β hβ hβb i z))
      =ᶠ[𝓝 w] fixedSphereTimeParameter x d (outgoingFixedPhysicalBoundary x d n hn i) := by
    filter_upwards [(outgoingFixedCapParameter x d n hn β hβ hβb i).open_source.mem_nhds hw] with z hz
    exact outgoingFixedCapParameter_physical_value x d n hn β hβ hβb i z hz
  rw [he.fderiv_eq]
  exact fixedSphereTimeParameter_volume x d (outgoingFixedPhysicalBoundary x d n hn i) w hq

#print axioms outgoingFixedCapParameter_physical_volume

#print axioms outgoingFixedPhysicalBoundary_smoothAt
#print axioms outgoingFixedCapParameter_physical_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
