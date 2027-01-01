import P015OutgoingBoundaryPhysicalCalibration
import P015OutgoingFixedBoundarySphereSmooth
import P015FixedSpherePhysicalVolumeCore
import P037SourceEndOrientation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SourceOrientation
open Geometry Geometry.GG41Original Geometry.GG41
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism (physicalFourVolume UnitS3)
open KnotHolonomy.Dots.Development.SphereIntegration (sphereAmbientTangent)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open GG41Product GG41ProductMeasure

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The actual physical derivative of a fixed boundary inverse is the derivative
of the original regular boundary projection, with the actual inverse-chart
tangent in its input slot. -/
theorem outgoing_boundary_tangent
    (y : outgoingRegularBoundaryOpen x d n) (i : OutgoingChartIndex x d n hn)
    (u v : BoundaryCoord) (hu : u ∈ (outgoingFixedBoundaryChart x d n hn i).target)
    (hy : (outgoingFixedBoundaryChart x d n hn i).symm u = y.val) :
    letI := outgoingBoundaryChartedSpace x d n hn
    sphereAmbientTangent (outgoingRegularBoundarySphere x d n y).val
      (mfderiv 𝓘(ℝ,BoundaryCoord) (𝓡 3) (outgoingRegularBoundarySphere x d n) y
        (mfderiv 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord)
          (outgoingFixedBoundaryChart x d n hn i).symm u v)) =
      fderiv ℝ (outgoingBoundaryPhysicalParameter x d n hn i) u v := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  let e := outgoingFixedBoundaryChart x d n hn i
  let U : TopologicalSpace.Opens BoundaryCoord :=
    ⟨e.target ∩ e.symm ⁻¹' (outgoingRegularBoundaryOpen x d n),
      e.symm.isOpen_inter_preimage (outgoingRegularBoundaryOpen x d n).isOpen⟩
  have huR : e.symm u ∈ outgoingRegularBoundaryOpen x d n := by
    rw [show e.symm u = y.val from hy]
    exact y.property
  let a : U := ⟨u,hu,huR⟩
  let f : U → outgoingRegularBoundaryOpen x d n := fun z => ⟨e.symm z.val,z.property.2⟩
  have hf : ContMDiff 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord) ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingRegularBoundaryOpen x d n) f).mp
    intro z
    exact (outgoingFixedBoundaryChart_native_inverse_smoothAt x d n hn i z.val
      z.property.1).comp z (contMDiff_subtype_val (U := U)).contMDiffAt
  have hfa : f a = y := Subtype.ext hy
  have h1 := mfderiv_comp a
    ((contMDiff_subtype_val (n:=∞) (U:=outgoingRegularBoundaryOpen x d n)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp a
    ((outgoingFixedBoundaryChart_native_inverse_smoothAt x d n hn i u hu).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n:=∞) (U:=U)).mdifferentiableAt (by simp))
  rw [GC01.openSubtype_mfderiv_identity] at h1 h2
  have he : (Subtype.val : outgoingRegularBoundaryOpen x d n → OutgoingBoundary x d n) ∘ f =
      e.symm ∘ (Subtype.val : U → BoundaryCoord) := rfl
  rw [he,h2] at h1
  have hDf : mfderiv 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord) f a =
      mfderiv 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord) e.symm u := h1.symm
  let q : BoundaryCoord → UnitS3 := fun z => (e.symm z).val.2
  have hr : outgoingBoundaryParameter x d n hn i u ∈ range (capCoverInclusion x d n) := by
    have h := (outgoingBoundary_cap_regular_iff x d n (e.symm u)).mpr huR
    change (e.symm u).val.1 ∈ _ at h
    rw [congrFun (outgoingFixedBoundary_cap_parameter x d n hn i) u] at h
    exact h
  have hq : MDifferentiableAt 𝓘(ℝ,BoundaryCoord) (𝓡 3) q u :=
    (outgoingFixedBoundarySphere_smoothAt x d n hn i u hu hr).mdifferentiableAt (by simp)
  have hg := (outgoingRegularBoundarySphere_smooth x d n hn).mdifferentiableAt (x:=f a) (by simp)
  have h3 := mfderiv_comp a hg (hf.mdifferentiableAt (by simp))
  have h4 := mfderiv_comp a
    ((contMDiff_subtype_val (n:=∞) (U:=KnotHolonomy.Family.KnotComplement.complementOpen d.representative)).mdifferentiableAt (by simp))
    (hg.comp a (hf.mdifferentiableAt (by simp)))
  rw [GC01.openSubtype_mfderiv_identity,h3,hDf] at h4
  have h5 := mfderiv_comp a hq
    ((contMDiff_subtype_val (n:=∞) (U:=U)).mdifferentiableAt (by simp))
  rw [GC01.openSubtype_mfderiv_identity] at h5
  have heq : (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement d.representative → UnitS3) ∘
      (outgoingRegularBoundarySphere x d n ∘ f) = q ∘ (Subtype.val : U → BoundaryCoord) := rfl
  rw [heq,h5] at h4
  rw [hfa] at h4
  have hqD : mfderiv 𝓘(ℝ,BoundaryCoord) (𝓡 3) q u =
      (mfderiv 𝓘(ℝ,BoundaryCoord) (𝓡 3) (outgoingRegularBoundarySphere x d n) y).comp
        (mfderiv 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord) e.symm u) := h4
  have hqval : q u = (outgoingRegularBoundarySphere x d n y).val :=
    congrArg (fun z : OutgoingBoundary x d n => z.val.2) hy
  have hv := fixedSphereBoundary_ambient_derivative q u v hq
  rw [hqD,hqval] at hv
  exact hv

/-- The original GC01 boundary calibration is read on the actual derivative
of the regular boundary's sphere projection. -/
theorem outgoing_boundary_physical_calibration
    (y : outgoingRegularBoundaryOpen x d n) (i : OutgoingChartIndex x d n hn)
    (u : BoundaryCoord) (hu : u ∈ (outgoingFixedBoundaryChart x d n hn i).target)
    (hy : (outgoingFixedBoundaryChart x d n hn i).symm u = y.val) :
    letI := outgoingBoundaryChartedSpace x d n hn
    outgoingBoundaryOrientation x d n hn i.val u *
      physicalFourVolume (Fin.cons (outgoingRegularBoundarySphere x d n y).val.val
        (fun j => sphereAmbientTangent (outgoingRegularBoundarySphere x d n y).val
          (mfderiv 𝓘(ℝ,BoundaryCoord) (𝓡 3) (outgoingRegularBoundarySphere x d n) y
            (mfderiv 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord)
              (outgoingFixedBoundaryChart x d n hn i).symm u
              (Pi.basisFun ℝ (Fin 3) j))))) < 0 := by
  letI := outgoingBoundaryChartedSpace x d n hn
  have hr : outgoingBoundaryParameter x d n hn i u ∈ range (capCoverInclusion x d n) := by
    have h := outgoingRegularBoundary_has_cover x d n y
    change y.val.val.1 ∈ range (capCoverInclusion x d n) at h
    rw [←hy] at h
    rw [congrFun (outgoingFixedBoundary_cap_parameter x d n hn i) u] at h
    exact h
  have hval : outgoingBoundaryPhysicalParameter x d n hn i u =
      (outgoingRegularBoundarySphere x d n y).val.val :=
    congrArg (fun z : OutgoingBoundary x d n => z.val.2.val) hy
  have h := outgoingFixedBoundary_physical_calibration x d n hn i u hu hr
  rw [hval] at h
  simpa only [outgoing_boundary_tangent x d n hn y i u _ hu hy] using h

#print axioms outgoing_boundary_tangent
#print axioms outgoing_boundary_physical_calibration
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SourceOrientation
