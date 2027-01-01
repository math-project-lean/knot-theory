import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualChartSelection
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoordinateConnection

/-! The actual full/regular colour comparison uses the original end frame
and the SAME selected original atlas fibre isometry. The optional constant
Weyl correction records the derived orientation sign. Its totalization is
used only away from mixed domains; no axis value of a physical fibre is
manufactured. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualMixedColour
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open ASDAdjoint BoundaryEndColour BoundaryActualColourTransition
open BoundaryConnectionRestriction BoundaryCoverBoundaryConnection
open BoundaryI01Atlas BoundaryActualFullChart BoundaryActualChartSelection
open BoundaryActualCoordinateConnection

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

def regularDomain (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) : Set E3 :=
  nativeDomain S hS side c ∩ {x | (splitModel x).2 ≠ 0}

theorem regularDomain_open (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) : IsOpen (regularDomain S hS side c) :=
  (nativeDomain_open S hS side c).inter
    (isClosed_singleton.isOpen_compl.preimage (continuous_snd.comp splitModel.continuous))

def physicalPoint (S : ASDSetup.Raw.{u} d n omega) (side : Bool) (c : Circle) :
    E3 → Complement (ASDGeometry.endKnot (K := K) side) :=
  coordinateBoundaryProjection (ASDGeometry.endKnot (K := K) side) n c

theorem physicalPoint_coe (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) {x : E3} (hx : x ∈ regularDomain S hS side c) :
    (physicalPoint S side c x).val = fullProjection (ASDGeometry.endKnot (K := K) side) n c x :=
  coordinateBoundaryProjection_coe _ n c x ⟨nativeDomain_subset S hS side c hx.1,hx.2⟩

theorem physicalPoint_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) :
    ContMDiffOn 𝓘(ℝ,E3) (𝓡 3) ∞ (physicalPoint S side c) (regularDomain S hS side c) :=
  (coordinateBoundaryProjection_contMDiffOn _ n hS.metric.1.ne' c).mono
    (fun _ hx => ⟨nativeDomain_subset S hS side c hx.1,hx.2⟩)

theorem physical_square (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) {x : E3} (hx : x ∈ regularDomain S hS side c) :
    ASDGeometry.uniformizingMap S.completion n (originalChart S side c).chart
      (lift S hS side c x) =
      ASDGeometry.openEndMap (d := d) side (endPosition side sliceTime (physicalPoint S side c x)) := by
  rw [lift_projects S hS side c hx.1]
  change ASDGeometry.openEndMap (d := d) side
      (fullProjection (ASDGeometry.endKnot (K := K) side) n c x,sliceTime) =
    ASDGeometry.openEndMap (d := d) side ((physicalPoint S side c x).val,sliceTime)
  rw [physicalPoint_coe S hS side c hx]

theorem lift_offAxis (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) {x : E3} (hx : x ∈ regularDomain S hS side c) :
    lift S hS side c x ∈ OffAxisSource (G := S.completion) n (originalChart S side c).chart := by
  refine ⟨lift_mem_uniform S hS side c hx.1,?_⟩
  rw [physical_square S hS side c hx]
  exact endPosition_not_surface S.completion side sliceTime (physicalPoint S side c x)

def coverPoint (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) (hx : x ∈ regularDomain S hS side c) :
    OffAxisSource (G := S.completion) n (originalChart S side c).chart :=
  ⟨lift S hS side c x,lift_offAxis S hS side c hx⟩

theorem coverPoint_base (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) (hx : x ∈ regularDomain S hS side c) :
    ASDAdjoint.coverPoint n (originalChart S side c).chart (coverPoint S hS side c x hx) =
      endSlice S.completion side sliceTime (physicalPoint S side c x) :=
  coverPoint_eq_endSlice _ (coverPoint S hS side c x hx) side sliceTime
    (physicalPoint S side c x) (physical_square S hS side c hx)

def colourAt (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) (hx : x ∈ regularDomain S hS side c) :
    HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2 :=
  (actualColourChange S.bundle (originalChart S side c) (coverPoint S hS side c x hx)
    side sliceTime (physicalPoint S side c x) (coverPoint_base S hS side c x hx)).trans
    (branchColour (fullLift S hS side c).reverse)

def colour (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2 := by
  classical
  exact if hx : x ∈ regularDomain S hS side c then colourAt S hS side c x hx
    else LinearIsometryEquiv.refl ℝ HilbertSU2

theorem colour_eq (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) (hx : x ∈ regularDomain S hS side c) :
    colour S hS side c x = colourAt S hS side c x hx := by
  simp only [colour,dif_pos hx]

theorem colour_readback (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) (hx : x ∈ regularDomain S hS side c)
    (T : Fiber S.bundle (endSlice S.completion side sliceTime (physicalPoint S side c x))) :
    colour S hS side c x (endColour S.bundle side sliceTime (physicalPoint S side c x) T) =
      correctedAtlasColour S.bundle (originalChart S side c) (fullLift S hS side c).reverse
        (coverPoint S hS side c x hx)
        (adjointFiberCast S.bundle (coverPoint_base S hS side c x hx).symm T) := by
  rw [colour_eq S hS side c x hx]
  change branchColour _ (actualColourChange S.bundle _ _ side sliceTime _ _
      (endColour S.bundle side sliceTime (physicalPoint S side c x) T)) = _
  rw [actualColourChange_apply]
  rfl

theorem colour_norm (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) (v : HilbertSU2) :
    ‖colour S hS side c x v‖ = ‖v‖ := (colour S hS side c x).norm_map v

#print axioms physical_square
#print axioms colour_readback

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualMixedColour
