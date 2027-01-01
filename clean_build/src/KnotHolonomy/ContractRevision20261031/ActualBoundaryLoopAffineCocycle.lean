import KnotHolonomy.ContractRevision20261031.ActualBoundaryPathConcatenation
import KnotHolonomy.ContractRevision20261031.FixedRootAffineSubdivision
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
A genuine based-loop cocycle for the SAME actual boundary field, in the
three ORIGINAL diagonal/root readout coordinates. The linear phase word
is independent of eta. Its descent follows from the actual affine
transport homotopy law using the internally available zero kernel field.
The genuine loop composition law then supplies a representation, and the
translation at zero supplies an actual Mathlib one-cocycle.

No representation or cocycle is a new original input. This coordinate
representation has not yet been identified with a separately constructed
SU2 parallel-transport representation of A or its meridian root character.
That physical identification, linearity in eta and the genuine Seifert
injection remain separate obligations. No model index is substituted.
SOURCE_ONLY until matching native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff unitInterval

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryLoopAffineCocycle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open ActualBoundaryKernelBalance NativeLocalConeCoordinateReadout
open ActualBoundaryEndpointHomotopyGrid ActualBoundaryPathQuotient ActualBoundaryPathConcatenation
open FixedRootPathSubdivision FixedRootAffineSubdivision

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

/-- Eta-free: only original phase differences on the internally selected
path subdivision occur. -/
def actualBoundaryPathLinearPart (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y) :
    RootCoordinates →ₗ[ℝ] RootCoordinates :=
  let d := actualBoundaryPathCoverData S hS z0 side hAb gamma
  rootSubdivisionLinear
    (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
    d.t d.chart (fun a => (actualBoundaryLocalPhaseData S hS z0 side hAb a).phase) d.N

theorem actualBoundaryPathEndpointTransport_affine
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y)
    (v : RootCoordinates) :
    actualBoundaryPathEndpointTransport S hS z0 side hAb eta gamma v =
      actualBoundaryPathLinearPart S hS z0 side hAb gamma v+
        actualBoundaryPathEndpointTransport S hS z0 side hAb eta gamma 0 := by
  let d := actualBoundaryPathCoverData S hS z0 side hAb gamma
  exact rootSubdivisionTransport_affine
    (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
    d.t d.chart (fun a => (actualBoundaryLocalPhaseData S hS z0 side hAb a).phase)
    (actualBoundaryPotentialFunction S hS z0 side hAb eta) d.N v

/-- The original phase word descends without any extra field or
representation input: zero is internally in the same actual kernel. -/
theorem actualBoundaryPathLinearPart_homotopy
    (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)}
    (p q : Path x y) (H : Path.Homotopy p q) :
    actualBoundaryPathLinearPart S hS z0 side hAb p =
      actualBoundaryPathLinearPart S hS z0 side hAb q := by
  let e : actualBoundaryOneFormKernel S hS z0 side := 0
  have he := actualBoundaryPathEndpointTransport_homotopy S hS z0 side hAb e p q H
  apply LinearMap.ext
  intro v
  have hp := actualBoundaryPathEndpointTransport_affine S hS z0 side hAb e p v
  have hq := actualBoundaryPathEndpointTransport_affine S hS z0 side hAb e q v
  rw [he] at hp
  exact add_right_cancel (hp.symm.trans hq)

def actualBoundaryPathClassLinearPart (hAb : AbelianBoundary S)
    (x y : Complement (ASDGeometry.endKnot (K := K) side)) :
    Path.Homotopic.Quotient x y → (RootCoordinates →ₗ[ℝ] RootCoordinates) :=
  Quotient.lift (actualBoundaryPathLinearPart S hS z0 side hAb)
    (fun p q h => h.elim (fun H =>
      actualBoundaryPathLinearPart_homotopy S hS z0 side hAb p q H))

theorem actualBoundaryPathClassEndpointTransport_affine
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)}
    (p : Path.Homotopic.Quotient x y) (v : RootCoordinates) :
    actualBoundaryPathClassEndpointTransport S hS z0 side hAb eta x y p v =
      actualBoundaryPathClassLinearPart S hS z0 side hAb x y p v+
        actualBoundaryPathClassEndpointTransport S hS z0 side hAb eta x y p 0 := by
  refine Quotient.inductionOn p ?_
  intro gamma
  exact actualBoundaryPathEndpointTransport_affine S hS z0 side hAb eta gamma v

/-- Original phase representation on the genuine based fundamental group.
The zero field is used only to derive the multiplication law; the value
of this representation is the eta-free phase word above. -/
def actualBoundaryLoopPhaseRepresentation (hAb : AbelianBoundary S)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    Representation ℝ (FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) x)
      RootCoordinates :=
  linearRepresentationOfAffineAction
    (actualBoundaryLoopEndpointAction S hS z0 side hAb 0 x)
    (actualBoundaryPathClassLinearPart S hS z0 side hAb x x)
    (fun g v => actualBoundaryPathClassEndpointTransport_affine S hS z0 side hAb 0 g v)

/-- Translation of the same actual affine loop map at the zero vector. -/
def actualBoundaryLoopTranslation (hAb : AbelianBoundary S)
    (eta : actualBoundaryOneFormKernel S hS z0 side)
    (x : Complement (ASDGeometry.endKnot (K := K) side))
    (g : FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) x) :
    RootCoordinates := actualBoundaryLoopEndpointAction S hS z0 side hAb eta x g 0

theorem actualBoundaryLoopTranslation_cocycle (hAb : AbelianBoundary S)
    (eta : actualBoundaryOneFormKernel S hS z0 side)
    (x : Complement (ASDGeometry.endKnot (K := K) side))
    (g h : FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) x) :
    actualBoundaryLoopTranslation S hS z0 side hAb eta x (g*h) =
      actualBoundaryLoopPhaseRepresentation S hS z0 side hAb x g
        (actualBoundaryLoopTranslation S hS z0 side hAb eta x h)+
      actualBoundaryLoopTranslation S hS z0 side hAb eta x g :=
  affineAction_translation_cocycle
    (actualBoundaryLoopEndpointAction S hS z0 side hAb eta x)
    (actualBoundaryPathClassLinearPart S hS z0 side hAb x x)
    (fun a v => actualBoundaryPathClassEndpointTransport_affine S hS z0 side hAb eta a v) g h

/-- Actual Mathlib cocycle, supplied internally from the same original
field. The coefficient module is explicitly the original phase-word
coordinate representation, not an assumed SU2 model representation. -/
def actualBoundaryCoordinateLoopCocycle (hAb : AbelianBoundary S)
    (eta : actualBoundaryOneFormKernel S hS z0 side)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    groupCohomology.cocycles₁ (Rep.of (actualBoundaryLoopPhaseRepresentation S hS z0 side hAb x)) :=
  ⟨actualBoundaryLoopTranslation S hS z0 side hAb eta x,
    (groupCohomology.mem_cocycles₁_iff _).mpr
      (actualBoundaryLoopTranslation_cocycle S hS z0 side hAb eta x)⟩

#print axioms actualBoundaryPathLinearPart
#print axioms actualBoundaryPathEndpointTransport_affine
#print axioms actualBoundaryPathLinearPart_homotopy
#print axioms actualBoundaryPathClassLinearPart
#print axioms actualBoundaryPathClassEndpointTransport_affine
#print axioms actualBoundaryLoopPhaseRepresentation
#print axioms actualBoundaryLoopTranslation
#print axioms actualBoundaryLoopTranslation_cocycle
#print axioms actualBoundaryCoordinateLoopCocycle
end KnotHolonomy.ContractRevision20261031.ActualBoundaryLoopAffineCocycle
end
