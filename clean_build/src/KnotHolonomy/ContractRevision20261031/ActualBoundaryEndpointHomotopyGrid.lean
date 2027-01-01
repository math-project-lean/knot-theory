import KnotHolonomy.ContractRevision20261031.ActualBoundaryLocalPotentialOverlap
import KnotHolonomy.ContractRevision20261031.FixedRootEndpointPathOverlap
import KnotHolonomy.ContractRevision20261031.FixedRootEndpointHomotopyGrid
import Mathlib.Topology.Homotopy.Path

/-!
One finite homotopy edge for the SAME actual boundary field. A local chart
at every original complement point is chosen from the already constructed
local potential supplier, retaining the ORIGINAL scalar connection as the
phase gradient. The resulting cover and the finite grid for a genuine
endpoint-relative Path.Homotopy are chosen before eta.

The same eta then supplies the local potentials in those fixed charts.
Shared-edge compatibility is proved from its same AE readouts and the
original phase gradients. The finite grid theorem gives equality of the
two actual boundary-row transports. Cell supply and edge compatibility
are not inputs. No representation, root holonomy value, arbitrary rough
curve trace, or general de Rham theory is asserted. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff unitInterval

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryEndpointHomotopyGrid
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open ActualBoundaryKernelBalance ActualClosedScalarModelWeak ActualAbelianRootReadouts
open ActualBoundaryContinuousUntwistedCurl ActualBoundaryLocalUntwistedCurl
open NativeLocalConeCoordinateReadout ActualBoundaryModelWeakCurl
open ActualBoundaryLocalPotential ActualBoundaryLocalPotentialOverlap
open FixedRootAffineOverlap FixedRootEndpointTransport FixedRootEndpointPathOverlap
open FixedRootEndpointGrid FixedRootEndpointHomotopyGrid

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

/-- Only the fields already supplied by the actual local-potential theorem.
This is chosen internally below; it is never a new original assumption. -/
structure BoundaryLocalPhaseData
    (p : Complement (ASDGeometry.endKnot (K := K) side)) where
  domain : Set (Model 3)
  domain_isOpen : IsOpen domain
  center_mem : nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 p ∈ domain
  domain_sub : domain ⊆ scalarModelOpen (ASDGeometry.endKnot (K := K) side) z0
  phase : Model 3 → ℝ
  phase_smooth : ContDiffOn ℝ ∞ phase domain
  phase_zero : phase (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 p) = 0
  phase_gradient : ∀ x ∈ domain, ∀ d : Fin 3,
    fderiv ℝ phase x (EuclideanSpace.basisFun (Fin 3) ℝ d) =
      scalarModelConnectionCoefficient (ASDGeometry.endKnot (K := K) side) z0
        (S.boundary side).val (S.boundary side).property.1 d x
  potentials : ∀ eta : actualBoundaryOneFormKernel S hS z0 side,
    ∃ (b : Fin 3 → Fin 3 → Model 3 → ℝ) (F : Fin 3 → Model 3 → ℝ),
      (∀ c i, ContinuousOn (b c i) domain) ∧
      (∀ c i, actualBoundaryUntwistedReadout S hS z0 side phase eta c i
        =ᵐ[volume.restrict domain] b c i) ∧
      (∀ c, F c (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 p) = 0) ∧
      ∀ c x, x ∈ domain → HasFDerivAt (F c) (modelCoordinateCovector (b c) x) x

theorem actualBoundaryLocalPhaseData_nonempty
    (hAb : AbelianBoundary S) (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    Nonempty (BoundaryLocalPhaseData S hS z0 side p) := by
  obtain ⟨U,hU,hp,hsub,psi,hpsi,hpsi0,hgrad,hactual⟩ :=
    exists_actualBoundaryLocalPotential S hS z0 side hAb p
  exact ⟨⟨U,hU,hp,hsub,psi,hpsi,hpsi0,hgrad,hactual⟩⟩

def actualBoundaryLocalPhaseData
    (hAb : AbelianBoundary S) (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    BoundaryLocalPhaseData S hS z0 side p :=
  Classical.choice (actualBoundaryLocalPhaseData_nonempty S hS z0 side hAb p)

/-- The SAME chosen coefficient family is reused by every finite path and
homotopy consumer. Its choice follows eta; the phase atlas precedes eta. -/
def actualBoundaryPotentialReadout (hAb : AbelianBoundary S)
    (eta : actualBoundaryOneFormKernel S hS z0 side)
    (a : Complement (ASDGeometry.endKnot (K := K) side)) : Fin 3 → Fin 3 → Model 3 → ℝ :=
  Classical.choose ((actualBoundaryLocalPhaseData S hS z0 side hAb a).potentials eta)

def actualBoundaryPotentialFunction (hAb : AbelianBoundary S)
    (eta : actualBoundaryOneFormKernel S hS z0 side)
    (a : Complement (ASDGeometry.endKnot (K := K) side)) : Fin 3 → Model 3 → ℝ :=
  Classical.choose (Classical.choose_spec
    ((actualBoundaryLocalPhaseData S hS z0 side hAb a).potentials eta))

theorem actualBoundaryPotential_properties (hAb : AbelianBoundary S)
    (eta : actualBoundaryOneFormKernel S hS z0 side)
    (a : Complement (ASDGeometry.endKnot (K := K) side)) :
    let A := actualBoundaryLocalPhaseData S hS z0 side hAb a
    let b := actualBoundaryPotentialReadout S hS z0 side hAb eta a
    let F := actualBoundaryPotentialFunction S hS z0 side hAb eta a
    (∀ c i, ContinuousOn (b c i) A.domain) ∧
    (∀ c i, actualBoundaryUntwistedReadout S hS z0 side A.phase eta c i
      =ᵐ[volume.restrict A.domain] b c i) ∧
    (∀ c, F c (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 a) = 0) ∧
    ∀ c z, z ∈ A.domain → HasFDerivAt (F c) (modelCoordinateCovector (b c) z) z :=
  Classical.choose_spec (Classical.choose_spec
    ((actualBoundaryLocalPhaseData S hS z0 side hAb a).potentials eta))

/-- Compatibility for the SAME canonical potential choices, from the
original scalar A-gradient and SAME eta AE equalities. -/
theorem actualBoundaryPotential_endpoint_compatibility (hAb : AbelianBoundary S)
    (eta : actualBoundaryOneFormKernel S hS z0 side)
    (a d : Complement (ASDGeometry.endKnot (K := K) side)) (z w : Model 3)
    (hzw : JoinedIn
      ((actualBoundaryLocalPhaseData S hS z0 side hAb a).domain ∩
        (actualBoundaryLocalPhaseData S hS z0 side hAb d).domain) z w) :
    rootEndpointTransport (actualBoundaryLocalPhaseData S hS z0 side hAb a).phase
        (actualBoundaryPotentialFunction S hS z0 side hAb eta a) z w =
      rootEndpointTransport (actualBoundaryLocalPhaseData S hS z0 side hAb d).phase
        (actualBoundaryPotentialFunction S hS z0 side hAb eta d) z w := by
  let A := actualBoundaryLocalPhaseData S hS z0 side hAb
  let b := actualBoundaryPotentialReadout S hS z0 side hAb eta
  let F := actualBoundaryPotentialFunction S hS z0 side hAb eta
  have hdata := actualBoundaryPotential_properties S hS z0 side hAb eta
  have hgrad (v : Model 3) (hv : v ∈ (A a).domain ∩ (A d).domain) :
      fderiv ℝ (A a).phase v = fderiv ℝ (A d).phase v := by
    have he : (fderiv ℝ (A a).phase v).toLinearMap =
        (fderiv ℝ (A d).phase v).toLinearMap := by
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      intro i
      exact ((A a).phase_gradient v hv.1 i).trans ((A d).phase_gradient v hv.2 i).symm
    ext e
    exact LinearMap.congr_fun he e
  apply rootEndpointTransport_eq_of_joinedIn (A a).domain (A d).domain
    (A a).domain_isOpen (A d).domain_isOpen (A a).phase (A d).phase
    ((A a).phase_smooth.differentiableOn (by norm_num))
    ((A d).phase_smooth.differentiableOn (by norm_num)) hgrad
    (actualBoundaryUntwistedReadout S hS z0 side (A a).phase eta)
    (actualBoundaryUntwistedReadout S hS z0 side (A d).phase eta)
    (b a) (b d) (F a) (F d) (hdata a).2.1 (hdata d).2.1
    (hdata a).1 (hdata d).1 ?_ (hdata a).2.2.2 (hdata d).2.2.2 z w hzw
  intro c i v hv
  exact congr_fun (actualBoundaryUntwistedReadout_phase_change
    S hS z0 side (A a).phase (A d).phase eta i v) c

/-- Genuine homotopy-square cell choices and edge compatibility are both
internal. This proves the finite-grid boundary equality; independence of
arbitrary path subdivisions and descent to the genuine group are separate
subsequent obligations. The same original A-gradient remains in `A`. -/
theorem exists_actualBoundaryEndpoint_homotopy_grid
    (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)}
    (p q : Path x y) (H : Path.Homotopy p q) :
    let A := actualBoundaryLocalPhaseData S hS z0 side hAb
    let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0
    let f : I × I → Model 3 := fun z => C (H (z.2,z.1))
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧
      ∃ N : ℕ, t N = 1 ∧
      ∃ cell : ℕ → ℕ → Complement (ASDGeometry.endKnot (K := K) side),
        (∀ i j, MapsTo f (Icc (t i) (t (i+1)) ×ˢ Icc (t j) (t (j+1)))
          (A (cell i j)).domain) ∧
        ∀ eta : actualBoundaryOneFormKernel S hS z0 side,
          let b := actualBoundaryPotentialReadout S hS z0 side hAb eta
          let F := actualBoundaryPotentialFunction S hS z0 side hAb eta
          (∀ a c i, ContinuousOn (b a c i) (A a).domain) ∧
          (∀ a c i, actualBoundaryUntwistedReadout S hS z0 side (A a).phase eta c i
            =ᵐ[volume.restrict (A a).domain] b a c i) ∧
          (∀ a c, F a c (C a) = 0) ∧
          (∀ a c z, z ∈ (A a).domain →
            HasFDerivAt (F a c) (modelCoordinateCovector (b a c) z) z) ∧
          rootGridRow (rootCoverHorizontal f t cell (fun a => (A a).phase) F) N N =
            rootGridRow (rootCoverHorizontal f t cell (fun a => (A a).phase) F) 0 N := by
  classical
  let A := actualBoundaryLocalPhaseData S hS z0 side hAb
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0
  let f : I × I → Model 3 := fun z => C (H (z.2,z.1))
  have hC : Continuous C :=
    (nativeConeModelCoordinates_isOpenEmbedding (ASDGeometry.endKnot (K := K) side) z0).continuous
  have hh : Continuous (fun z : I × I => H (z.2,z.1)) :=
    Continuous.comp (g := fun z : I × I => H z) (f := Prod.swap)
      H.toHomotopy.continuous continuous_swap
  have hf : Continuous f :=
    Continuous.comp (g := C) (f := fun z : I × I => H (z.2,z.1)) hC hh
  have hcovered : ∀ z : I × I, ∃ a, f z ∈ (A a).domain := by
    intro z
    exact ⟨H (z.2,z.1),(A (H (z.2,z.1))).center_mem⟩
  have hgrid := exists_rootEndpointCoverGrid f hf (fun a => (A a).domain)
    (fun a => (A a).domain_isOpen) hcovered
  let t := Classical.choose hgrid
  have ht := Classical.choose_spec hgrid
  let N := Classical.choose ht.2.2
  have hN := Classical.choose_spec ht.2.2
  let cell := Classical.choose hN.2
  have hcell := Classical.choose_spec hN.2
  refine ⟨t,ht.1,ht.2.1,N,hN.1,cell,hcell,?_⟩
  intro eta
  let b := actualBoundaryPotentialReadout S hS z0 side hAb eta
  let F := actualBoundaryPotentialFunction S hS z0 side hAb eta
  have hdata (a : Complement (ASDGeometry.endKnot (K := K) side)) :
      (∀ c i, ContinuousOn (b a c i) (A a).domain) ∧
      (∀ c i, actualBoundaryUntwistedReadout S hS z0 side (A a).phase eta c i
        =ᵐ[volume.restrict (A a).domain] b a c i) ∧
      (∀ c, F a c (C a) = 0) ∧
      ∀ c z, z ∈ (A a).domain →
        HasFDerivAt (F a c) (modelCoordinateCovector (b a c) z) z :=
    actualBoundaryPotential_properties S hS z0 side hAb eta a
  refine ⟨(fun a => (hdata a).1),(fun a => (hdata a).2.1),
    (fun a => (hdata a).2.2.1),(fun a => (hdata a).2.2.2),?_⟩
  have hcompat : ∀ a d z w, JoinedIn ((A a).domain ∩ (A d).domain) z w →
      rootEndpointTransport (A a).phase (F a) z w =
        rootEndpointTransport (A d).phase (F d) z w :=
    actualBoundaryPotential_endpoint_compatibility S hS z0 side hAb eta
  apply rootEndpointCoverGrid_fixedEnds f hf (fun a => (A a).domain)
    (fun a => (A a).phase) F hcompat t ht.1 ht.2.1 N hN.1 cell hcell
  · intro s
    simp only [f,Path.Homotopy.source]
  · intro s
    simp only [f,Path.Homotopy.target]

#print axioms actualBoundaryLocalPhaseData_nonempty
#print axioms actualBoundaryLocalPhaseData
#print axioms actualBoundaryPotential_properties
#print axioms actualBoundaryPotential_endpoint_compatibility
#print axioms exists_actualBoundaryEndpoint_homotopy_grid
end KnotHolonomy.ContractRevision20261031.ActualBoundaryEndpointHomotopyGrid
end
