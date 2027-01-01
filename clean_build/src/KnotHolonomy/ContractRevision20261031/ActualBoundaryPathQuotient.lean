import KnotHolonomy.ContractRevision20261031.ActualBoundaryPathSubdivisionIndependent
import KnotHolonomy.ContractRevision20261031.FixedRootHomotopyBoundaryReadback

/-!
The finite transport of the SAME actual boundary field descends to the
GENUINE endpoint-relative path homotopy quotient of the original
complement. A finite cover subdivision is internally chosen before eta.
The max-grid comparison identifies it with any other admissible finite
subdivision. The actual homotopy grid then identifies the endpoint maps
of homotopic paths, with both boundary subdivisions supplied internally.

The original phase atlas, phase gradients, root rotation angle 2*psi and
same eta potentials are unchanged. No representation, meridian holonomy
value, normal form or rough curve value is an input. This is the necessary
path-quotient edge; it does not yet assert the loop cocycle, its Seifert
injection or identification with a separately constructed A-transport.
SOURCE_ONLY until matching native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff unitInterval

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryPathQuotient
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open ActualBoundaryKernelBalance NativeLocalConeCoordinateReadout
open ActualBoundaryEndpointHomotopyGrid ActualBoundaryPathSubdivision
open ActualBoundaryPathSubdivisionIndependent
open FixedRootEndpointTransport FixedRootEndpointGrid FixedRootEndpointHomotopyGrid
open FixedRootPathSubdivision FixedRootHomotopyBoundaryReadback

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

/-- Only the finite cover data already supplied for the actual path.
Its internally chosen value below does not depend on eta. -/
structure BoundaryPathCoverData (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y) where
  t : ℕ → I
  zero : t 0 = 0
  monotone : Monotone t
  N : ℕ
  one : t N = 1
  chart : ℕ → Complement (ASDGeometry.endKnot (K := K) side)
  cover : ∀ i < N, MapsTo
    (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
    (Icc (t i) (t (i+1)))
    (actualBoundaryLocalPhaseData S hS z0 side hAb (chart i)).domain

theorem actualBoundaryPathCoverData_nonempty (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y) :
    Nonempty (BoundaryPathCoverData S hS z0 side hAb gamma) := by
  have hdata := exists_actualBoundaryPath_coverSubdivision S hS z0 side hAb gamma
  let t := Classical.choose hdata
  have ht := Classical.choose_spec hdata
  let N := Classical.choose ht.2.2
  have hN := Classical.choose_spec ht.2.2
  let chart := Classical.choose hN.2
  have hc := Classical.choose_spec hN.2
  exact ⟨⟨t,ht.1,ht.2.1,N,hN.1,chart,hc⟩⟩

def actualBoundaryPathCoverData (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y) :
    BoundaryPathCoverData S hS z0 side hAb gamma :=
  Classical.choice (actualBoundaryPathCoverData_nonempty S hS z0 side hAb gamma)

/-- The original path and phase cover determine the finite choice before
eta. The same eta potential family is used on every edge. -/
def actualBoundaryPathEndpointTransport (hAb : AbelianBoundary S)
    (eta : actualBoundaryOneFormKernel S hS z0 side)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y) :
    (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  let d := actualBoundaryPathCoverData S hS z0 side hAb gamma
  rootSubdivisionTransport
    (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
    d.t d.chart (fun a => (actualBoundaryLocalPhaseData S hS z0 side hAb a).phase)
    (actualBoundaryPotentialFunction S hS z0 side hAb eta) d.N

/-- Every admissible finite subdivision reads the same internally chosen
actual endpoint map. All overlap compatibility is derived internally. -/
theorem actualBoundaryPathEndpointTransport_eq_subdivision
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y)
    (t : ℕ → I) (ht0 : t 0 = 0) (ht : Monotone t) (N : ℕ) (htN : t N = 1)
    (chart : ℕ → Complement (ASDGeometry.endKnot (K := K) side))
    (hcover : ∀ i < N, MapsTo
      (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
      (Icc (t i) (t (i+1)))
      (actualBoundaryLocalPhaseData S hS z0 side hAb (chart i)).domain) :
    actualBoundaryPathEndpointTransport S hS z0 side hAb eta gamma =
      rootSubdivisionTransport
        (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
        t chart (fun a => (actualBoundaryLocalPhaseData S hS z0 side hAb a).phase)
        (actualBoundaryPotentialFunction S hS z0 side hAb eta) N := by
  let d := actualBoundaryPathCoverData S hS z0 side hAb gamma
  exact actualBoundaryPathSubdivision_independent S hS z0 side hAb eta gamma
    d.t d.zero d.monotone d.N d.one d.chart d.cover t ht0 ht N htN chart hcover

/-- The two boundary subdivisions are extracted from the SAME actual
homotopy grid. This is equality on genuine original paths, with no input
representation or assumed homotopy invariance. -/
theorem actualBoundaryPathEndpointTransport_homotopy
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)}
    (p q : Path x y) (H : Path.Homotopy p q) :
    actualBoundaryPathEndpointTransport S hS z0 side hAb eta p =
      actualBoundaryPathEndpointTransport S hS z0 side hAb eta q := by
  let A := actualBoundaryLocalPhaseData S hS z0 side hAb
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0
  let F := actualBoundaryPotentialFunction S hS z0 side hAb eta
  let f : I × I → Model 3 := fun z => C (H (z.2,z.1))
  have hgrid := exists_actualBoundaryEndpoint_homotopy_grid S hS z0 side hAb p q H
  let t := Classical.choose hgrid
  have ht := Classical.choose_spec hgrid
  let N := Classical.choose ht.2.2
  have hN := Classical.choose_spec ht.2.2
  let cell := Classical.choose hN.2
  have hc := Classical.choose_spec hN.2
  have hcell := hc.1
  have hboundary := (hc.2 eta).2.2.2.2
  have htzero : t 0=0 := ht.1
  have htone : t N=1 := hN.1
  have htmono : Monotone t := ht.2.1
  have hpread (s : I) : f (s,t 0) = C (p s) := by
    change C (H (t 0,s)) = C (p s)
    rw [htzero]
    exact congrArg C (H.apply_zero s)
  have hqread (s : I) : f (s,t N) = C (q s) := by
    change C (H (t N,s)) = C (q s)
    rw [htone]
    exact congrArg C (H.apply_one s)
  have hpcover := rootCoverBoundary_cover f t cell (fun a => (A a).domain)
    htmono hcell 0 (fun s => C (p s)) hpread
  have hqcover := rootCoverBoundary_cover f t cell (fun a => (A a).domain)
    htmono hcell N (fun s => C (q s)) hqread
  have hp := actualBoundaryPathEndpointTransport_eq_subdivision S hS z0 side hAb eta p
    t htzero htmono N htone (fun i => cell i 0) (fun i _ => hpcover i)
  have hq := actualBoundaryPathEndpointTransport_eq_subdivision S hS z0 side hAb eta q
    t htzero htmono N htone (fun i => cell i N) (fun i _ => hqcover i)
  have hbottom := rootCoverBoundary_transport f t cell (fun a => (A a).phase) F
    0 (fun s => C (p s)) hpread N
  have htop := rootCoverBoundary_transport f t cell (fun a => (A a).phase) F
    N (fun s => C (q s)) hqread N
  exact hp.trans (hbottom.symm.trans (hboundary.symm.trans (htop.trans hq.symm)))

/-- A genuine endpoint-relative path class now has an internally
constructed endpoint map. Multiplication and the loop cocycle are later
finite-path consumers; no representation is assumed here. -/
def actualBoundaryPathClassEndpointTransport (hAb : AbelianBoundary S)
    (eta : actualBoundaryOneFormKernel S hS z0 side)
    (x y : Complement (ASDGeometry.endKnot (K := K) side)) :
    Path.Homotopic.Quotient x y → ((Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  Quotient.lift (actualBoundaryPathEndpointTransport S hS z0 side hAb eta)
    (fun p q h => h.elim (fun H =>
      actualBoundaryPathEndpointTransport_homotopy S hS z0 side hAb eta p q H))

theorem actualBoundaryPathClassEndpointTransport_mk (hAb : AbelianBoundary S)
    (eta : actualBoundaryOneFormKernel S hS z0 side)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (p : Path x y) :
    actualBoundaryPathClassEndpointTransport S hS z0 side hAb eta x y
        (Path.Homotopic.Quotient.mk p) =
      actualBoundaryPathEndpointTransport S hS z0 side hAb eta p := rfl

#print axioms actualBoundaryPathCoverData_nonempty
#print axioms actualBoundaryPathCoverData
#print axioms actualBoundaryPathEndpointTransport
#print axioms actualBoundaryPathEndpointTransport_eq_subdivision
#print axioms actualBoundaryPathEndpointTransport_homotopy
#print axioms actualBoundaryPathClassEndpointTransport
#print axioms actualBoundaryPathClassEndpointTransport_mk
end KnotHolonomy.ContractRevision20261031.ActualBoundaryPathQuotient
end
