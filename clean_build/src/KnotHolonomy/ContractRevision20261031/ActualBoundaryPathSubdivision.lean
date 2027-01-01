import KnotHolonomy.ContractRevision20261031.ActualBoundaryEndpointHomotopyGrid
import KnotHolonomy.ContractRevision20261031.FixedRootPathSubdivision

/-!
The needed actual block-collapse direction of common refinement. The
original phase atlas and SAME eta potential choices are exactly those of
the homotopy-grid consumer. A finite cover subdivision exists internally.
Every admissible subdivision of a path lying in one original patch gives
that patch's endpoint transport, including arbitrary changes of the fine
charts. A closed path in that patch therefore gives identity transport.

This does not assert independence for arbitrary global subdivisions or a
genuine-group cocycle yet. No rho, normal form, holonomy number, smoothness
of eta, or rough curve value is introduced. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff unitInterval

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryPathSubdivision
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open ActualBoundaryKernelBalance NativeLocalConeCoordinateReadout
open ActualBoundaryEndpointHomotopyGrid FixedRootEndpointTransport FixedRootPathSubdivision

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

/-- The path subdivision and chart choices require no eta and precede it. -/
theorem exists_actualBoundaryPath_coverSubdivision (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y) :
    let A := actualBoundaryLocalPhaseData S hS z0 side hAb
    let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧
      ∃ N : ℕ, t N = 1 ∧
      ∃ chart : ℕ → Complement (ASDGeometry.endKnot (K := K) side),
        ∀ i < N, MapsTo (fun s => C (gamma s)) (Icc (t i) (t (i+1)))
          (A (chart i)).domain := by
  let A := actualBoundaryLocalPhaseData S hS z0 side hAb
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0
  have hC : Continuous C :=
    (nativeConeModelCoordinates_isOpenEmbedding (ASDGeometry.endKnot (K := K) side) z0).continuous
  have hc : Continuous (fun s : I => C (gamma s)) :=
    Continuous.comp (g := C) (f := fun s : I => gamma s) hC gamma.continuous
  apply exists_rootPathCoverSubdivision (fun s => C (gamma s)) hc (fun a => (A a).domain)
    (fun a => (A a).domain_isOpen)
  intro s
  exact ⟨gamma s,(A (gamma s)).center_mem⟩

/-- Arbitrary fine chart changes inside one actual coarse patch. The
compatibility used in the proof is internally derived from original A
and SAME eta, and the canonical potentials agree with the grid consumer. -/
theorem actualBoundaryPathSubdivision_oneChart
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side)
    (a : Complement (ASDGeometry.endKnot (K := K) side))
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y)
    (hcoarse : ∀ s, nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0
      (gamma s) ∈ (actualBoundaryLocalPhaseData S hS z0 side hAb a).domain)
    (t : ℕ → I) (hzero : t 0 = 0) (hmono : Monotone t)
    (N : ℕ) (hend : t N = 1)
    (chart : ℕ → Complement (ASDGeometry.endKnot (K := K) side))
    (hcover : ∀ i < N, MapsTo
      (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
      (Icc (t i) (t (i+1)))
      (actualBoundaryLocalPhaseData S hS z0 side hAb (chart i)).domain) :
    rootSubdivisionTransport
        (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
        t chart (fun d => (actualBoundaryLocalPhaseData S hS z0 side hAb d).phase)
        (actualBoundaryPotentialFunction S hS z0 side hAb eta) N =
      rootEndpointTransport (actualBoundaryLocalPhaseData S hS z0 side hAb a).phase
        (actualBoundaryPotentialFunction S hS z0 side hAb eta a)
        (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 x)
        (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 y) := by
  let A := actualBoundaryLocalPhaseData S hS z0 side hAb
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0
  let f : I → Model 3 := fun s => C (gamma s)
  have hC : Continuous C :=
    (nativeConeModelCoordinates_isOpenEmbedding (ASDGeometry.endKnot (K := K) side) z0).continuous
  have hf : Continuous f :=
    Continuous.comp (g := C) (f := fun s : I => gamma s) hC gamma.continuous
  have h := rootSubdivisionTransport_eq_oneChart f hf (fun d => (A d).domain)
    (fun d => (A d).phase) (actualBoundaryPotentialFunction S hS z0 side hAb eta)
    (actualBoundaryPotential_endpoint_compatibility S hS z0 side hAb eta)
    a hcoarse t hzero hmono N hend chart hcover
  simpa only [f,gamma.source,gamma.target] using h

/-- The literal finite transport around a genuine loop contained in one
actual potential patch is identity, for every admissible subdivision. -/
theorem actualBoundaryPathSubdivision_local_loop
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side)
    (a x : Complement (ASDGeometry.endKnot (K := K) side)) (gamma : Path x x)
    (hcoarse : ∀ s, nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0
      (gamma s) ∈ (actualBoundaryLocalPhaseData S hS z0 side hAb a).domain)
    (t : ℕ → I) (hzero : t 0 = 0) (hmono : Monotone t)
    (N : ℕ) (hend : t N = 1)
    (chart : ℕ → Complement (ASDGeometry.endKnot (K := K) side))
    (hcover : ∀ i < N, MapsTo
      (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
      (Icc (t i) (t (i+1)))
      (actualBoundaryLocalPhaseData S hS z0 side hAb (chart i)).domain) :
    rootSubdivisionTransport
        (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
        t chart (fun d => (actualBoundaryLocalPhaseData S hS z0 side hAb d).phase)
        (actualBoundaryPotentialFunction S hS z0 side hAb eta) N = id := by
  rw [actualBoundaryPathSubdivision_oneChart S hS z0 side hAb eta a gamma
    hcoarse t hzero hmono N hend chart hcover]
  funext v
  exact rootEndpointTransport_refl _ _ _ v

#print axioms exists_actualBoundaryPath_coverSubdivision
#print axioms actualBoundaryPathSubdivision_oneChart
#print axioms actualBoundaryPathSubdivision_local_loop
end KnotHolonomy.ContractRevision20261031.ActualBoundaryPathSubdivision
end
