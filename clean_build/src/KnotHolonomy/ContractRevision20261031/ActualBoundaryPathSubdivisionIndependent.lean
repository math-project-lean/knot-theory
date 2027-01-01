import KnotHolonomy.ContractRevision20261031.ActualBoundaryPathSubdivision
import KnotHolonomy.ContractRevision20261031.FixedRootSubdivisionMaxGrid

/-!
The SAME actual eta, phase atlas and potential choices give equal endpoint
maps for two genuine finite subdivisions of one original complement path.
Compatibility is supplied internally from the original scalar A-gradient
and the same actual AE readout. The neutral max-grid proof supplies all
cell inclusions and constant boundaries. The final existence consumer
chooses an admissible subdivision before eta, then proves independence
against every other finite admissible subdivision. No rho, original
holonomy value, new regularity, or rough L2 curve trace is an input.

This is a finite-path edge, not yet genuine-group descent or the Seifert
injection. SOURCE_ONLY until native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff unitInterval

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryPathSubdivisionIndependent
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open ActualBoundaryKernelBalance NativeLocalConeCoordinateReadout
open ActualBoundaryEndpointHomotopyGrid ActualBoundaryPathSubdivision
open FixedRootEndpointTransport FixedRootPathSubdivision FixedRootSubdivisionMaxGrid

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

/-- The actual max-grid comparison consumes only intermediate subdivision
certificates; the phase/eta compatibility is internally derived. -/
theorem actualBoundaryPathSubdivision_independent
    (hAb : AbelianBoundary S) (eta : actualBoundaryOneFormKernel S hS z0 side)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y)
    (t : ℕ → I) (ht0 : t 0 = 0) (ht : Monotone t) (N : ℕ) (htN : t N = 1)
    (chartT : ℕ → Complement (ASDGeometry.endKnot (K := K) side))
    (hT : ∀ i < N, MapsTo
      (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
      (Icc (t i) (t (i+1)))
      (actualBoundaryLocalPhaseData S hS z0 side hAb (chartT i)).domain)
    (r : ℕ → I) (hr0 : r 0 = 0) (hr : Monotone r) (M : ℕ) (hrM : r M = 1)
    (chartR : ℕ → Complement (ASDGeometry.endKnot (K := K) side))
    (hR : ∀ j < M, MapsTo
      (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
      (Icc (r j) (r (j+1)))
      (actualBoundaryLocalPhaseData S hS z0 side hAb (chartR j)).domain) :
    rootSubdivisionTransport
        (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
        t chartT (fun a => (actualBoundaryLocalPhaseData S hS z0 side hAb a).phase)
        (actualBoundaryPotentialFunction S hS z0 side hAb eta) N =
      rootSubdivisionTransport
        (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0 (gamma s))
        r chartR (fun a => (actualBoundaryLocalPhaseData S hS z0 side hAb a).phase)
        (actualBoundaryPotentialFunction S hS z0 side hAb eta) M := by
  let A := actualBoundaryLocalPhaseData S hS z0 side hAb
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0
  let f : I → Model 3 := fun s => C (gamma s)
  have hC : Continuous C :=
    (nativeConeModelCoordinates_isOpenEmbedding (ASDGeometry.endKnot (K := K) side) z0).continuous
  have hf : Continuous f :=
    Continuous.comp (g := C) (f := fun s : I => gamma s) hC gamma.continuous
  exact rootSubdivisionTransport_eq_via_maxGrid f hf (fun a => (A a).domain)
    (fun a => (A a).phase) (actualBoundaryPotentialFunction S hS z0 side hAb eta)
    (actualBoundaryPotential_endpoint_compatibility S hS z0 side hAb eta)
    t ht0 ht N htN chartT hT r hr0 hr M hrM chartR hR

/-- The reference subdivision is internally chosen from the original
path and phase cover before eta. Independence is then proved for SAME eta
and SAME potential choices against any finite admissible subdivision. -/
theorem exists_actualBoundaryPath_independentSubdivision
    (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y) :
    let A := actualBoundaryLocalPhaseData S hS z0 side hAb
    let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) z0
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧
      ∃ N : ℕ, t N = 1 ∧
      ∃ chartT : ℕ → Complement (ASDGeometry.endKnot (K := K) side),
        (∀ i < N, MapsTo (fun s => C (gamma s)) (Icc (t i) (t (i+1)))
          (A (chartT i)).domain) ∧
        ∀ eta : actualBoundaryOneFormKernel S hS z0 side,
          ∀ (r : ℕ → I), r 0 = 0 → Monotone r →
          ∀ M : ℕ, r M = 1 →
          ∀ chartR : ℕ → Complement (ASDGeometry.endKnot (K := K) side),
            (∀ j < M, MapsTo (fun s => C (gamma s)) (Icc (r j) (r (j+1)))
              (A (chartR j)).domain) →
            rootSubdivisionTransport (fun s => C (gamma s)) t chartT
                (fun a => (A a).phase) (actualBoundaryPotentialFunction S hS z0 side hAb eta) N =
              rootSubdivisionTransport (fun s => C (gamma s)) r chartR
                (fun a => (A a).phase) (actualBoundaryPotentialFunction S hS z0 side hAb eta) M := by
  classical
  have hdata := exists_actualBoundaryPath_coverSubdivision S hS z0 side hAb gamma
  let t := Classical.choose hdata
  have ht := Classical.choose_spec hdata
  let N := Classical.choose ht.2.2
  have hN := Classical.choose_spec ht.2.2
  let chartT := Classical.choose hN.2
  have hT := Classical.choose_spec hN.2
  refine ⟨t,ht.1,ht.2.1,N,hN.1,chartT,hT,?_⟩
  intro eta r hr0 hr M hrM chartR hR
  exact actualBoundaryPathSubdivision_independent S hS z0 side hAb eta gamma
    t ht.1 ht.2.1 N hN.1 chartT hT r hr0 hr M hrM chartR hR

#print axioms actualBoundaryPathSubdivision_independent
#print axioms exists_actualBoundaryPath_independentSubdivision
end KnotHolonomy.ContractRevision20261031.ActualBoundaryPathSubdivisionIndependent
end
