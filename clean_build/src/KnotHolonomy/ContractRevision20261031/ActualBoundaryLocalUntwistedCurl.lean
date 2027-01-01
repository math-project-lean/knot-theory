import KnotHolonomy.ContractRevision20261031.ActualBoundaryCoordinatePrimitive
import KnotHolonomy.ContractRevision20261031.ActualBoundaryModelWeakCurl
import KnotHolonomy.ContractRevision20261031.FixedWeakAbelianCurlUntwist

/-!
The local phase is constructed from the ORIGINAL flat diagonal boundary
connection before the unknown eta is chosen. Its two rotated real root
readouts satisfy ordinary weak curl on that same actual open patch.
All weak equations, compact-test admission and integrability come from
the original closed kernel. The functions are still its literal rough
representatives; a later C0/AE supplier must be used before curve values.
SOURCE_ONLY until matching native and recursive-axiom receipts pass.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryLocalUntwistedCurl
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2Coordinates SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ActualBoundaryKernelBalance ActualClosedScalarModelWeak ActualAbelianRootReadouts
open ActualBoundaryCoordinatePrimitive ActualBoundaryModelWeakCurl FixedWeakAbelianCurlUntwist

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

def actualBoundaryUntwistedRootReal (psi : Model 3 → ℝ)
    (eta : actualBoundaryOneFormKernel S hS z0 side) : Fin 3 → Model 3 → ℝ :=
  rotatedRootReal psi
    (fun i => actualBoundaryModelOneFormReadout S hS z0 side eta i rootReal)
    (fun i => actualBoundaryModelOneFormReadout S hS z0 side eta i rootImag)

def actualBoundaryUntwistedRootImag (psi : Model 3 → ℝ)
    (eta : actualBoundaryOneFormKernel S hS z0 side) : Fin 3 → Model 3 → ℝ :=
  rotatedRootImag psi
    (fun i => actualBoundaryModelOneFormReadout S hS z0 side eta i rootReal)
    (fun i => actualBoundaryModelOneFormReadout S hS z0 side eta i rootImag)

/-- The only phase/patch inputs are constructed internally from the
approved original Abelian boundary assumptions, before every eta. -/
theorem exists_actualBoundaryLocalUntwistedCurl
    (hAb : AbelianBoundary S)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    ∃ V : Set (Model 3), IsOpen V ∧
      SphereChart.euclideanCoordinates (complementCoordinates
        (ASDGeometry.endKnot (K := K) side) z0 p) ∈ V ∧
      V ⊆ scalarModelOpen (ASDGeometry.endKnot (K := K) side) z0 ∧
      ∃ psi : Model 3 → ℝ, ContDiffOn ℝ ∞ psi V ∧
        psi (SphereChart.euclideanCoordinates (complementCoordinates
          (ASDGeometry.endKnot (K := K) side) z0 p)) = 0 ∧
        (∀ x ∈ V, ∀ d : Fin 3,
          fderiv ℝ psi x (EuclideanSpace.basisFun (Fin 3) ℝ d) =
            scalarModelConnectionCoefficient (ASDGeometry.endKnot (K := K) side) z0
              (S.boundary side).val (S.boundary side).property.1 d x) ∧
        ∀ (eta : actualBoundaryOneFormKernel S hS z0 side) (k : Fin 3)
          (phi : Model 3 → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ V →
          (Integrable (ordinaryCurlTest (actualBoundaryUntwistedRootReal S hS z0 side psi eta)
              (coneHodgeFirst k) (coneHodgeSecond k) phi) ∧
            (∫ x : Model 3, ordinaryCurlTest (actualBoundaryUntwistedRootReal S hS z0 side psi eta)
              (coneHodgeFirst k) (coneHodgeSecond k) phi x) = 0) ∧
          (Integrable (ordinaryCurlTest (actualBoundaryUntwistedRootImag S hS z0 side psi eta)
              (coneHodgeFirst k) (coneHodgeSecond k) phi) ∧
            (∫ x : Model 3, ordinaryCurlTest (actualBoundaryUntwistedRootImag S hS z0 side psi eta)
              (coneHodgeFirst k) (coneHodgeSecond k) phi x) = 0) := by
  obtain ⟨V,hV,hpV,hVU,psi,hpsi,hpsi0,hgrad⟩ :=
    exists_actualBoundaryCoordinateScalarPrimitive S hAb side z0 p
  refine ⟨V,hV,hpV,hVU,psi,hpsi,hpsi0,hgrad,?_⟩
  intro eta k phi hphi hc hsub
  let a := scalarModelConnectionCoefficient (ASDGeometry.endKnot (K := K) side) z0
    (S.boundary side).val (S.boundary side).property.1
  let u := fun i => actualBoundaryModelOneFormReadout S hS z0 side eta i rootReal
  let v := fun i => actualBoundaryModelOneFormReadout S hS z0 side eta i rootImag
  have hw (test : Model 3 → ℝ) (ht : ContDiff ℝ ∞ test) (htc : HasCompactSupport test)
      (htsub : tsupport test ⊆ V) :
      (Integrable (rootRealCurlTest a u v (coneHodgeFirst k) (coneHodgeSecond k) test) ∧
        (∫ x : Model 3, rootRealCurlTest a u v (coneHodgeFirst k) (coneHodgeSecond k) test x) = 0) ∧
      (Integrable (rootImagCurlTest a u v (coneHodgeFirst k) (coneHodgeSecond k) test) ∧
        (∫ x : Model 3, rootImagCurlTest a u v (coneHodgeFirst k) (coneHodgeSecond k) test x) = 0) :=
    actualBoundaryOneFormKernel_model3_root_weak_curl S hS z0 side hAb eta k
      test ht htc (htsub.trans hVU)
  exact weak_root_curl_untwist V hV a u v psi hpsi hgrad
    (coneHodgeFirst k) (coneHodgeSecond k) hw phi hphi hc hsub

#print axioms exists_actualBoundaryLocalUntwistedCurl
end KnotHolonomy.ContractRevision20261031.ActualBoundaryLocalUntwistedCurl
end
