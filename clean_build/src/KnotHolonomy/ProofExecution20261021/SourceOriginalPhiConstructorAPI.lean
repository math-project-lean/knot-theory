import KnotHolonomy.ProofExecution20261021.Task0608KernelPhiR1
import Batteries.Tactic.OpenPrivate

/-! SOURCE-ONLY DRAFT: exact alias of the already audited original generic Phi constructor.
The original g610k frozen publication is required. No physical input supplier is asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

open Set Function Filter Topology Manifold MeasureTheory Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry SphereIntegration
open FlatCorrespondence RepresentationDeformation
open SingularAnalysis SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261021.Task0608KernelClasses
open KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
open KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection
open KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.BirthMeridionalDeRham
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Handoff20261011.BirthMeridionalCohomology
open KnotHolonomy.Handoff20261011.BirthMeridionalRestriction
open KnotHolonomy.ProofContracts20261013.ConeSpatial
open KnotHolonomy.FullContracts20261013.AnalyticDomains
open KnotHolonomy.FullContracts20261013.IndexContracts
open scoped BigOperators ENNReal NNReal Manifold ContDiff InnerProductSpace
open scoped Matrix Matrix.Norms.Elementwise

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

open KnotHolonomy.ProofExecution20261021.Task0608KernelPhi

namespace KnotHolonomy.ProofExecution20261021.SourceOriginalPhiConstructorAPI

open private actual_phi_of_compact_harmonic from
  KnotHolonomy.ProofExecution20261021.Task0608KernelPhiR1

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalPhiConstructorAPI.LAST.txt"
    "PHI_CONSTRUCTOR:01:RESOLVED_PRIVATE_NOT_PASS")
  Lean.logInfo "PHI_CONSTRUCTOR:01:RESOLVED_PRIVATE_NOT_PASS"

/-- The exact existing original Phi constructor, with unchanged original K/H/A/metric. -/
theorem actualPhi_of_compact_harmonic :
  ∀(K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (rA : ℝ) (hrA : 0 < rA)
    (hcollar : NativeCollarNormalForm K A omega beta rA)
    (rgeo : ℝ) (hrgeo : 0 < rgeo) (hrgeoTube : rgeo < KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius K)
    (sgeo : Circle)
    (eta : Path.Homotopic.Quotient b
      (radialMeridianCircleMap K rgeo hrgeo hrgeoTube sgeo 1)),
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
        boundaryMatrixModule, boundaryMatrixTopology] using hreg
    let P0 := actualComplementReferencePaths K b
    let rho := complementFlatHolonomy K A hA hAr hflat b
    let mu := basedRadialMeridian K b rgeo hrgeo hrgeoTube sgeo eta
    (∀ c : meridionalH1Image rho mu,
      ∃ B : complementOriginalClosedOneForms K A hA,
      ∃ Bn : ConeSmoothOneForm K HilbertSU2,
        nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) Bn = 0 ∧
        NativeMemL2 K nu z0 (kphi_scalar_native_oneform K (fun p => Bn p)) ∧
        (∀ p v, toActual (Bn p v) = B.val p v) ∧
        (complementOriginalExactOneForms K A hA hAr).mkQ B =
          ((originalNativeMeridionalDeRhamEquiv K A hA hAr hflat b P0 mu).symm c).val) →
    (∀ (Bn : ConeSmoothOneForm K HilbertSU2)
      (hclosed : nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) Bn = 0)
      (hBn : NativeMemL2 K nu z0 (kphi_scalar_native_oneform K (fun p => Bn p))),
      let alpha := toH K nu z0 (kphi_scalar_native_oneform K (fun p => Bn p)) hBn
      ∃ xi h : H K nu,
        scalarProjectionH K nu h = 0 ∧
        kphi_actual_scalar_weak_gradient K hnu z0 A hA hAr xi (alpha - h) ∧
        (h, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph) →
    Nonempty ((minimalHessian K hnu z0 A hA hreg).toFun.ker ≃ₗ[ℝ]
      (groupCohomology.H0 (adjointRep rho) × meridionalH1Image rho mu)) :=
  @actual_phi_of_compact_harmonic

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalPhiConstructorAPI.LAST.txt"
    "PHI_CONSTRUCTOR:02:SOURCE_EOF_NOT_PASS")
  Lean.logInfo "PHI_CONSTRUCTOR:02:SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ProofExecution20261021.SourceOriginalPhiConstructorAPI
