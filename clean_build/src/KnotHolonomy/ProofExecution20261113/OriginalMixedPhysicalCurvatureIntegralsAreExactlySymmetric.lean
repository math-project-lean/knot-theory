import KnotHolonomy.ProofExecution20261113.OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
import KnotHolonomy.ProofExecution20261113.OriginalNativeGreenIdentityHoldsForTheEncodedPhysicalRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000
open KnotHolonomy.Family.KnotComplement
open SingularAnalysis SU2HilbertTrace SU2OneForm GaugeGeometry FixedConeBridge
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
attribute [local instance] nativeSU2Module
set_option maxHeartbeats 11500000
open OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
open OriginalNativeGreenIdentityHoldsForTheEncodedPhysicalRows

namespace KnotHolonomy.ProofExecution20261113.OriginalMixedPhysicalCurvatureIntegralsAreExactlySymmetric

theorem the_same_two_linearized_curvatures_pair_symmetrically_against_the_other_connection_difference :
  ∀ (K : Representative) (B : SmoothConnection K) (ν : ℕ) (hν : 0 < (ν : ℝ)),
    let μ := patchedConeMeasure K (ν : ℝ)
    ∀ A C : SmoothConnection K,
    let a' := fun p => formRows ν A p - formRows ν B p
    let b' := fun p => formRows ν C p - formRows ν B p
    let x := fun p => spatialRows ν A p - spatialRows ν B p - quadraticRows ν A B p
    let y := fun p => spatialRows ν C p - spatialRows ν B p - quadraticRows ν C B p
    MemLp a' 2 μ → MemLp b' 2 μ → MemLp x 2 μ → MemLp y 2 μ →
    ∀ M : ℝ, 0 ≤ M → (∀ᵐ p ∂μ, ‖a' p‖ ≤ M) →
    let f := fun p => inner ℝ (x p) (b' p)
    let g := fun p => inner ℝ (a' p) (y p)
    Integrable f μ ∧ Integrable g μ ∧
      (∫ p, f p ∂μ) = ∫ p, g p ∂μ := by
  intro K B ν hν μ A C a' b' x y
  obtain ⟨a,_,ha,hx⟩ :=
    the_native_hilbert_difference_and_its_curl_give_the_exact_two_physical_rows K B ν hν A
  obtain ⟨b,_,hb,hy⟩ :=
    the_native_hilbert_difference_and_its_curl_give_the_exact_two_physical_rows K B ν hν C
  let V := PiLp 2 (fun _ : Fin 3 => HilbertSU2)
  let E := fun v : V => traceRows (fun i => SU2HilbertTrace.toMatrix (v i))
  let read := fun (u : ConeSmoothOneForm K HilbertSU2) (p : Complement K) =>
    (WithLp.toLp 2 (fun i => u p (patchedConeFrame K (ν : ℝ) 1 p i)) : V)
  let cov := hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) B.val B.property.1 B.property.2
  let curl := nativeSmoothHodgeD1 K hν.ne' 1 cov hcov
  have ha' : a' = fun p => E (read a p) := funext fun p => (ha p).symm
  have hb' : b' = fun p => E (read b p) := funext fun p => (hb p).symm
  have hx' : x = fun p => E (read (curl a) p) := funext fun p => (hx p).symm
  have hy' : y = fun p => E (read (curl b) p) := funext fun p => (hy p).symm
  rw [ha',hb',hx',hy']
  exact the_original_one_bounded_direction_green_identity_transports_to_the_same_physical_rows
    K B ν hν a b

end KnotHolonomy.ProofExecution20261113.OriginalMixedPhysicalCurvatureIntegralsAreExactlySymmetric
