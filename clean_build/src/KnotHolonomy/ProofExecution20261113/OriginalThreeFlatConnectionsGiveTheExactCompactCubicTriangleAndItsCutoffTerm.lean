import KnotHolonomy.ProofExecution20261113.OriginalCompactConeGreenFormulaKeepsTheEntirePhysicalCutoffFlux
import KnotHolonomy.ProofExecution20261113.OriginalHilbertColorsEmbedIsometricallyIntoThePhysicalThreeRows
import KnotHolonomy.ProofExecution20261113.OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalFlatTriangleHasTheActualTwoGreenTerms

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
open OriginalCompactConeGreenFormulaKeepsTheEntirePhysicalCutoffFlux
open OriginalHilbertColorsEmbedIsometricallyIntoThePhysicalThreeRows
open OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
open OriginalPhysicalFlatTriangleHasTheActualTwoGreenTerms
set_option maxHeartbeats 19500000
set_option maxRecDepth 11200

namespace KnotHolonomy.ProofExecution20261113.OriginalThreeFlatConnectionsGiveTheExactCompactCubicTriangleAndItsCutoffTerm

theorem the_three_actual_flat_cubic_densities_and_the_whole_native_cutoff_flux_have_integral_zero :
  ∀ (K : Representative) (B : SmoothConnection K) (ν : ℕ) (hν : 0 < (ν : ℝ)),
    let μ := patchedConeMeasure K (ν : ℝ)
    ∀ A C : SmoothConnection K,
    (∀ p, spatialRows ν A p = 0) → (∀ p, spatialRows ν B p = 0) →
    (∀ p, spatialRows ν C p = 0) →
    let D := fun (X Y : SmoothConnection K) p =>
      -(1/3 : ℝ) * inner ℝ (formRows ν X p - formRows ν Y p) (quadraticRows ν X Y p)
    ∃ a b : ConeSmoothOneForm K HilbertSU2,
    (∀ p v, SU2HilbertTrace.toMatrix (a p v) = A.val p v - B.val p v) ∧
    (∀ p v, SU2HilbertTrace.toMatrix (b p v) = C.val p v - B.val p v) ∧
    ∀ χ : Complement K → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    let flux := fun p : Complement K =>
      nativeConeOneFormInner K (ν : ℝ) 1 p
        (patchedConeHodgeTwo K (ν : ℝ) 1 p
          (scalarColoredWedge K p (mvfderiv (𝓡 3) χ p) (a p))) (b p)
    let g := fun p => χ p * (D A B p - D A C p - D C B p) + flux p
    Integrable g μ ∧ (∫ p, g p ∂μ) = 0 := by
  intro K B ν hν μ A C hA hB hC D
  let V := PiLp 2 (fun _ : Fin 3 => HilbertSU2)
  let E := fun a : V => traceRows (fun i => SU2HilbertTrace.toMatrix (a i))
  let read := fun (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K) =>
    (WithLp.toLp 2 (fun i => a p (patchedConeFrame K (ν : ℝ) 1 p i)) : V)
  let cov := hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) B.val B.property.1 B.property.2
  let curl := nativeSmoothHodgeD1 K hν.ne' 1 cov hcov
  obtain ⟨a, ha, haRead, haCurl⟩ :=
    the_native_hilbert_difference_and_its_curl_give_the_exact_two_physical_rows K B ν hν A
  obtain ⟨b, hb, hbRead, hbCurl⟩ :=
    the_native_hilbert_difference_and_its_curl_give_the_exact_two_physical_rows K B ν hν C
  have hi (x y : V) : inner ℝ (E x) (E y) = inner ℝ x y :=
    the_actual_three_color_rows_preserve_inner_products_norms_and_square_integrability_in_both_directions.1 x y
  have hpoint (p : Complement K) :
      D A B p - D A C p - D C B p =
        inner ℝ (read (curl a) p) (read b p) - inner ℝ (read a p) (read (curl b) p) := by
    let L := fun X Y : SmoothConnection K =>
      inner ℝ (formRows ν X p - formRows ν Y p)
        (spatialRows ν X p - (1/3 : ℝ) • quadraticRows ν X Y p)
    have hL (Y : SmoothConnection K) : L A Y = D A Y p := by
      unfold L D
      rw [hA, zero_sub, inner_neg_right, real_inner_smul_right, neg_mul]
    obtain ⟨htri, hflat⟩ :=
      the_mixed_terms_of_the_true_flat_triangle_are_the_two_actual_green_integrands
        K ν A B C p (hB p) (hC p)
    have hphys : L A B - L A C = L C B +
        (inner ℝ (E (read (curl a) p)) (E (read b p)) -
          inner ℝ (E (read a p)) (E (read (curl b) p))) := by
      have hca : E (read (curl a) p) =
          spatialRows ν A p - spatialRows ν B p - quadraticRows ν A B p := haCurl p
      have hcb : E (read (curl b) p) =
          spatialRows ν C p - spatialRows ν B p - quadraticRows ν C B p := hbCurl p
      have hra : E (read a p) = formRows ν A p - formRows ν B p := haRead p
      have hrb : E (read b p) = formRows ν C p - formRows ν B p := hbRead p
      rw [hca, hrb, hra, hcb]
      exact htri
    have hCB : L C B = D C B p := hflat
    rw [hL B, hL C, hCB, hi, hi] at hphys
    rw [hphys, add_sub_cancel_left]
  refine ⟨a, b, ha, hb, ?_⟩
  intro χ hχ hs flux g
  have hg : g = fun p => χ p * (inner ℝ (read (curl a) p) (read b p) -
      inner ℝ (read a p) (read (curl b) p)) + flux p := by
    funext p
    unfold g
    rw [hpoint]
  rw [hg]
  exact the_original_compact_green_identity_includes_the_exact_cutoff_wedge_without_global_integrability_of_the_two_forms
    K B ν hν a b χ hχ hs

end KnotHolonomy.ProofExecution20261113.OriginalThreeFlatConnectionsGiveTheExactCompactCubicTriangleAndItsCutoffTerm
