import KnotHolonomy.ProofExecution20261113.OriginalHilbertColorsEmbedIsometricallyIntoThePhysicalThreeRows
import KnotHolonomy.ProofExecution20261113.TheNativeCurlGreenPairingExtendsToOneBoundedDirectionAndTwoSquareIntegrableGraphs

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
open SingularAnalysis SU2HilbertTrace GaugeGeometry
open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
open OriginalHilbertColorsEmbedIsometricallyIntoThePhysicalThreeRows
open TheNativeCurlGreenPairingExtendsToOneBoundedDirectionAndTwoSquareIntegrableGraphs

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeGreenIdentityHoldsForTheEncodedPhysicalRows

theorem the_original_one_bounded_direction_green_identity_transports_to_the_same_physical_rows :
  ∀ (K : Representative) (B : SmoothConnection K) (ν : ℕ) (hν : 0 < (ν : ℝ)),
    let μ := patchedConeMeasure K (ν : ℝ)
    let V := PiLp 2 (fun _ : Fin 3 => HilbertSU2)
    let E := fun a : V => traceRows (fun i => SU2HilbertTrace.toMatrix (a i))
    let read := fun (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K) =>
      (WithLp.toLp 2 (fun i => a p (patchedConeFrame K (ν : ℝ) 1 p i)) : V)
    let cov := hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) B.val B.property.1 B.property.2
    let curl := nativeSmoothHodgeD1 K hν.ne' 1 cov hcov
    ∀ a b : ConeSmoothOneForm K HilbertSU2,
    let a' := fun p => E (read a p)
    let b' := fun p => E (read b p)
    let x := fun p => E (read (curl a) p)
    let y := fun p => E (read (curl b) p)
    MemLp a' 2 μ → MemLp b' 2 μ → MemLp x 2 μ → MemLp y 2 μ →
    ∀ M : ℝ, 0 ≤ M → (∀ᵐ p ∂μ, ‖a' p‖ ≤ M) →
    let f := fun p => inner ℝ (x p) (b' p)
    let g := fun p => inner ℝ (a' p) (y p)
    Integrable f μ ∧ Integrable g μ ∧
      (∫ p, f p ∂μ) = ∫ p, g p ∂μ := by
  intro K B ν hν μ V E read cov hcov curl a b a' b' x y ha hb hx hy M hM hbound f g
  obtain ⟨hi, hn, _e, _r, _he, _hr, hmem⟩ :=
    the_actual_three_color_rows_preserve_inner_products_norms_and_square_integrability_in_both_directions
  have hread (u : ConeSmoothOneForm K HilbertSU2) :
      MemLp (fun p => E (read u p)) 2 μ → MemLp (read u) 2 μ :=
    (hmem (Complement K) μ (read u)).mp
  have hnative : ∀ᵐ p ∂μ, ‖read a p‖ ≤ M := by
    filter_upwards [hbound] with p hp
    exact (hn (read a p)).symm.le.trans hp
  have hf : f = fun p => inner ℝ (read (curl a) p) (read b p) :=
    funext fun p => hi (read (curl a) p) (read b p)
  have hg : g = fun p => inner ℝ (read a p) (read (curl b) p) :=
    funext fun p => hi (read a p) (read (curl b) p)
  rw [hf, hg]
  exact the_smooth_cone_curl_has_the_integrable_green_identity_with_one_bounded_input
    K B ν hν a b (hread a ha) (hread b hb) (hread (curl a) hx) (hread (curl b) hy)
    M hM hnative

end KnotHolonomy.ProofExecution20261113.OriginalNativeGreenIdentityHoldsForTheEncodedPhysicalRows
