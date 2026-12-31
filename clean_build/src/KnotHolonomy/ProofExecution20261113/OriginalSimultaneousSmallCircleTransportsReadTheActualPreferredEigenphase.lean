import KnotHolonomy.ProofExecution20261113.OriginalPreferredEigenlineReadsTheFullMinusReferenceDeckPhase
import KnotHolonomy.ProofExecution20261113.OriginalPeripheralHolonomiesUseTheSameFrameForEveryFramingCorrection
import KnotHolonomy.ProofExecution20261113.OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.FullContracts20261013
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900
open KnotHolonomy.Dots.Interface KnotHolonomy.Dots.V2
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ProofExecution20261113
open OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
open OriginalPeripheralHolonomiesUseTheSameFrameForEveryFramingCorrection
open OriginalPreferredEigenlineReadsTheFullMinusReferenceDeckPhase
set_option maxHeartbeats 24000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSimultaneousSmallCircleTransportsReadTheActualPreferredEigenphase

private theorem corrected_deck (freq v : ℝ) (n : ℤ) :
    deckHolonomy freq v (Multiplicative.ofAdd (1, 0)) ^ (-n) *
      deckHolonomy freq v (Multiplicative.ofAdd (0, 1)) =
    deckHolonomy freq v (Multiplicative.ofAdd (-n, 1)) := by
  rw [← map_zpow, ← map_mul]
  apply congrArg (deckHolonomy freq v)
  change Multiplicative.ofAdd ((-n) • ((1, 0) : ℤ × ℤ) + (0, 1)) =
    Multiplicative.ofAdd (-n, 1)
  apply congrArg Multiplicative.ofAdd
  apply Prod.ext
  · change (-n) • (1 : ℤ) + 0 = -n
    rw [Int.zsmul_eq_mul, mul_one, add_zero]
  · change (-n) • (0 : ℤ) + 1 = 1
    rw [smul_zero, zero_add]

private theorem combine_frames (q g A D T : SU2)
    (hA : T = q * A * q⁻¹) (hD : T = g * D * g⁻¹) :
    A = (q⁻¹ * g) * D * (q⁻¹ * g)⁻¹ := by
  calc
    A = q⁻¹ * T * q := by rw [hA]; group
    _ = _ := by rw [hD]; group

theorem the_two_physical_based_frames_at_each_radius_give_the_original_preferred_phase_from_the_same_four_small_circle_transports :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let lam := oldResidue m x
    let freq := (x : ℝ)
    let βR := sourceBeta m hm freq (targetReferenceBeta m hm freq)
    let βF := sourceBeta m hm freq (targetFullNativeBeta m hm (targetFullResidueParameter m hm lam))
    ∃ R F : FlatConnection K,
      R.val.val = (referenceB m hm freq).form ∧ F.val.val = (residueB m hm lam).form ∧
      BetaSmooth βR ∧ BetaSmooth βF ∧ 0 < r0 m hm ∧
      NativeCollarNormalForm K R.val.val freq βR (r0 m hm) ∧
      NativeCollarNormalForm K F.val.val freq βF (r0 m hm) ∧
      ∀ (r : ℝ) (hr : 0 < r) (ht : r < tubeRadius K),
        let y := radialTubePoint K r hr ht (1, 1)
        ∃ μ lon : Path y y,
          (∀ t, (μ t).val = tubeMap K (1, r • circleCoordinates (positiveLoop t))) ∧
          (∀ t, (lon t).val = tubeMap K (positiveLoop t, r • circleCoordinates 1)) ∧
          ∀ (vR vF : ℝ),
            holonomy R y (FundamentalGroup.fromPath ⟦μ⟧) =
              deckHolonomy freq vR (Multiplicative.ofAdd (1, 0)) →
            holonomy R y (FundamentalGroup.fromPath ⟦lon⟧) =
              deckHolonomy freq vR (Multiplicative.ofAdd (0, 1)) →
            holonomy F y (FundamentalGroup.fromPath ⟦μ⟧) =
              deckHolonomy freq vF (Multiplicative.ofAdd (1, 0)) →
            holonomy F y (FundamentalGroup.fromPath ⟦lon⟧) =
              deckHolonomy freq vF (Multiplicative.ofAdd (0, 1)) →
            Complex.exp (((2 * Real.pi * (vF - vR) : ℝ) : ℂ) * Complex.I) =
              Complex.exp ((((KnotHolonomy.concretePhaseModel m hm).beta
                (2 * Real.pi * (x : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  intro m hm x hx K lam freq βR βF
  obtain ⟨R, F, hR, hF, ⟨qR, hqR⟩, ⟨qF, hqF⟩, hsR, hsF, hr₀, hcR, hcF, _⟩ :=
    the_two_actual_based_collar_gauges_supply_flat_source_normal_forms_with_the_original_holonomies_and_longitudes
      m hm lam
  refine ⟨R, F, hR, hF, hsR, hsF, hr₀, hcR, hcF, ?_⟩
  intro r hr ht y
  obtain ⟨μ, lon, hμ, hlon, hframes⟩ :=
    one_actual_frame_per_connection_simultaneously_reads_the_meridian_and_every_corrected_longitude_at_each_small_radius
      K r hr ht
  refine ⟨μ, lon, hμ, hlon, ?_⟩
  intro vR vF hRμ hRL hFμ hFL
  obtain ⟨gR, _, _, hcorrR⟩ := hframes R
  obtain ⟨gF, hmerF, _, hcorrF⟩ := hframes F
  have hRpref := hcorrR (correctionInteger m)
  have hFpref := hcorrF (correctionInteger m)
  rw [hRμ, hRL, corrected_deck] at hRpref
  rw [hFμ, hFL, corrected_deck] at hFpref
  rw [hFμ] at hmerF
  have hphase :=
    the_actual_preferred_eigenline_cancels_the_same_integer_framing_and_uses_two_independent_based_frames
      m hm x hx
  exact hphase.2 vR vF (qR⁻¹ * gR) (qF⁻¹ * gF)
    (combine_frames qR gR _ _ _ (hqR (preferredLongitude m)) hRpref)
    (combine_frames qF gF _ _ _ (hqF (complementMeridian K)) hmerF)
    (combine_frames qF gF _ _ _ (hqF (preferredLongitude m)) hFpref)

end KnotHolonomy.ProofExecution20261113.OriginalSimultaneousSmallCircleTransportsReadTheActualPreferredEigenphase
