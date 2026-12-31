import KnotHolonomy.ProofExecution20261113.OriginalPeripheralPairUsesOneRadialPathAtEveryPositiveTubeRadius
import KnotHolonomy.ProofExecution20261018.Task0204RadialLongitude
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementGaugeClassification
import KnotHolonomy.FullContracts20261013.FloerConstruction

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
open Set Function
open scoped Topology Manifold ContDiff
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Annular
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Topology.CircleFundamentalGroup
open private longitudeAnnulusMap from KnotHolonomy.ProofExecution20261018.Task0204RadialLongitude
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 11200000
set_option maxRecDepth 11800
open KnotHolonomy.Family.KnotFramingCorrection
open KnotHolonomy.ProofExecution20261113.OriginalPeripheralPairUsesOneRadialPathAtEveryPositiveTubeRadius
set_option maxHeartbeats 15200000

namespace KnotHolonomy.ProofExecution20261113.OriginalPeripheralHolonomiesUseTheSameFrameForEveryFramingCorrection

private theorem based_loop_transport {K : Representative} (A : FlatConnection K)
    {b y : Complement K} (η : Path b y) (γ : Path y y) :
    let U := complementFlatTransport K A.val.val A.val.property.1 A.val.property.2 A.property
      (Path.Homotopic.Quotient.mk η)
    holonomy A b (FundamentalGroup.fromPath ⟦(η.trans γ).trans η.symm⟧) =
      MulAut.conj U⁻¹ (holonomy A y (FundamentalGroup.fromPath ⟦γ⟧)) := by
  intro U
  let P := Path.Homotopic.Quotient.mk η
  let Q := Path.Homotopic.Quotient.mk γ
  let V := holonomy A y (FundamentalGroup.fromPath ⟦γ⟧)
  change complementFlatTransport K A.val.val A.val.property.1 A.val.property.2 A.property
    ((P.trans Q).trans P.symm) = U⁻¹ * V * (U⁻¹)⁻¹
  unfold complementFlatTransport
  rw [parallelFrameTransport_trans, parallelFrameTransport_trans, parallelFrameTransport_symm]
  change U⁻¹ * (V * U) = U⁻¹ * V * (U⁻¹)⁻¹
  rw [inv_inv, mul_assoc]

theorem one_actual_frame_per_connection_simultaneously_reads_the_meridian_and_every_corrected_longitude_at_each_small_radius :
  ∀ (K : Representative) (r : ℝ) (hr : 0 < r) (ht : r < tubeRadius K),
    let y := radialTubePoint K r hr ht (1, 1)
    let b := canonicalBasepoint K
    ∃ μ lon : Path y y,
      (∀ t, (μ t).val = tubeMap K (1, r • KnotBoundaryTorus.circleCoordinates (positiveLoop t))) ∧
      (∀ t, (lon t).val = tubeMap K (positiveLoop t, r • KnotBoundaryTorus.circleCoordinates 1)) ∧
      ∀ A : FlatConnection K, ∃ q : SU2,
        let T := holonomy A y
        let m := FundamentalGroup.fromPath ⟦μ⟧
        let L := FundamentalGroup.fromPath ⟦lon⟧
        holonomy A b (complementMeridian K) = q * T m * q⁻¹ ∧
        holonomy A b (complementFramedLongitude K) = q * T L * q⁻¹ ∧
        ∀ n : ℤ, holonomy A b (correctedComplementLongitude K n) =
          q * ((T m) ^ (-n) * T L) * q⁻¹ := by
  intro K r hr ht y b
  let z : PositiveTubeRadius K := ⟨r, hr, ht.le⟩
  let μ : Path y y := annularPositiveLoop (normalAnnulusMap K 1) z
  let lon : Path y y := annularPositiveLoop (longitudeAnnulusMap K) z
  obtain ⟨hμ, hlon, η, hm, hL⟩ :=
    the_original_meridian_and_framed_longitude_move_to_each_radius_with_one_and_the_same_joining_path
      K r hr ht
  refine ⟨μ, lon, hμ, hlon, ?_⟩
  intro A
  let q := (complementFlatTransport K A.val.val A.val.property.1 A.val.property.2 A.property
    (Path.Homotopic.Quotient.mk η))⁻¹
  refine ⟨q, ?_⟩
  intro T m L
  have h₁ : holonomy A b (complementMeridian K) = MulAut.conj q (T m) := by
    rw [hm]
    exact based_loop_transport A η μ
  have h₂ : holonomy A b (complementFramedLongitude K) = MulAut.conj q (T L) := by
    rw [hL]
    exact based_loop_transport A η lon
  refine ⟨h₁, h₂, ?_⟩
  intro n
  rw [correctedComplementLongitude_eq, map_mul, map_zpow, h₁, h₂]
  change (MulAut.conj q (T m)) ^ (-n) * MulAut.conj q (T L) =
    MulAut.conj q ((T m) ^ (-n) * T L)
  rw [map_mul, map_zpow]

end KnotHolonomy.ProofExecution20261113.OriginalPeripheralHolonomiesUseTheSameFrameForEveryFramingCorrection
