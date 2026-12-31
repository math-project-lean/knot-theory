import KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
import KnotHolonomy.ProofExecution20261018.Task0204RadialLongitude
import KnotHolonomy.Dots.Development.FlatCorrespondence.PeripheralTorusLoops
import KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
import KnotHolonomy.Topology.CircleFundamentalGroup

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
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

namespace KnotHolonomy.ProofExecution20261113.OriginalPeripheralPairUsesOneRadialPathAtEveryPositiveTubeRadius

theorem the_original_meridian_and_framed_longitude_move_to_each_radius_with_one_and_the_same_joining_path :
  ∀ (K : Representative) (r : ℝ) (hr : 0 < r) (ht : r < tubeRadius K),
    let z : PositiveTubeRadius K := ⟨r, hr, ht.le⟩
    let y := radialTubePoint K r hr ht (1, 1)
    let μ : Path y y := annularPositiveLoop (normalAnnulusMap K 1) z
    let lon : Path y y := annularPositiveLoop (longitudeAnnulusMap K) z
    (∀ t, (μ t).val = tubeMap K (1, r • KnotBoundaryTorus.circleCoordinates (positiveLoop t))) ∧
    (∀ t, (lon t).val = tubeMap K (positiveLoop t, r • KnotBoundaryTorus.circleCoordinates 1)) ∧
    ∃ η : Path (canonicalBasepoint K) y,
      complementMeridian K = FundamentalGroup.fromPath ⟦(η.trans μ).trans η.symm⟧ ∧
      complementFramedLongitude K = FundamentalGroup.fromPath ⟦(η.trans lon).trans η.symm⟧ := by
  intro K r hr ht z y μ lon
  let η : Path (canonicalBasepoint K) y :=
    mappedAnnularJoiningPath (normalAnnulusMap K 1) (canonicalTubeRadiusPoint K) z 1
  refine ⟨fun _ => rfl, fun _ => rfl, η, ?_, ?_⟩
  · have hμ := annularPositiveLoop_radius_homotopic (normalAnnulusMap K 1)
      (canonicalTubeRadiusPoint K) z
    rw [annular_boundaryLoop_eq_canonical] at hμ
    change Path.Homotopic.Quotient.mk (complementMeridianLoop K) =
      Path.Homotopic.Quotient.mk ((η.trans μ).trans η.symm)
    exact Path.Homotopic.Quotient.eq.mpr hμ
  · have hb : annularPositiveLoop (longitudeAnnulusMap K) (canonicalTubeRadiusPoint K) =
        complementFramedLongitudeLoop K := by
      apply Path.ext
      funext t
      rfl
    have hj : mappedAnnularJoiningPath (longitudeAnnulusMap K)
        (canonicalTubeRadiusPoint K) z 1 = η := by
      apply Path.ext
      funext t
      change normalAnnulusMap K ((Circle.path 1 1) t)
          (radialPath (canonicalTubeRadiusPoint K) z t, 1) =
        normalAnnulusMap K 1
          (radialPath (canonicalTubeRadiusPoint K) z t, (Circle.path 1 1) t)
      rw [Circle.path_self] <;> rfl
    have hlon := annularPositiveLoop_radius_homotopic (longitudeAnnulusMap K)
      (canonicalTubeRadiusPoint K) z
    rw [hb, hj] at hlon
    change Path.Homotopic.Quotient.mk (complementFramedLongitudeLoop K) =
      Path.Homotopic.Quotient.mk ((η.trans lon).trans η.symm)
    exact Path.Homotopic.Quotient.eq.mpr hlon

end KnotHolonomy.ProofExecution20261113.OriginalPeripheralPairUsesOneRadialPathAtEveryPositiveTubeRadius
