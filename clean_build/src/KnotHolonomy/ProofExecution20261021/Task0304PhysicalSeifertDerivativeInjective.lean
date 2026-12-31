import KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertBoundaryChart
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

noncomputable section

namespace KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertDerivativeInjective

open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open Task0304PhysicalCompactSeifertBundle Task0304PhysicalSeifertBoundaryChart
open Manifold
open scoped Manifold ContDiff

private theorem ambient_inclusion_derivative_injective (m : ℕ) (hm : 0 < m) :
    letI := positiveChartedSpace m hm
    letI := positive_isManifold m hm
    ∀ p : PositiveCarrier m hm,
      Function.Injective (mvfderiv boundaryModel
        (fun y : PositiveCarrier m hm => OrientedSphereChart.ambientMap y.val) p) := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  intro p
  have hJ : MDifferentiableAt boundaryModel 𝓘(ℝ, Space)
      (Subtype.val : PositiveCarrier m hm → Space) p :=
    (positiveInclusion_contMDiff m hm).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt 𝓘(ℝ, Space)
      𝓘(ℝ, KnotHolonomy.Dots.SharedGeometry.E4)
      OrientedSphereChart.ambientMap p.val :=
    (OrientedSphereChart.hasFDerivAt_ambientMap p.val).differentiableAt.mdifferentiableAt
  have hJinj : Function.Injective
      (mfderiv boundaryModel 𝓘(ℝ, Space)
        (Subtype.val : PositiveCarrier m hm → Space) p) :=
    (positiveInclusion_isImmersionOfComplement m hm).mfderiv_injective (by simp) p
  change Function.Injective (mvfderiv boundaryModel
    (OrientedSphereChart.ambientMap ∘ (Subtype.val : PositiveCarrier m hm → Space)) p)
  rw [mvfderiv_comp p hG hJ, mvfderiv_eq_fderiv]
  intro u v huv
  apply hJinj
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.val).injective
  apply OrientedSphereChart.ambientMap_fderiv_injective p.val
  exact huv

theorem physical_seifert_derivative_injective (m : ℕ) (hm : 0 < m) :
  letI := positiveChartedSpace m hm
  letI := positive_isManifold m hm
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  ∀ p : SF.core.carrier,
    Function.Injective (mvfderiv boundaryModel
      (fun y : SF.core.carrier => (FF.embedding y : KnotHolonomy.Dots.SharedGeometry.E4)) p) := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  change ∀ p : PositiveCarrier m hm,
    Function.Injective (mvfderiv boundaryModel
      (fun y : PositiveCarrier m hm =>
        ((physicalPositiveSeifertSurface m hm).embedding y :
          KnotHolonomy.Dots.SharedGeometry.E4)) p)
  have hmap :
      (fun y : PositiveCarrier m hm =>
        ((physicalPositiveSeifertSurface m hm).embedding y :
          KnotHolonomy.Dots.SharedGeometry.E4)) =
      (fun y : PositiveCarrier m hm => OrientedSphereChart.ambientMap y.val) :=
    physical_seifert_ambient_map m hm
  rw [hmap]
  exact ambient_inclusion_derivative_injective m hm

end KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertDerivativeInjective
