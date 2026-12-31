import KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertBoundaryChart
import KnotHolonomy.ProofExecution20261021.Task0304AmbientSphereRadialOrthogonality
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertRadialTransport
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open OrientedSphereChart
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open Task0304PhysicalCompactSeifertBundle
open Task0304PhysicalSeifertBoundaryChart
open Task0304AmbientSphereRadialOrthogonality
open Manifold

private theorem native_ambient_comp_mvfderiv
    {M : Type u} [TopologicalSpace M] [ChartedSpace HalfPlane M]
    (iota : M → R3) (hiota : ContMDiff boundaryModel 𝓘(ℝ, R3) ∞ iota)
    (p : M) (X : TangentSpace boundaryModel p) :
    mvfderiv boundaryModel (fun y => ambientMap (iota y)) p X =
      fderiv ℝ ambientMap (iota p) (mvfderiv boundaryModel iota p X) := by
  have hf : MDifferentiableAt boundaryModel 𝓘(ℝ, R3) iota p :=
    (hiota p).mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hA : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, E4) ∞ ambientMap :=
    ambientMap_contDiff.contMDiff
  have hg : MDifferentiableAt 𝓘(ℝ, R3) 𝓘(ℝ, E4) ambientMap (iota p) :=
    (hA (iota p)).mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have heq := congrArg
    (fun L : TangentSpace 𝓘(ℝ, R3) (iota p) →L[ℝ] E4 =>
      L (mfderiv boundaryModel 𝓘(ℝ, R3) iota p X))
    (mvfderiv_eq_fderiv (𝕜 := ℝ) (f := ambientMap) (x := iota p))
  calc
    mvfderiv boundaryModel (fun y => ambientMap (iota y)) p X =
        mvfderiv 𝓘(ℝ, R3) ambientMap (iota p)
          (mfderiv boundaryModel 𝓘(ℝ, R3) iota p X) := by
      simpa only [Function.comp_def] using (mvfderiv_comp_apply p hg hf X)
    _ = fderiv ℝ ambientMap (iota p) (mvfderiv boundaryModel iota p X) := by
      simpa only [ContinuousLinearMap.comp_apply, mvfderiv] using heq

theorem physical_seifert_radial_orthogonality (m : ℕ) (hm : 0 < m) :
  letI := positiveChartedSpace m hm
  letI := positive_isManifold m hm
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  ∀ (p : SF.core.carrier) (X : TangentSpace boundaryModel p),
    ⟪(FF.embedding p : KnotHolonomy.Dots.SharedGeometry.E4),
      mvfderiv boundaryModel
        (fun y : SF.core.carrier => (FF.embedding y : KnotHolonomy.Dots.SharedGeometry.E4)) p X⟫_ℝ = 0 := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  change ∀ (p : PositiveCarrier m hm) (X : TangentSpace boundaryModel p),
    ⟪ambientMap p.val,
      mvfderiv boundaryModel
        (fun y : PositiveCarrier m hm => ambientMap y.val) p X⟫_ℝ = 0
  refine fun p X => ?_
  have hinc : ContMDiff boundaryModel 𝓘(ℝ, R3) ∞
      (Subtype.val : PositiveCarrier m hm → R3) :=
    positiveInclusion_contMDiff m hm
  have hchain : mvfderiv boundaryModel
      (fun y : PositiveCarrier m hm => ambientMap y.val) p X =
      fderiv ℝ ambientMap p.val
        (mvfderiv boundaryModel (Subtype.val : PositiveCarrier m hm → R3) p X) :=
    native_ambient_comp_mvfderiv (Subtype.val : PositiveCarrier m hm → R3) hinc p X
  rw [hchain]
  exact ambientMap_fderiv_radial_orthogonal p.val
    (mvfderiv boundaryModel (Subtype.val : PositiveCarrier m hm → R3) p X)

end KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertRadialTransport
