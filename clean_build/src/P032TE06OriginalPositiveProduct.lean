import P032TE06PositiveProduct
import P032TE06TrueProductOrientation

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Manifold DifferentialGeometry.Topology
open scoped Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.Completion
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualTwoCapGluing001

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE03.OriginalSurface DG01.RationalCap
open Geometry.GP01 Geometry.GP02 Geometry.GP03
attribute [local instance] quotientTopology

theorem originalPointComparison_homology_apply (Z : TopCat.{0}) (p : Z) (r : ℕ)
    (z : (((qSubsetPair (puncture Z p)).chainComplex DG01.coeff).homology r)) :
    originalPointComparison Z p r z =
      HomologicalComplex.homologyMap (originalPuncturePairComparison Z p).hom r z := rfl

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S
local instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (OriginalSigma x d S.completion) :=
  originalSigmaChartedSpace x d S.completion
local instance : IsManifold (𝓡 2) ∞ (OriginalSigma x d S.completion) :=
  originalSigmaIsManifold x d S.completion (actualGP01 x d n S)
local instance : T2Space (OriginalSigma x d S.completion) :=
  originalSigmaHausdorff x d S.completion
local instance : T2Space (SurfaceProduct x d n S) := by
  change T2Space ((OriginalSigma x d S.completion) × (OriginalSigma x d S.completion))
  infer_instance

theorem surfacePositivePoint_comparison (p : Σ₀) :
    surfacePositivePoint x d n S p =
      originalPointComparison Σ₀ p 2
        (PD05.trueTwoPointOrientation
          (PD06.surfacePointChart (TE01.actualSurfacePacket x d n S).orientation)
          (PD06.surfacePointChart_source (TE01.actualSurfacePacket x d n S).orientation) p) := by
  have h := originalPointComparison_homology_apply Σ₀ p 2
    (PD05.trueTwoPointOrientation
      (PD06.surfacePointChart (TE01.actualSurfacePacket x d n S).orientation)
      (PD06.surfacePointChart_source (TE01.actualSurfacePacket x d n S).orientation) p)
  exact h.symm

/-- The ordered product of the two original physical positive surface charts. -/
def surfacePositiveProductChart (p : SurfaceProduct x d n S) :
    OpenPartialHomeomorph (SurfaceProduct x d n S) (PD04.V 4) :=
  originalProductChartFamily (X := OriginalSigma x d S.completion)
    (Y := OriginalSigma x d S.completion)
    (PD06.surfacePointChart (TE01.actualSurfacePacket x d n S).orientation)
    (PD06.surfacePointChart (TE01.actualSurfacePacket x d n S).orientation) p

theorem surfacePositiveProductChart_source (p : SurfaceProduct x d n S) :
    p ∈ (surfacePositiveProductChart x d n S p).source :=
  originalProductChartFamily_source (X := OriginalSigma x d S.completion)
    (Y := OriginalSigma x d S.completion) _ _
    (PD06.surfacePointChart_source (TE01.actualSurfacePacket x d n S).orientation)
    (PD06.surfacePointChart_source (TE01.actualSurfacePacket x d n S).orientation) p

theorem surface_product_point_is_original_four (p q : Σ₀) :
    surfaceProductPositivePoint x d n S p q =
      originalPointComparison (SurfaceProduct x d n S) (p,q) 4
        (PD05.trueFourPointOrientation (surfacePositiveProductChart x d n S)
          (surfacePositiveProductChart_source x d n S) (p,q)) := by
  have ha := surfacePositivePoint_comparison x d n S p
  have hb := surfacePositivePoint_comparison x d n S q
  have hp := congrArg₂ (originalLocalProduct Σ₀ Σ₀ p q) ha hb
  have h := original_true_two_product_true_four
    (PD06.surfacePointChart (TE01.actualSurfacePacket x d n S).orientation)
    (PD06.surfacePointChart (TE01.actualSurfacePacket x d n S).orientation)
    (PD06.surfacePointChart_source (TE01.actualSurfacePacket x d n S).orientation)
    (PD06.surfacePointChart_source (TE01.actualSurfacePacket x d n S).orientation) p q
  exact hp.trans h

/-- The same literal absolute shuffle class has the original PD05 positive
four-cube point normalization in every actual ordered product chart. -/
theorem surfaceSquareClass_original_positive (p : SurfaceProduct x d n S) :
    (PD06.absoluteRestriction (SurfaceProduct x d n S) 4 {p}).hom
      (surfaceSquareClass x d n S) =
      PD05.trueFourPointOrientation (surfacePositiveProductChart x d n S)
        (surfacePositiveProductChart_source x d n S) p := by
  apply (originalPointComparison (SurfaceProduct x d n S) p 4).injective
  have hc := originalPointComparison_homology_apply (SurfaceProduct x d n S) p 4
    ((PD06.absoluteRestriction (SurfaceProduct x d n S) 4 {p}).hom (surfaceSquareClass x d n S))
  have h := ConcreteCategory.congr_hom
    (originalAbsoluteRestriction_to_puncture (SurfaceProduct x d n S) p 4)
    (surfaceSquareClass x d n S)
  have hp := surfaceSquareClass_positive_points x d n S p.1 p.2
  have ho := surface_product_point_is_original_four x d n S p.1 p.2
  have hpoint := hp.trans ho
  exact hc.trans (h.trans hpoint)

/-- Original TE06 positive product normalization on exactly the retained Raw,
surface class, literal shuffle product class, and original cube orientation. -/
theorem actual_original_positive_product_evaluation :
    (∀ p : SurfaceProduct x d n S,
      (PD06.absoluteRestriction (SurfaceProduct x d n S) 4 {p}).hom
        (surfaceSquareClass x d n S) =
        PD05.trueFourPointOrientation (surfacePositiveProductChart x d n S)
          (surfacePositiveProductChart_source x d n S) p) ∧
    originalKronecker (SurfaceProduct x d n S) 4 (surfaceOmegaSquare x d n S)
      (surfaceOmegaSquare_closed x d n S) (surfaceSquareClass x d n S) = 1 :=
  ⟨surfaceSquareClass_original_positive x d n S, surfaceOmegaSquare_class_eval x d n S⟩

#print axioms surfaceSquareClass_original_positive
#print axioms actual_original_positive_product_evaluation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
