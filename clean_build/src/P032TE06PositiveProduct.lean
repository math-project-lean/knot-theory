import P032TE06SameSurfaceSquare
import P032TE06LocalProduct

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open Manifold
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
open KnotHolonomy.Topology.SingularLoopClass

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

/-- The original calibrated positive point class, in the categorical quotient
used by the literal signed shuffle. -/
def surfacePositivePoint (p : Σ₀) : (originalPunctureRelative Σ₀ p).homology 2 :=
  HomologicalComplex.homologyMap (originalPuncturePairComparison Σ₀ p).hom 2
    (PD05.trueTwoPointOrientation
      (PD06.surfacePointChart (TE01.actualSurfacePacket x d n S).orientation)
      (PD06.surfacePointChart_source (TE01.actualSurfacePacket x d n S).orientation) p)

theorem surfaceFundamentalClass_positive_point (p : Σ₀) :
    HomologicalComplex.homologyMap (originalPunctureProjection Σ₀ p) 2
      (TE01.surfaceFundamentalClass x d n S) = surfacePositivePoint x d n S p := by
  have h := ConcreteCategory.congr_hom
    (originalAbsoluteRestriction_to_puncture Σ₀ p 2)
    (TE01.surfaceFundamentalClass x d n S)
  rw [← h]
  change HomologicalComplex.homologyMap (originalPuncturePairComparison Σ₀ p).hom 2
    ((PD06.absoluteRestriction Σ₀ 2 {p}).hom (TE01.surfaceFundamentalClass x d n S)) = _
  exact congrArg (fun w =>
    HomologicalComplex.homologyMap (originalPuncturePairComparison Σ₀ p).hom 2 w)
    ((TE01.actualSurfacePacket x d n S).point_readback p)

/-- The positive product point orientation is the local signed shuffle of the
two retained positive square orientations. -/
def surfaceProductPositivePoint (p q : Σ₀) :
    (originalPunctureRelative (SurfaceProduct x d n S) (p,q)).homology 4 :=
  originalLocalProduct Σ₀ Σ₀ p q (surfacePositivePoint x d n S p)
    (surfacePositivePoint x d n S q)

/-- At every point the same absolute shuffle class restricts to the product of
the two original positive point classes. -/
theorem surfaceSquareClass_positive_points (p q : Σ₀) :
    HomologicalComplex.homologyMap (originalPunctureProjection
      (SurfaceProduct x d n S) (p,q)) 4 (surfaceSquareClass x d n S) =
      surfaceProductPositivePoint x d n S p q := by
  let a := (actualSurfaceDualCycle x d n S).cycle
  have hp : originalPunctureClass Σ₀ p 1 (surfaceRepresentative x d n S)
      (originalAbsoluteCycle_relative Σ₀ p 1 a) = surfacePositivePoint x d n S p := by
    rw [originalAbsoluteCycle_point_class, (actualSurfaceDualCycle x d n S).class_eq]
    exact surfaceFundamentalClass_positive_point x d n S p
  have hq : originalPunctureClass Σ₀ q 1 (surfaceRepresentative x d n S)
      (originalAbsoluteCycle_relative Σ₀ q 1 a) = surfacePositivePoint x d n S q := by
    rw [originalAbsoluteCycle_point_class, (actualSurfaceDualCycle x d n S).class_eq]
    exact surfaceFundamentalClass_positive_point x d n S q
  have H := originalLocalProduct_representatives Σ₀ Σ₀ p q
    (surfaceRepresentative x d n S) (surfaceRepresentative x d n S)
    (originalAbsoluteCycle_relative Σ₀ p 1 a) (originalAbsoluteCycle_relative Σ₀ q 1 a)
  rw [hp,hq] at H
  change _ = originalLocalProduct Σ₀ Σ₀ p q _ _
  rw [H]
  have h := originalAbsoluteCycle_point_class (SurfaceProduct x d n S) (p,q) 3
    (surfaceSquareCycle x d n S)
  have hc : (chainComplexQ (SurfaceProduct x d n S)).iCycles 4
      (surfaceSquareCycle x d n S) = surfaceSquareChain x d n S :=
    originalCycleOfClosed_chain _ 4 _ _
  unfold surfaceSquareClass
  rw [← h]
  congr 1

/-- The coefficient is evaluated on the one class whose local restrictions are
the retained two-square positive product orientations. -/
theorem surface_positive_product_evaluation :
    (∀ p q : Σ₀,
      HomologicalComplex.homologyMap (originalPunctureProjection
        (SurfaceProduct x d n S) (p,q)) 4 (surfaceSquareClass x d n S) =
        surfaceProductPositivePoint x d n S p q) ∧
    originalKronecker (SurfaceProduct x d n S) 4 (surfaceOmegaSquare x d n S)
      (surfaceOmegaSquare_closed x d n S) (surfaceSquareClass x d n S) = 1 :=
  ⟨surfaceSquareClass_positive_points x d n S, surfaceOmegaSquare_class_eval x d n S⟩

#print axioms surfaceSquareClass_positive_points
#print axioms surface_positive_product_evaluation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
