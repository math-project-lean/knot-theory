import P032TE01LocalDuality
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT08

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE01
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 Geometry.GP03 PD04 PD05 PD06
open DG01 DG01.RationalCap PD07Reentry1056 PD08Reentry1057
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)

local notation "Sigma" => OriginalSigma x d S.completion
local instance surfaceChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sigma :=
  originalSigmaChartedSpace x d S.completion
local instance surfaceIsManifold : IsManifold (𝓡 2) ∞ Sigma :=
  originalSigmaIsManifold x d S.completion (actualGP01 x d n S)
local instance surfaceT2Space : T2Space Sigma :=
  originalSigmaHausdorff x d S.completion

/-- One original PD06 orientation and its positive class, retained once for all consumers. -/
structure OriginalSurfacePacket where
  orientation : SmoothOrientation (n:=2) Sigma
  physical_ray : ∀ p w, 0 < orientation.topForm p w ↔
    actualSigmaRay x d S.completion (actualGP01 x d n S) p w
  fundamentalClass : AbsoluteH Sigma 2
  point_readback : ∀ p : Sigma, (absoluteRestriction Sigma 2 {p}).hom fundamentalClass =
    trueTwoPointOrientation (surfacePointChart orientation) (surfacePointChart_source orientation) p
  cofinal : CofinalSignedHulls 2 (univ : Set Sigma)
    (trueTwoPointOrientation (surfacePointChart orientation) (surfacePointChart_source orientation))
  capping : OriginalCappingFamilyForSigmaClass x d S.completion fundamentalClass

/-- This is selection from the original proved PD06 supplier, with no new input premise. -/
def actualSurfacePacket : OriginalSurfacePacket x d n S := Classical.choice (by
  obtain ⟨O,ray,w,point,cofinal,capping⟩ := PD06.actual.originalClosedSurface x d n S
  exact ⟨⟨O,ray,w,point,cofinal,capping⟩⟩)

abbrev surfaceFundamentalClass : AbsoluteH Sigma 2 :=
  (actualSurfacePacket x d n S).fundamentalClass

theorem surfaceFundamentalClass_point_nonzero (p : Sigma) :
    (absoluteRestriction Sigma 2 {p}).hom (surfaceFundamentalClass x d n S) ≠ 0 := by
  rw [(actualSurfacePacket x d n S).point_readback p]
  exact original_two_point_orientation_ne_zero _ _ p

theorem surfaceFundamentalClass_capping :
    OriginalCappingFamilyForSigmaClass x d S.completion (surfaceFundamentalClass x d n S) :=
  (actualSurfacePacket x d n S).capping

/-- The retained source-annulus point on the original closed surface. -/
def surfaceBasepoint : Sigma :=
  actual_CT08_whole_original_source_to_Sigma x d S.completion (ct08ParamCorePoint x d)

theorem surfaceFundamentalClass_ne_zero : surfaceFundamentalClass x d n S ≠ 0 := by
  intro h
  apply surfaceFundamentalClass_point_nonzero x d n S (surfaceBasepoint x d n S)
  rw [h,map_zero]

/-- All three local maps use the identical retained positive surface class. -/
theorem actual_surface_local_cap_bijections
    (U : Set Sigma) (hU : IsOpen U) (e : OpenPartialHomeomorph U (V 2))
    (source : e.source = univ) (origin : (0 : V 2) ∈ e.target)
    (target : StarConvex ℝ 0 e.target) :
    Function.Bijective (actualLocalGradedCompactCap (TopCat.of Sigma) U hU 0 2
      (surfaceFundamentalClass x d n S)) ∧
    Function.Bijective (actualLocalGradedCompactCap (TopCat.of Sigma) U hU 1 1
      (surfaceFundamentalClass x d n S)) ∧
    Function.Bijective (actualLocalGradedCompactCap (TopCat.of Sigma) U hU 2 0
      (surfaceFundamentalClass x d n S)) := by
  refine ⟨?_,?_,?_⟩
  · exact original_actual_cap_off_top_bijective (TopCat.of Sigma) U hU e source origin target
      0 2 (by decide) (by decide) (surfaceFundamentalClass x d n S)
  · exact original_actual_cap_off_top_bijective (TopCat.of Sigma) U hU e source origin target
      1 1 (by decide) (by decide) (surfaceFundamentalClass x d n S)
  · exact original_chart_top_cap_bijective (TopCat.of Sigma) U hU e source origin target
      (surfaceFundamentalClass x d n S)
      (surfaceFundamentalClass_point_nonzero x d n S)

theorem actual_surface_local_positive_point
    (U : Set Sigma) (hU : IsOpen U) (e : OpenPartialHomeomorph U (V 2))
    (source : e.source = univ) (origin : (0 : V 2) ∈ e.target)
    (target : StarConvex ℝ 0 e.target) :
    ∃ a : OpenCompactH (TopCat.of Sigma) U 2,
      actualLocalGradedCompactCap (TopCat.of Sigma) U hU 2 0
        (surfaceFundamentalClass x d n S) a =
      PD09.pointH0Class (TopCat.of U) ((PD09.includePoint (TopCat.of U) (e.symm 0)).hom ⟨1⟩) :=
  original_local_top_cap_positive_point (TopCat.of Sigma) U hU e source origin target
    (surfaceFundamentalClass x d n S)
    (surfaceFundamentalClass_point_nonzero x d n S)

#print axioms actualSurfacePacket
#print axioms actual_surface_local_cap_bijections
#print axioms actual_surface_local_positive_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE01
