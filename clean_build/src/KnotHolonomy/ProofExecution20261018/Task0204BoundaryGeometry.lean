import KnotHolonomy.ProofExecution20261018.Task0204BoundaryGeometryCore

/-!
Tail foundation of original 02.04 boundary transport. The original Core
module is ROOT-adopted and consumed through its unchanged public API.
The original tail's two public proposition headers and actual geometry are
preserved. Homotopies are explicit to reduce reverse inference; no measured
slow declaration is asserted. Relative files record writes reached only.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0204.PreferredBoundaryTransport
open KnotHolonomy.Unknotting
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Handoff20261011.TargetConvention

#eval do
  IO.FS.createDirAll "_tmp_boundary_geometry_tail"
  IO.FS.writeFile "_tmp_boundary_geometry_tail/stage_00.txt" "ELAB_STAGE_TAIL_00_IMPORTS_AND_OPTIONS\n"
  IO.println "ELAB_STAGE_TAIL_00_IMPORTS_AND_OPTIONS"
  (← IO.getStdout).flush

open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Annular
open KnotHolonomy.Family.KnotExteriorPeripheralLoops

/-- The positive-radius interval is contractible; the intermediate radius therefore
changes no based radial path. The three radii are the actual ones, not new whiskers. -/
theorem actual_radialPath_comp {R : ℝ} (a b c : AnnularRadius R) :
    (radialPath a c).Homotopic ((radialPath a b).trans (radialPath b c)) := by
  letI : ContractibleSpace (AnnularRadius R) :=
    (convex_Ioc (𝕜 := ℝ) 0 R).contractibleSpace ⟨(a : ℝ), a.property⟩
  exact SimplyConnectedSpace.paths_homotopic _ _

/-- Endpoint casts in an existing geometric homotopy change no point of its range. -/
private theorem homotopy_rewrite_apply {Y X : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] {f g f' g' : C(Y, X)} (hf : f = f') (hg : g = g')
    (H : f'.Homotopy g') (p : unitInterval × Y) :
    ((Eq.mpr (congrArg₂ (fun a b : C(Y, X) => a.Homotopy b) hf hg) H) p) = H p := by
  cases hf
  cases hg
  rfl

private theorem tube_lift_mem {Y : Type*} [TopologicalSpace Y]
    (L : KnotType.Representative) (q₀ q₁ : C(Y, Circle)) (F₀ F₁ : C(Y, E2))
    (Q : q₀.Homotopy q₁) (H : F₀.Homotopy F₁)
    (hne : ∀ p, H p ≠ 0) (hb : ∀ p, ‖H p‖ ≤ tubeRadius L)
    (p : unitInterval × Y) :
    (Tube.liftCoordinateHomotopy L q₀ q₁ F₀ F₁ Q H hne hb p : KnotType.S3) ∈
      closedTube L := by
  exact ⟨(Q p, H p), hb p, rfl⟩

private theorem normal_annulus_mem (K : KnotType.Representative) (s : Circle)
    (r : PositiveTubeRadius K) (z : Circle) :
    (normalAnnulusMap K s (r, z) : KnotType.S3) ∈ closedTube K := by
  exact ⟨(s, (normalAnnulusCoordinates K (r, z) : E2)),
    (normalAnnulusCoordinates K (r, z)).property.2, rfl⟩

/-- Closed-tube range is preserved by the actual time-concatenation formula. -/
private theorem homotopy_trans_mem {Y : Type*} [TopologicalSpace Y]
    (K : KnotType.Representative) {f g h : C(Y, KnotComplement.Complement K)}
    (F : f.Homotopy g) (G : g.Homotopy h)
    (hF : ∀ p, (F p : KnotType.S3) ∈ closedTube K)
    (hG : ∀ p, (G p : KnotType.S3) ∈ closedTube K)
    (p : unitInterval × Y) : ((F.trans G) p : KnotType.S3) ∈ closedTube K := by
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hF _
  · exact hG _

private theorem actual_tube_coordinate_mem (m : ℕ) (hm : 2 ≤ m)
    (p : unitInterval × Circle) :
    (actualTubeCoordinateHomotopy m hm p : KnotType.S3) ∈
      closedTube (sourceEndpointRepresentative m) := by
  refine homotopy_trans_mem (sourceEndpointRepresentative m)
    (actualLongitudeTubeHomotopy m hm) (actualLinearizationTubeHomotopy m hm) ?_ ?_ p
  · intro z
    have hpositive : ∀ w : Circle,
        0 < ((((1 : Circle)⁻¹ * actualLongitudeCircleMap m hm w : Circle) : ℂ)).re := by
      intro w
      simpa only [inv_one, one_mul, actualLongitudeCircleMap, ContinuousMap.coe_mk] using
        actualDiskCircleCoordinates_longitudinal_re_pos m hm
          (actualComparisonRadiusPoint m hm) (actualComparisonRadius_lt_longitudinal m hm) w
    exact tube_lift_mem (sourceEndpointRepresentative m)
      (actualLongitudeCircleMap m hm) (ContinuousMap.const Circle 1)
      (actualNonlinearCircleMap m hm) (actualNonlinearCircleMap m hm)
      (Longitudinal.homotopyToEndpoint (actualLongitudeCircleMap m hm) 1 hpositive)
      (ContinuousMap.Homotopy.refl (actualNonlinearCircleMap m hm))
      (fun p : unitInterval × Circle => actualDiskCircleCoordinates_normal_ne_zero m hm
        (actualComparisonRadiusPoint m hm) p.2)
      (fun p : unitInterval × Circle => (actualDiskCircleCoordinates_normal_norm_lt m hm
        (actualComparisonRadiusPoint m hm) p.2).le) z
  · intro z
    exact tube_lift_mem (sourceEndpointRepresentative m)
      (ContinuousMap.const Circle 1) (ContinuousMap.const Circle 1)
      (actualNonlinearCircleMap m hm) (actualLinearCircleMap m hm)
      (ContinuousMap.Homotopy.refl (ContinuousMap.const Circle 1))
      (actualTransverseInterpolation m hm)
      (actualTransverseInterpolation_ne_zero m hm)
      (actualTransverseInterpolation_norm_le m hm) z

#eval do
  IO.FS.createDirAll "_tmp_boundary_geometry_tail"
  IO.FS.writeFile "_tmp_boundary_geometry_tail/stage_03A.txt" "ELAB_STAGE_03A_ACTUAL_TUBE_COORDINATE_RANGE\n"
  IO.println "ELAB_STAGE_03A_ACTUAL_TUBE_COORDINATE_RANGE"
  (← IO.getStdout).flush

private theorem actual_native_linear_mem (m : ℕ) (hm : 2 ≤ m)
    (p : unitInterval × Circle) :
    (actualNativeSmallToLinearHomotopy m hm p : KnotType.S3) ∈
      closedTube (sourceEndpointRepresentative m) := by
  have hvalue : actualNativeSmallToLinearHomotopy m hm p =
      actualTubeCoordinateHomotopy m hm p := by
    unfold actualNativeSmallToLinearHomotopy
    exact homotopy_rewrite_apply (actualSmallCircleMap_eq_coordinates m hm) rfl
      (actualTubeCoordinateHomotopy m hm) p
  rw [hvalue]
  exact actual_tube_coordinate_mem m hm p

#eval do
  IO.FS.createDirAll "_tmp_boundary_geometry_tail"
  IO.FS.writeFile "_tmp_boundary_geometry_tail/stage_03B.txt" "ELAB_STAGE_03B_ACTUAL_NATIVE_LINEAR_RANGE\n"
  IO.println "ELAB_STAGE_03B_ACTUAL_NATIVE_LINEAR_RANGE"
  (← IO.getStdout).flush

/-- The original scaled-linear value formula gives the closed-tube range directly. -/
private theorem positive_linear_mem
    (L : KnotType.Representative) (q : C(Circle, Circle))
    (A : E2 →L[ℝ] E2) (hA : 0 < LinearCircle.det2 A)
    (ε : ℝ) (hε : 0 < ε) (hεL : ε ≤ tubeRadius L / (‖A‖ + 1))
    (p : unitInterval × Circle) :
    (ScaledTube.positiveLinearTubeHomotopy L q A hA ε hε hεL p : KnotType.S3) ∈
      closedTube L := by
  rw [ScaledTube.positiveLinearTubeHomotopy_apply_coe]
  exact ⟨(q p.2, ScaledTube.scaledLinearCircleHomotopy A hA ε p),
    ScaledTube.scaledLinearCircleHomotopy_norm_le_radius L A hA ε hε hεL p, rfl⟩

private theorem actual_positive_linear_mem (m : ℕ) (hm : 2 ≤ m)
    (p : unitInterval × Circle) :
    (actualPositiveLinearTubeHomotopy m hm p : KnotType.S3) ∈
      closedTube (sourceEndpointRepresentative m) := by
  have hvalue : actualPositiveLinearTubeHomotopy m hm p =
      ScaledTube.positiveLinearTubeHomotopy (sourceEndpointRepresentative m)
        (ContinuousMap.const Circle 1) (actualTransverseDerivative m hm)
        (actualTransverseDerivative_det2_pos m hm) (actualComparisonRadius m hm)
        (actualComparisonRadius_pos m hm) (actualComparisonRadius_le_linear_bound m hm) p := by
    unfold actualPositiveLinearTubeHomotopy
    exact homotopy_rewrite_apply (actualScaledLinearStart_eq m hm).symm
      (actualScaledLinearEnd_eq m hm).symm
      (ScaledTube.positiveLinearTubeHomotopy (sourceEndpointRepresentative m)
        (ContinuousMap.const Circle 1) (actualTransverseDerivative m hm)
        (actualTransverseDerivative_det2_pos m hm) (actualComparisonRadius m hm)
        (actualComparisonRadius_pos m hm) (actualComparisonRadius_le_linear_bound m hm)) p
  rw [hvalue]
  exact positive_linear_mem (sourceEndpointRepresentative m)
    (ContinuousMap.const Circle 1) (actualTransverseDerivative m hm)
    (actualTransverseDerivative_det2_pos m hm) (actualComparisonRadius m hm)
    (actualComparisonRadius_pos m hm) (actualComparisonRadius_le_linear_bound m hm) p

#eval do
  IO.FS.createDirAll "_tmp_boundary_geometry_tail"
  IO.FS.writeFile "_tmp_boundary_geometry_tail/stage_03C.txt" "ELAB_STAGE_03C_ACTUAL_POSITIVE_LINEAR_RANGE\n"
  IO.println "ELAB_STAGE_03C_ACTUAL_POSITIVE_LINEAR_RANGE"
  (← IO.getStdout).flush

/-- Every point of the fixed local joining path is in the endpoint's same closed tube. -/
theorem actual_local_joining_mem (m : ℕ) (hm : 2 ≤ m) (t : unitInterval) :
    (actualLocalCanonicalJoiningPath m hm t : KnotType.S3) ∈
      closedTube (sourceEndpointRepresentative m) := by
  change (actualNativeSmallToCanonicalHomotopy m hm (t, 1) : KnotType.S3) ∈ _
  refine homotopy_trans_mem (sourceEndpointRepresentative m)
    (actualNativeSmallToLinearHomotopy m hm)
    ((actualPositiveLinearTubeHomotopy m hm).trans
      (actualEndpointPhaseAnnularHomotopy m hm (actualLinearPhase m hm))) ?_ ?_ (t, 1)
  · exact actual_native_linear_mem m hm
  · intro p
    refine homotopy_trans_mem (sourceEndpointRepresentative m)
      (actualPositiveLinearTubeHomotopy m hm)
      (actualEndpointPhaseAnnularHomotopy m hm (actualLinearPhase m hm)) ?_ ?_ p
    · exact actual_positive_linear_mem m hm
    · intro z
      exact normal_annulus_mem (sourceEndpointRepresentative m) 1
        (radialPath (actualComparisonEndpointRadius m hm)
          (canonicalTubeRadiusPoint (sourceEndpointRepresentative m)) z.1)
        (Circle.path (actualLinearPhase m hm) 1 z.1 * z.2)


#eval do
  IO.FS.createDirAll "_tmp_boundary_geometry_tail"
  IO.FS.writeFile "_tmp_boundary_geometry_tail/stage_03.txt" "ELAB_STAGE_03_POLAR_CLOCK_AND_FIXED_LOCAL_RANGE\n"
  IO.println "ELAB_STAGE_03_POLAR_CLOCK_AND_FIXED_LOCAL_RANGE"
  (← IO.getStdout).flush

#check actual_radialPath_comp
#check actual_local_joining_mem
#print axioms actual_radialPath_comp
#print axioms actual_local_joining_mem
#print actual_radialPath_comp
#print actual_local_joining_mem

end KnotHolonomy.ProofExecution20261018.Task0204.PreferredBoundaryTransport
