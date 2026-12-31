import KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceImmersionTransport

/-! # Actual normal coordinates for the signed lifted source sheets

These auxiliary normal-form charts retain the original source parameter. They
are used to prove strong immersion, not to replace the fixed canonical oriented
chart convention or its previously proved signed surface/exceptional frames.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def sheetComplexChart (b : Bool) : OpenPartialHomeomorph LocalBlowup (ℂ × ℂ) :=
  if b then southBlowupChart else northBlowupChart

def sheetFiberCorrection {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : ℂ ≃L[ℝ] ℂ :=
  if b then siteSecondParameter s else ContinuousLinearEquiv.refl ℝ ℂ

theorem sheetFiberCorrection_involutive {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (u : ℂ) :
    sheetFiberCorrection s b (sheetFiberCorrection s b u) = u := by
  cases b
  · rfl
  · exact siteSecondParameter_involutive s u

theorem sheetComplexChart_mem_maximalAtlas (b : Bool) :
    sheetComplexChart b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ × ℂ) ∞ LocalBlowup := by
  cases b
  · exact northBlowupChart_mem_maximalAtlas
  · exact southBlowupChart_mem_maximalAtlas

theorem siteSourceLift_mem_sheetComplexChart {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : E2) :
    siteSourceLift s b q ∈ (sheetComplexChart b).source := by
  cases b
  · exact normalizedFirstAxisLift_mem_chart s _
  · exact normalizedSecondAxisLift_mem_chart s _

theorem sheetComplexChart_siteSourceLift {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : E2) :
    sheetComplexChart b (siteSourceLift s b q) = (0, sheetFiberCorrection s b (siteSheetCoordinate s b q)) := by
  cases b
  · exact normalizedFirstAxisLift_chart s _
  · exact normalizedSecondAxisLift_chart s _

/-- Put the original source parameter first and the transverse base parameter second. -/
def sheetRealCoordinates {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : (ℂ × ℂ) ≃L[ℝ] E4 :=
  (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).trans
    (((sheetFiberCorrection s b).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).trans complexFour)

theorem sheetRealCoordinates_fiber {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (u : ℂ) :
    sheetRealCoordinates s b (0, sheetFiberCorrection s b u) =
      sourcePlane (Complex.orthonormalBasisOneI.repr u) := by
  change complexFour (sheetFiberCorrection s b (sheetFiberCorrection s b u), 0) = _
  rw [sheetFiberCorrection_involutive, complexFour_first_axis]

def sheetEuclideanChart {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : OpenPartialHomeomorph LocalBlowup E4 :=
  (sheetComplexChart b).trans (sheetRealCoordinates s b).toHomeomorph.toOpenPartialHomeomorph

theorem sheetEuclideanChart_mem_source {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : E2) :
    siteSourceLift s b q ∈ (sheetEuclideanChart s b).source :=
  ⟨siteSourceLift_mem_sheetComplexChart s b q, mem_univ _⟩

/-- The actual lifted sheet is exactly the original translated source plane in these charts. -/
theorem sheetEuclideanChart_siteSourceLift {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : E2) :
    sheetEuclideanChart s b (siteSourceLift s b q) = sourcePlane (q - siteSheetCenter s b) := by
  change sheetRealCoordinates s b (sheetComplexChart b (siteSourceLift s b q)) = _
  rw [sheetComplexChart_siteSourceLift, sheetRealCoordinates_fiber]
  change sourcePlane (Complex.orthonormalBasisOneI.repr
    (Complex.orthonormalBasisOneI.repr.symm (q - siteSheetCenter s b))) = _
  rw [Complex.orthonormalBasisOneI.repr.apply_symm_apply]

theorem sheetEuclideanChart_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E4) ∞ (sheetEuclideanChart s b) (sheetEuclideanChart s b).source :=
  (sheetRealCoordinates s b).contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas (sheetComplexChart_mem_maximalAtlas b)).mono inter_subset_left)

theorem sheetEuclideanChart_inverse_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) :
    ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, ℂ × ℂ) ∞ (sheetEuclideanChart s b).symm (sheetEuclideanChart s b).target :=
  (contMDiffOn_symm_of_mem_maximalAtlas (sheetComplexChart_mem_maximalAtlas b)).comp
    (sheetRealCoordinates s b).symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx.2)

end KnotHolonomy.Dots.Development.ImmersedCobordism
