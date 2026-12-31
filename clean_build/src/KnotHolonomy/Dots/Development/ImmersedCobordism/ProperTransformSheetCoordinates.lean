import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupBoundary

/-! # Actual original-source coordinates for the two normalized lifted sheets

The source coordinates are translations of the unchanged original E2 points.
At an originally negative site only the second actual lift conjugates this
parameter, exactly as required by the proved original sheet-map square.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def siteSheetCenter {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : E2 := if b then s.second else s.first

def siteSheetCoordinate {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : E2) : ℂ :=
  Complex.orthonormalBasisOneI.repr.symm (q - siteSheetCenter s b)

def siteSheetLift {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : ℂ → LocalBlowup :=
  if b then normalizedSecondAxisLift s else normalizedFirstAxisLift s

def siteSourceLift {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) : E2 → LocalBlowup :=
  siteSheetLift s b ∘ siteSheetCoordinate s b

theorem siteSecondParameter_norm {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (u : ℂ) : ‖siteSecondParameter s u‖ = ‖u‖ := by
  classical
  by_cases h : y.val ∈ negativeDoubleImages d.map <;> simp [siteSecondParameter, h]

theorem siteSheetLift_radius {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (u : ℂ) : ‖realBlowdown (siteSheetLift s b u)‖ = ‖u‖ := by
  cases b
  · simp [siteSheetLift, normalizedFirstAxisLift, realBlowdown_firstAxisLift, sourcePlane_norm]
  · simp [siteSheetLift, normalizedSecondAxisLift, realBlowdown_secondAxisLift, secondPlane_norm,
      siteSecondParameter_norm]

theorem siteSourceLift_radius {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : E2) :
    ‖realBlowdown (siteSourceLift s b q)‖ = dist q (siteSheetCenter s b) := by
  rw [siteSourceLift, Function.comp_apply, siteSheetLift_radius]
  change ‖Complex.orthonormalBasisOneI.repr.symm (q - siteSheetCenter s b)‖ = _
  rw [Complex.orthonormalBasisOneI.repr.symm.norm_map, dist_eq_norm]

theorem siteSheetLift_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (siteSheetLift s b) := by
  cases b
  · exact localBlowup_model_forward_smooth.comp (normalizedFirstAxisLift_smooth s)
  · exact localBlowup_model_forward_smooth.comp (normalizedSecondAxisLift_smooth s)

theorem siteSheetCoordinate_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (siteSheetCoordinate s b) :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
    (contMDiff_id.sub contMDiff_const)

theorem siteSourceLift_smooth {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) :
    ContMDiff 𝓘(ℝ, E2) (𝓡∂ 4) ∞ (siteSourceLift s b) :=
  (siteSheetLift_smooth s b).comp (siteSheetCoordinate_smooth s b)

/-- Exact square with the original disk map and the original point, on either sheet. -/
theorem siteSourceLift_blowdown {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : E2) :
    normalizedSiteBlowdown s (siteSourceLift s b q) = d.map q := by
  cases b
  · change normalizedSiteBlowdown s (normalizedFirstAxisLift s (siteSheetCoordinate s false q)) = _
    rw [normalizedSiteBlowdown_first_sheet]
    change d.map (s.first + Complex.orthonormalBasisOneI.repr
      (Complex.orthonormalBasisOneI.repr.symm (q - s.first))) = d.map q
    rw [Complex.orthonormalBasisOneI.repr.apply_symm_apply]
    congr 1
    abel
  · change normalizedSiteBlowdown s (normalizedSecondAxisLift s (siteSheetCoordinate s true q)) = _
    rw [normalizedSiteBlowdown_second_sheet]
    change d.map (s.second + Complex.orthonormalBasisOneI.repr
      (Complex.orthonormalBasisOneI.repr.symm (q - s.second))) = d.map q
    rw [Complex.orthonormalBasisOneI.repr.apply_symm_apply]
    congr 1
    abel

end KnotHolonomy.Dots.Development.ImmersedCobordism
