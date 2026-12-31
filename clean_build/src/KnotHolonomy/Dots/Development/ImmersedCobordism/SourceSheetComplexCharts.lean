import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalIncidenceEnumeration

/-! # Genuine original-source complex charts around the two actual preimages -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def siteSheetParameter {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (u : ℂ) : E2 :=
  siteSheetCenter s b + Complex.orthonormalBasisOneI.repr u

@[simp] theorem siteSheetCoordinate_parameter {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (u : ℂ) :
    siteSheetCoordinate s b (siteSheetParameter s b u) = u := by
  simp [siteSheetCoordinate, siteSheetParameter]

@[simp] theorem siteSheetParameter_coordinate {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : E2) :
    siteSheetParameter s b (siteSheetCoordinate s b q) = q := by
  change siteSheetCenter s b + Complex.orthonormalBasisOneI.repr
    (Complex.orthonormalBasisOneI.repr.symm (q - siteSheetCenter s b)) = q
  rw [Complex.orthonormalBasisOneI.repr.apply_symm_apply]
  abel

theorem siteSheetParameter_dist {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (u : ℂ) :
    dist (siteSheetParameter s b u) (siteSheetCenter s b) = ‖u‖ := by
  rw [dist_eq_norm]
  simp [siteSheetParameter]

theorem siteSheetParameter_mem_source {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) {u : ℂ} (hu : ‖u‖ < s.radius) :
    siteSheetParameter s b u ∈ PuncturedSource d := by
  have h : siteSheetParameter s b u ∈ Metric.closedBall (siteSheetCenter s b) s.radius :=
    Metric.mem_closedBall.mpr ((siteSheetParameter_dist s b u).trans_le hu.le)
  cases b
  · exact interior_subset (s.first_closed_interior h)
  · exact interior_subset (s.second_closed_interior h)

def sourceSheetComplexInverse (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (u : ℂ) : PuncturedSource d := by
  classical
  exact if h : ‖u‖ < (disjointDoublePointSites d y).radius then
    ⟨siteSheetParameter (disjointDoublePointSites d y) b u, siteSheetParameter_mem_source _ b h⟩
    else globalIncidenceSource d y b

theorem sourceSheetComplexInverse_val (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    {u : ℂ} (hu : ‖u‖ < (disjointDoublePointSites d y).radius) :
    (sourceSheetComplexInverse d y b u : E2) = siteSheetParameter (disjointDoublePointSites d y) b u := by
  simp [sourceSheetComplexInverse, hu]

theorem siteSheetCoordinate_norm {d : ImmersedDisk K} {y : ActualDoublePoint d}
    (s : DoublePointSite d y) (b : Bool) (q : E2) :
    ‖siteSheetCoordinate s b q‖ = dist q (siteSheetCenter s b) := by
  change ‖Complex.orthonormalBasisOneI.repr.symm (q - siteSheetCenter s b)‖ = _
  rw [Complex.orthonormalBasisOneI.repr.symm.norm_map, dist_eq_norm]

/-- Source orientation is inherited from the unchanged disk; this chart uses no conjugation. -/
def sourceSheetComplexChart (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    OpenPartialHomeomorph (PuncturedSource d) ℂ where
  toFun q := siteSheetCoordinate (disjointDoublePointSites d y) b q
  invFun := sourceSheetComplexInverse d y b
  source := properTransformSheetOpen d (y, b)
  target := Metric.ball 0 (disjointDoublePointSites d y).radius
  map_source' q hq := by
    rw [Metric.mem_ball, dist_zero_right, siteSheetCoordinate_norm]
    exact hq
  map_target' u hu := by
    change dist (sourceSheetComplexInverse d y b u : E2) _ < _
    rw [sourceSheetComplexInverse_val d y b (by simpa using hu), siteSheetParameter_dist]
    simpa using hu
  left_inv' q hq := by
    apply Subtype.ext
    rw [sourceSheetComplexInverse_val d y b (by rw [siteSheetCoordinate_norm]; exact hq),
      siteSheetParameter_coordinate]
  right_inv' u hu := by
    rw [sourceSheetComplexInverse_val d y b (by simpa using hu), siteSheetCoordinate_parameter]
  open_source := (properTransformSheetOpen d (y, b)).isOpen
  open_target := Metric.isOpen_ball
  continuousOn_toFun :=
    ((siteSheetCoordinate_smooth _ b).continuous.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    have hc : Continuous (siteSheetParameter (disjointDoublePointSites d y) b) :=
      continuous_const.add Complex.orthonormalBasisOneI.repr.continuous
    intro u hu
    rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
    exact (hc.continuousOn.congr (fun v hv => sourceSheetComplexInverse_val d y b (by simpa using hv))) u hu

@[simp] theorem sourceSheetComplexChart_zero (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    sourceSheetComplexChart d y b (globalIncidenceSource d y b) = 0 :=
  siteSheetCoordinate_center _ b

@[simp] theorem sourceSheetComplexChart_inverse_zero (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    (sourceSheetComplexChart d y b).symm 0 = globalIncidenceSource d y b := by
  apply Subtype.ext
  change (sourceSheetComplexInverse d y b 0 : E2) = siteSheetCenter (disjointDoublePointSites d y) b
  rw [sourceSheetComplexInverse_val d y b (by simpa using (disjointDoublePointSites d y).radius_pos)]
  simp only [siteSheetParameter, map_zero, add_zero]

end KnotHolonomy.Dots.Development.ImmersedCobordism
