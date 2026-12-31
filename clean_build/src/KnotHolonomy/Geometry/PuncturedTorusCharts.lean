import KnotHolonomy.Geometry.PuncturedTorusCollar
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Actual local half-space charts at the punctured-torus boundary

The charts are built from the proved actual collar open embedding, ordinary
actual circle charts, and a literal continuous linear half-space identification.
Every actual boundary point lies in a chart source, and the zero radial coordinate
is equivalent, on that source, to membership in the actual torus frontier.
These are topological local charts; no global atlas, smooth transition theorem,
orientation, genus, or homology conclusion is asserted.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Geometry.PuncturedTorusCharts
open PuncturedTorusDomain PuncturedTorusCollar

abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev HalfSpace := EuclideanHalfSpace 2
local instance : Nonempty Duration := ⟨initialDuration⟩

/-- The canonical real/imaginary coordinates, into genuine Euclidean two-space. -/
def planeCoordinates : (ℝ × ℝ) ≃L[ℝ] E2 :=
  Complex.equivRealProdCLM.symm.trans Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

@[simp] theorem planeCoordinates_apply (p : ℝ × ℝ) :
    planeCoordinates p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  change Complex.orthonormalBasisOneI.repr (Complex.equivRealProdCLM.symm p) i =
    (![p.1, p.2] : Fin 2 → ℝ) i
  rw [Complex.equivRealProdCLM_symm_apply, Complex.orthonormalBasisOneI_repr_apply]
  fin_cases i <;> simp

@[simp] theorem planeCoordinates_symm_fst (w : E2) : (planeCoordinates.symm w).1 = w 0 := by
  have h := congrArg (fun v : E2 => v 0) (planeCoordinates.apply_symm_apply w)
  rw [planeCoordinates_apply] at h
  change (planeCoordinates.symm w).1 = w 0 at h
  exact h

@[simp] theorem planeCoordinates_symm_snd (w : E2) : (planeCoordinates.symm w).2 = w 1 := by
  have h := congrArg (fun v : E2 => v 1) (planeCoordinates.apply_symm_apply w)
  rw [planeCoordinates_apply] at h
  change (planeCoordinates.symm w).2 = w 1 at h
  exact h

/-- Actual half-space identification: first coordinate radial, second angular. -/
def halfSpaceHomeomorph : (ℝ × Ici (0 : ℝ)) ≃ₜ HalfSpace where
  toFun p := ⟨planeCoordinates ((p.2 : ℝ), p.1), by
    simp only [planeCoordinates_apply]
    exact p.2.property⟩
  invFun w := ((planeCoordinates.symm w.val).2,
    ⟨(planeCoordinates.symm w.val).1, by
      simpa only [planeCoordinates_symm_fst, Set.mem_Ici] using w.property⟩)
  left_inv p := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp
  right_inv w := by
    apply Subtype.ext
    exact planeCoordinates.apply_symm_apply w.val
  continuous_toFun :=
    (planeCoordinates.continuous.comp
      (continuous_snd.subtype_val.prodMk continuous_fst)).subtype_mk (fun p => by
        simp only [Function.comp_apply, planeCoordinates_apply]
        exact p.2.property)
  continuous_invFun :=
    ((planeCoordinates.symm.continuous.comp continuous_subtype_val).snd).prodMk
      (((planeCoordinates.symm.continuous.comp continuous_subtype_val).fst).subtype_mk (fun w => by
        change 0 ≤ (planeCoordinates.symm w.val).1
        rw [planeCoordinates_symm_fst]
        exact w.property))

@[simp] theorem halfSpaceHomeomorph_first (p : ℝ × Ici (0 : ℝ)) :
    (halfSpaceHomeomorph p).val 0 = (p.2 : ℝ) := by
  simp [halfSpaceHomeomorph]

@[simp] theorem halfSpaceHomeomorph_second (p : ℝ × Ici (0 : ℝ)) :
    (halfSpaceHomeomorph p).val 1 = p.1 := by
  simp [halfSpaceHomeomorph]

/-- Actual one-dimensional Euclidean coordinate, without a basis choice. -/
def oneCoordinate : E1 ≃L[ℝ] ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- An actual Circle chart, postcomposed with its actual real coordinate. -/
def circleChart (z : Circle) : OpenPartialHomeomorph Circle ℝ :=
  (chartAt E1 z).transHomeomorph oneCoordinate.toHomeomorph

theorem circleChart_mem_source (z : Circle) : z ∈ (circleChart z).source :=
  mem_chart_source E1 z

/-- The literal duration inclusion into the actual nonnegative half-line. -/
def durationInclusion (t : Duration) : Ici (0 : ℝ) := ⟨(t : ℝ), t.property.1⟩

theorem durationInclusion_isEmbedding : IsEmbedding durationInclusion :=
  IsEmbedding.subtypeVal.codRestrict (Ici (0 : ℝ)) (fun t => t.property.1)

theorem range_durationInclusion : Set.range durationInclusion =
    ((↑) : Ici (0 : ℝ) → ℝ) ⁻¹' Iio width := by
  ext s
  constructor
  · rintro ⟨t, rfl⟩
    exact t.property.2
  · intro hs
    refine ⟨⟨(s : ℝ), ⟨s.property, hs⟩⟩, ?_⟩
    exact Subtype.ext rfl

theorem durationInclusion_isOpenEmbedding : IsOpenEmbedding durationInclusion := by
  refine ⟨durationInclusion_isEmbedding, ?_⟩
  rw [range_durationInclusion]
  exact isOpen_Iio.preimage continuous_subtype_val

/-- Genuine half-line partial chart of the literal half-open duration interval. -/
def durationChart : OpenPartialHomeomorph Duration (Ici (0 : ℝ)) :=
  durationInclusion_isOpenEmbedding.toOpenPartialHomeomorph durationInclusion

@[simp] theorem durationChart_source : durationChart.source = Set.univ := by
  simp [durationChart]

/-- The actual collar as an open partial homeomorphism with full cylinder source. -/
def collarPartial : OpenPartialHomeomorph Source Domain :=
  collar_isOpenEmbedding.toOpenPartialHomeomorph collar

@[simp] theorem collarPartial_source : collarPartial.source = Set.univ := by
  simp [collarPartial]

@[simp] theorem collarPartial_target : collarPartial.target = Set.range collar := by
  simp [collarPartial]

@[simp] theorem collarPartial_symm_boundary (z : Circle) :
    collarPartial.symm (boundary z) = (z, initialDuration) := by
  rw [← collar_boundary z]
  exact collar_isOpenEmbedding.toOpenPartialHomeomorph_left_inv collar

theorem collarPartial_symm_right_inv (y : Domain) (hy : y ∈ Set.range collar) :
    collar (collarPartial.symm y) = y :=
  collar_isOpenEmbedding.toOpenPartialHomeomorph_right_inv collar hy

/-- Actual local chart into the genuine Euclidean half-space at a boundary parameter. -/
def boundaryChart (z : Circle) : OpenPartialHomeomorph Domain HalfSpace :=
  (collarPartial.symm.trans ((circleChart z).prod durationChart)).transHomeomorph halfSpaceHomeomorph

/-- Literal chart coordinates, expressed through the actual collar inverse. -/
theorem boundaryChart_apply (z : Circle) (y : Domain) :
    boundaryChart z y = halfSpaceHomeomorph
      (circleChart z (collarPartial.symm y).1, durationInclusion (collarPartial.symm y).2) := rfl

/-- The chart radial coordinate is literally the actual collar duration. -/
theorem boundaryChart_radialCoordinate (z : Circle) (y : Domain) :
    (boundaryChart z y).val 0 = ((collarPartial.symm y).2 : ℝ) := by
  rw [boundaryChart_apply, halfSpaceHomeomorph_first]
  rfl

/-- Every literal boundary point is in its actual local half-space chart source. -/
theorem boundaryChart_mem_source (z : Circle) : boundary z ∈ (boundaryChart z).source := by
  change boundary z ∈ collarPartial.symm.source ∩
    collarPartial.symm ⁻¹' ((circleChart z).source ×ˢ durationChart.source)
  constructor
  · rw [OpenPartialHomeomorph.symm_source, collarPartial_target]
    exact boundary_mem_range_collar z
  · rw [Set.mem_preimage, collarPartial_symm_boundary]
    exact ⟨circleChart_mem_source z, by simp⟩

/-- The actual boundary appears at the zero radial coordinate. -/
@[simp] theorem boundaryChart_boundary_radial (z : Circle) :
    (boundaryChart z (boundary z)).val 0 = 0 := by
  rw [boundaryChart_radialCoordinate, collarPartial_symm_boundary]
  rfl

/-- In the collar the actual torus frontier is equivalent to zero duration. -/
theorem collar_frontier_iff_duration_zero (p : Source) :
    (collar p : Torus) ∈ frontier puncturedTorus ↔ (p.2 : ℝ) = 0 := by
  rw [frontier_puncturedTorus]
  constructor
  · rintro ⟨z, hz⟩
    have hzball : radius • (z : ℂ) ∈ Metric.closedBall (0 : ℂ) outerRadius := by
      simp only [Metric.mem_closedBall, dist_zero_right, scaled_circle_norm]
      dsimp [outerRadius]
      linarith [width_pos]
    have hpball : radialPlane p ∈ Metric.closedBall (0 : ℂ) outerRadius :=
      Metric.ball_subset_closedBall (by simpa using radialPlane_norm_lt_outerRadius p)
    change complexAngleMap (radius • (z : ℂ)) = complexAngleMap (radialPlane p) at hz
    have he := complexAngleMap_injOn_closedBall_of_lt_pi outerRadius_pos.le outerRadius_lt_pi
      hzball hpball hz
    have hn := congrArg norm he
    rw [scaled_circle_norm, radialPlane_norm] at hn
    linarith
  · intro h
    refine ⟨p.1, ?_⟩
    change complexAngleMap (radius • (p.1 : ℂ)) =
      complexAngleMap ((radius + (p.2 : ℝ)) • (p.1 : ℂ))
    rw [h, add_zero]

/-- On every actual chart source, the zero half-space coordinate exactly detects
membership in the previously proved actual torus frontier. -/
theorem boundaryChart_boundary_iff (z : Circle) (y : Domain)
    (hy : y ∈ (boundaryChart z).source) :
    (boundaryChart z y).val 0 = 0 ↔ (y : Torus) ∈ frontier puncturedTorus := by
  have hyr : y ∈ Set.range collar := by
    change y ∈ collarPartial.symm.source ∩
      collarPartial.symm ⁻¹' ((circleChart z).source ×ˢ durationChart.source) at hy
    simpa only [OpenPartialHomeomorph.symm_source, collarPartial_target] using hy.1
  rw [boundaryChart_radialCoordinate]
  have hi := collar_frontier_iff_duration_zero (collarPartial.symm y)
  simpa only [collarPartial_symm_right_inv y hyr] using hi.symm

/-- Actual frontier coverage by the genuine local half-space charts. -/
theorem boundary_has_halfSpace_chart (y : Domain) (hy : (y : Torus) ∈ frontier puncturedTorus) :
    ∃ z : Circle, y ∈ (boundaryChart z).source ∧ (boundaryChart z y).val 0 = 0 := by
  rw [frontier_puncturedTorus] at hy
  obtain ⟨z, hz⟩ := hy
  have he : y = boundary z := Subtype.ext hz.symm
  rw [he]
  exact ⟨z, boundaryChart_mem_source z, boundaryChart_boundary_radial z⟩

end KnotHolonomy.Geometry.PuncturedTorusCharts




