import KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

/-!
The actual axis derivative of a transition between two original adapted
normal charts of the SAME GIVEN completion.

The surface equation first identifies the actual coordinate transition on
an open axis neighborhood.  Differentiation then proves that its horizontal
derivative has no normal component.  The actual inverse chart transition
gives an inverse for the actual base derivative, so the latter is bijective.

No cone metric, positive normal convention, normal-frame orthogonality,
vanishing base-normal derivative, or desired connection law is a premise.
In particular, the normal derivative of the base component is not claimed
to vanish here; that separate first-jet conclusion still needs the original
metric identity and its axis limit.

This source is a candidate.  No native qualification is claimed here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeNormalMeridianPaths
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

variable {K : Representative} {d : ImmersedDisk K}

theorem baseCoordinates_axisCoordinates (x : Model 2) :
    baseCoordinates (axisCoordinates x) = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [base_formula, axis_formula, EuclideanSpace.basisFun_apply]

theorem normalProjection_axisCoordinates (x : Model 2) :
    normalProjection (axisCoordinates x) = 0 := by
  delta normalProjection
  simp [axis_formula, innerSL_apply_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

/-- The actual transition maps the axis to the axis on the actual overlap.
This is a consequence of the original surface equations of the two charts. -/
theorem chartTransition_axis (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    chartTransition G C D (axisCoordinates x) =
      axisCoordinates (baseTransition G C D x) := by
  let z := chartTransition G C D (axisCoordinates x)
  have hz : z ∈ D.chart.source := D.chart.map_target hy
  have hs : C.chart (axisCoordinates x) ∈ range (Completion.surfaceMap d) :=
    (C.surface_iff _ hx).mpr
      (by simp [axis_formula, EuclideanSpace.basisFun_apply])
  have hsz : D.chart z ∈ range (Completion.surfaceMap d) := by
    change D.chart (D.chart.symm (C.chart (axisCoordinates x))) ∈ _
    rw [D.chart.right_inv hy]
    exact hs
  have hn : z 2 = 0 ∧ z 3 = 0 := (D.surface_iff z hz).mp hsz
  exact (axis_base z hn.1 hn.2).symm

/-- The inverse actual base transition is defined on the corresponding
actual overlap.  Neither map is extended by a nominal inverse. -/
theorem baseTransition_reverse_overlap (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    axisCoordinates (baseTransition G C D x) ∈ D.chart.source ∧
      D.chart (axisCoordinates (baseTransition G C D x)) ∈ C.chart.target := by
  rw [← chartTransition_axis G C D x hx hy]
  constructor
  · exact D.chart.map_target hy
  · change D.chart (D.chart.symm (C.chart (axisCoordinates x))) ∈ C.chart.target
    rw [D.chart.right_inv hy]
    exact C.chart.map_source hx

/-- The original derivative along the actual axis agrees with the actual
base-transition derivative, before projecting either component. -/
theorem chartTransition_axis_fderiv (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x v : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    fderiv ℝ (chartTransition G C D) (axisCoordinates x) (axisCoordinates v) =
      axisCoordinates (fderiv ℝ (baseTransition G C D) x v) := by
  have he : (fun y : Model 2 => chartTransition G C D (axisCoordinates y))
      =ᶠ[𝓝 x] (fun y : Model 2 => axisCoordinates (baseTransition G C D y)) := by
    filter_upwards [transition_overlap_eventually G C D x hx hy] with y hy
    exact chartTransition_axis G C D y hy.1 hy.2
  have hF := (chartTransition_contDiffAt G C D (axisCoordinates x) hx hy).differentiableAt (by simp)
  have hb := (baseTransition_smoothAt G C D x hx hy).differentiableAt (by simp)
  have hleft := hF.hasFDerivAt.comp x axisInclusion.hasFDerivAt
  have hright := axisInclusion.hasFDerivAt.comp x hb.hasFDerivAt
  have hd := he.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (chartTransition G C D ∘ axisCoordinates) x =
    fderiv ℝ ((axisInclusion : Model 2 → Model 4) ∘ baseTransition G C D) x at hd
  rw [hleft.fderiv, hright.fderiv] at hd
  exact congrArg (fun L : Model 2 →L[ℝ] Model 4 => L v) hd

/-- This lower-left block vanishes by the actual surface equation.  It does
not assert that the opposite, base-normal block vanishes. -/
theorem chartTransition_normal_horizontal_zero (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x v : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    normalProjection
      (fderiv ℝ (chartTransition G C D) (axisCoordinates x) (axisCoordinates v)) = 0 := by
  rw [chartTransition_axis_fderiv G C D x v hx hy]
  exact normalProjection_axisCoordinates _

theorem baseTransition_inverse (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    baseTransition G D C (baseTransition G C D x) = x := by
  change baseCoordinates (C.chart.symm
    (D.chart (axisCoordinates (baseTransition G C D x)))) = x
  rw [← chartTransition_axis G C D x hx hy]
  change baseCoordinates (C.chart.symm
    (D.chart (D.chart.symm (C.chart (axisCoordinates x))))) = x
  rw [D.chart.right_inv hy, C.chart.left_inv hx]
  exact baseCoordinates_axisCoordinates x

/-- The actual reverse base derivative is a left inverse.  The chain rule
is justified by the true inverse identity on an actual neighborhood. -/
theorem baseTransition_fderiv_left_inverse (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x v : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    fderiv ℝ (baseTransition G D C) (baseTransition G C D x)
      (fderiv ℝ (baseTransition G C D) x v) = v := by
  obtain ⟨hx', hy'⟩ := baseTransition_reverse_overlap G C D x hx hy
  have hb := (baseTransition_smoothAt G C D x hx hy).differentiableAt (by simp)
  have hi := (baseTransition_smoothAt G D C (baseTransition G C D x) hx' hy').differentiableAt (by simp)
  have he : (baseTransition G D C ∘ baseTransition G C D) =ᶠ[𝓝 x] id := by
    filter_upwards [transition_overlap_eventually G C D x hx hy] with y hy
    exact baseTransition_inverse G C D y hy.1 hy.2
  have hc := hi.hasFDerivAt.comp x hb.hasFDerivAt
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [hc.fderiv, fderiv_id] at hd
  exact congrArg (fun L : Model 2 →L[ℝ] Model 2 => L v) hd

/-- Both actual base derivatives are inverse.  In particular every original
base tangent occurs in the metric limit test; no surjectivity premise is added. -/
theorem baseTransition_fderiv_bijective (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    Function.Bijective (fderiv ℝ (baseTransition G C D) x) := by
  constructor
  · intro v w hvw
    have he := congrArg (fderiv ℝ (baseTransition G D C) (baseTransition G C D x)) hvw
    rw [baseTransition_fderiv_left_inverse G C D x v hx hy,
      baseTransition_fderiv_left_inverse G C D x w hx hy] at he
    exact he
  · intro v
    refine ⟨fderiv ℝ (baseTransition G D C) (baseTransition G C D x) v, ?_⟩
    obtain ⟨hx', hy'⟩ := baseTransition_reverse_overlap G C D x hx hy
    have he := baseTransition_fderiv_left_inverse G D C
      (baseTransition G C D x) v hx' hy'
    rw [baseTransition_inverse G C D x hx hy] at he
    exact he

end KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative
