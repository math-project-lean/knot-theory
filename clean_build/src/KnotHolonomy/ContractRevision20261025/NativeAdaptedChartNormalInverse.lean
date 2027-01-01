import KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative

/-!
Invertibility of the actual derivative-defined normal transition.

The two genuine adapted charts and their actual inverse identity are enough.
The surface equation makes the normal derivative annihilate horizontal
vectors, and the original coordinate decomposition identifies the induced
normal map.  Projecting the true inverse chain rule gives both inverse
normal-transition identities.  No metric, first-jet vanishing, normal
orthogonality, determinant sign or desired connection law is assumed.

All source and target restrictions are those of the actual original charts.
This source is a candidate and makes no native qualification claim.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeAdaptedChartNormalInverse
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeNormalMeridianPaths
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261025.NativeAdaptedChartAxisDerivative
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomOverlap

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual original base and normal projections reconstruct a vector.
This is coordinate algebra, not a metric or orthogonal-frame identification. -/
theorem original_axis_normal_decomposition (v : Model 4) :
    v = axisCoordinates (baseCoordinates v) + normalInclusion (normalProjection v) := by
  delta normalInclusion normalProjection
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [axis_formula, base_formula, innerSL_apply_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

theorem original_normalProjection_normalInclusion (v : Model 2) :
    normalProjection (normalInclusion v) = v := by
  delta normalProjection normalInclusion
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [innerSL_apply_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- The full derivative inverse follows from the actual inverse-chart germ,
not from a postulated linear coordinate model. -/
theorem chartTransition_fderiv_inverse_apply (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (z v : Model 4)
    (hz : z ∈ C.chart.source) (hy : C.chart z ∈ D.chart.target) :
    fderiv ℝ (chartTransition G D C) (chartTransition G C D z)
      (fderiv ℝ (chartTransition G C D) z v) = v := by
  have hz' : chartTransition G C D z ∈ D.chart.source := D.chart.map_target hy
  have hy' : D.chart (chartTransition G C D z) ∈ C.chart.target := by
    change D.chart (D.chart.symm (C.chart z)) ∈ C.chart.target
    rw [D.chart.right_inv hy]
    exact C.chart.map_source hz
  have hF := (chartTransition_contDiffAt G C D z hz hy).differentiableAt (by simp)
  have hH := (chartTransition_contDiffAt G D C (chartTransition G C D z) hz' hy').differentiableAt (by simp)
  have he : (chartTransition G D C ∘ chartTransition G C D) =ᶠ[𝓝 z] id := by
    filter_upwards [(C.chart.trans D.chart.symm).open_source.mem_nhds ⟨hz, hy⟩] with y hy
    exact chartTransition_inverse G C D y hy.1 hy.2
  have hc := hH.hasFDerivAt.comp z hF.hasFDerivAt
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [hc.fderiv, fderiv_id] at hd
  exact congrArg (fun L : Model 4 →L[ℝ] Model 4 => L v) hd

/-- At the axis, the actual projected full derivative factors through the
original normal projection because the actual horizontal block vanishes. -/
theorem chartTransition_normal_derivative_factorization (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2) (v : Model 4)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    normalProjection (fderiv ℝ (chartTransition G C D) (axisCoordinates x) v) =
      normalTransition G C D x (normalProjection v) := by
  calc
    normalProjection (fderiv ℝ (chartTransition G C D) (axisCoordinates x) v) =
        normalProjection (fderiv ℝ (chartTransition G C D) (axisCoordinates x)
          (axisCoordinates (baseCoordinates v) + normalInclusion (normalProjection v))) :=
      congrArg (fun q => normalProjection
        (fderiv ℝ (chartTransition G C D) (axisCoordinates x) q))
        (original_axis_normal_decomposition v)
    _ = normalTransition G C D x (normalProjection v) := by
      rw [map_add, map_add,
        chartTransition_normal_horizontal_zero G C D x (baseCoordinates v) hx hy,
        zero_add]
      rfl

/-- The normal transition of the actual reverse chart is a left inverse.
The proof does not require the opposite base-normal block to vanish. -/
theorem normalTransition_left_inverse (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x w : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    normalTransition G D C (baseTransition G C D x)
      (normalTransition G C D x w) = w := by
  obtain ⟨hx', hy'⟩ := baseTransition_reverse_overlap G C D x hx hy
  have hi := congrArg normalProjection
    (chartTransition_fderiv_inverse_apply G C D (axisCoordinates x)
      (normalInclusion w) hx hy)
  rw [chartTransition_axis G C D x hx hy,
    chartTransition_normal_derivative_factorization G D C (baseTransition G C D x)
      (fderiv ℝ (chartTransition G C D) (axisCoordinates x) (normalInclusion w)) hx' hy'] at hi
  change normalTransition G D C (baseTransition G C D x)
    (normalTransition G C D x w) = normalProjection (normalInclusion w) at hi
  exact hi.trans (original_normalProjection_normalInclusion w)

/-- Bijectivity of the literal original normalTransition, derived from both
actual inverse identities on the actual overlap. -/
theorem normalTransition_bijective (G : Completion.Geometry d)
    (C D : AdaptedNormalChart G) (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (hy : C.chart (axisCoordinates x) ∈ D.chart.target) :
    Function.Bijective (normalTransition G C D x) := by
  constructor
  · intro v w hvw
    have he := congrArg (normalTransition G D C (baseTransition G C D x)) hvw
    rw [normalTransition_left_inverse G C D x v hx hy,
      normalTransition_left_inverse G C D x w hx hy] at he
    exact he
  · intro v
    refine ⟨normalTransition G D C (baseTransition G C D x) v, ?_⟩
    obtain ⟨hx', hy'⟩ := baseTransition_reverse_overlap G C D x hx hy
    have he := normalTransition_left_inverse G D C (baseTransition G C D x) v hx' hy'
    rw [baseTransition_inverse G C D x hx hy] at he
    exact he

end KnotHolonomy.ContractRevision20261025.NativeAdaptedChartNormalInverse
