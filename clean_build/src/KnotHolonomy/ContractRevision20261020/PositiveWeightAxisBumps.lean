import KnotHolonomy.ContractRevision20261020.PositiveWeightLiftOverlap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
Axis-centered scalar bumps for the unchanged radius-preserving cover.

The actual cover preserves the tangential projection and normal radius.  Hence
these explicit radial scalar bumps have exactly the same smooth expression
after pullback to the whole uniformizing source, including its axis.  This is
the local scalar ingredient for a finite relative gluing near the compact
original end cross sections t = 1; no replacement orbifold or weight admission
condition is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

theorem actualNormalProjection_normalInclusion (v : Model 2) :
    ASDGeometry.normalProjection (ASDGeometry.normalInclusion v) = v := by
  ext i
  fin_cases i <;>
    simp [ASDGeometry.normalProjection, ASDGeometry.normalInclusion,
      innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_succ]

theorem actualNormalProjection_tangentialProjection (z : Model 4) :
    ASDGeometry.normalProjection (ASDGeometry.tangentialProjection z) = 0 := by
  ext i
  fin_cases i <;>
    simp [ASDGeometry.normalProjection, ASDGeometry.tangentialProjection,
      innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_succ]

theorem actualTangentialProjection_normalInclusion (v : Model 2) :
    ASDGeometry.tangentialProjection (ASDGeometry.normalInclusion v) = 0 := by
  ext i
  fin_cases i <;>
    simp [ASDGeometry.normalInclusion, ASDGeometry.tangentialProjection,
      innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_succ]

theorem actualTangentialProjection_idempotent (z : Model 4) :
    ASDGeometry.tangentialProjection (ASDGeometry.tangentialProjection z) =
      ASDGeometry.tangentialProjection z := by
  ext i
  fin_cases i <;>
    simp [ASDGeometry.tangentialProjection, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]

theorem actualNormalProjection_uniformizing (nu : ℕ) (z : Model 4) :
    ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates nu z) =
      KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap nu
        (ASDGeometry.normalProjection z) := by
  simp only [ASDGeometry.normalUniformizingCoordinates, map_add,
    actualNormalProjection_tangentialProjection,
    actualNormalProjection_normalInclusion, zero_add]

theorem actualTangentialProjection_uniformizing (nu : ℕ) (z : Model 4) :
    ASDGeometry.tangentialProjection (ASDGeometry.normalUniformizingCoordinates nu z) =
      ASDGeometry.tangentialProjection z := by
  simp only [ASDGeometry.normalUniformizingCoordinates, map_add,
    actualTangentialProjection_idempotent,
    actualTangentialProjection_normalInclusion, add_zero]

/-- Euclidean squared distance from an axis center, expressed through the
literal original orthogonal coordinate projections. -/
def actualAxisSquaredDistance (c z : Model 4) : ℝ :=
  ‖ASDGeometry.tangentialProjection z - c‖ ^ 2 +
    ‖ASDGeometry.normalProjection z‖ ^ 2

theorem actualAxisSquaredDistance_contDiff (c : Model 4) :
    ContDiff ℝ ∞ (actualAxisSquaredDistance c) := by
  exact ((ASDGeometry.tangentialProjection.contDiff.sub contDiff_const).norm_sq
    (𝕜 := ℝ)).add (ASDGeometry.normalProjection.contDiff.norm_sq (𝕜 := ℝ))

theorem actualAxisSquaredDistance_uniformizing (nu : ℕ) (c z : Model 4) :
    actualAxisSquaredDistance c (ASDGeometry.normalUniformizingCoordinates nu z) =
      actualAxisSquaredDistance c z := by
  simp only [actualAxisSquaredDistance, actualTangentialProjection_uniformizing,
    actualNormalProjection_uniformizing,
    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_norm]

/-- `innerSq` and `outerSq` are squared radii.  Positivity of their difference
is required for the support/one estimates, but not for smoothness. -/
def actualAxisBump (c : Model 4) (innerSq outerSq : ℝ) (z : Model 4) : ℝ :=
  Real.smoothTransition
    ((outerSq - actualAxisSquaredDistance c z) / (outerSq - innerSq))

theorem actualAxisBump_contDiff (c : Model 4) (innerSq outerSq : ℝ) :
    ContDiff ℝ ∞ (actualAxisBump c innerSq outerSq) := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (actualAxisSquaredDistance_contDiff c)).div_const _)

theorem actualAxisBump_uniformizing (nu : ℕ) (c : Model 4)
    (innerSq outerSq : ℝ) (z : Model 4) :
    actualAxisBump c innerSq outerSq (ASDGeometry.normalUniformizingCoordinates nu z) =
      actualAxisBump c innerSq outerSq z := by
  simp only [actualAxisBump, actualAxisSquaredDistance_uniformizing]

theorem actualAxisBump_nonneg (c : Model 4) (innerSq outerSq : ℝ) (z : Model 4) :
    0 ≤ actualAxisBump c innerSq outerSq z :=
  Real.smoothTransition.nonneg _

theorem actualAxisBump_le_one (c : Model 4) (innerSq outerSq : ℝ) (z : Model 4) :
    actualAxisBump c innerSq outerSq z ≤ 1 :=
  Real.smoothTransition.le_one _

theorem actualAxisBump_eq_one (c : Model 4) {innerSq outerSq : ℝ}
    (hio : innerSq < outerSq) {z : Model 4}
    (hz : actualAxisSquaredDistance c z ≤ innerSq) :
    actualAxisBump c innerSq outerSq z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (sub_pos.mpr hio)).mpr
  linarith

theorem actualAxisBump_eq_zero (c : Model 4) {innerSq outerSq : ℝ}
    (hio : innerSq < outerSq) {z : Model 4}
    (hz : outerSq ≤ actualAxisSquaredDistance c z) :
    actualAxisBump c innerSq outerSq z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_nonneg.mpr hio.le)

theorem actualAxisBump_pos (c : Model 4) {innerSq outerSq : ℝ}
    (hio : innerSq < outerSq) {z : Model 4}
    (hz : actualAxisSquaredDistance c z < outerSq) :
    0 < actualAxisBump c innerSq outerSq z := by
  exact Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr hz) (sub_pos.mpr hio))

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- An actual ambient scalar from the SAME normal chart.  Subsequent global
smooth extension requires its closed support to lie inside this chart. -/
def actualAmbientAxisBump (C : ASDGeometry.AdaptedNormalChart G)
    (c : Model 4) (innerSq outerSq : ℝ) (q : Completion.Ambient d) : ℝ := by
  classical
  exact if q ∈ C.chart.target then
    actualAxisBump c innerSq outerSq (C.chart.symm q) else 0

theorem actualAmbientAxisBump_in_chart (C : ASDGeometry.AdaptedNormalChart G)
    (c : Model 4) (innerSq outerSq : ℝ) {z : Model 4} (hz : z ∈ C.chart.source) :
    actualAmbientAxisBump G C c innerSq outerSq (C.chart z) =
      actualAxisBump c innerSq outerSq z := by
  simp only [actualAmbientAxisBump, if_pos (C.chart.map_source hz), C.chart.left_inv hz]

/-- The actual canonical scalar lift equals the explicit smooth radial bump
at every point of the ORIGINAL full source, including every axis point. -/
theorem actualAmbientAxisBump_lift_eq (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (c : Model 4) (innerSq outerSq : ℝ) {z : Model 4}
    (hz : z ∈ ASDGeometry.uniformizingSource G nu C) :
    actualAmbientAxisBump G C c innerSq outerSq (ASDGeometry.uniformizingMap G nu C z) =
      actualAxisBump c innerSq outerSq z := by
  exact (actualAmbientAxisBump_in_chart G C c innerSq outerSq hz).trans
    (actualAxisBump_uniformizing nu c innerSq outerSq z)

theorem actualAmbientAxisBump_lift_contDiffOn (nu : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G) (c : Model 4) (innerSq outerSq : ℝ) :
    ContDiffOn ℝ ∞
      (fun z => actualAmbientAxisBump G C c innerSq outerSq
        (ASDGeometry.uniformizingMap G nu C z))
      (ASDGeometry.uniformizingSource G nu C) := by
  apply (actualAxisBump_contDiff c innerSq outerSq).contDiffOn.congr
  intro z hz
  exact actualAmbientAxisBump_lift_eq G nu C c innerSq outerSq hz

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
