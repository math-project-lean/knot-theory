import KnotHolonomy.ContractRevision20261029.OriginalWeightAxisAdmission
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
The actual global axis factor has an exact radial formula in its ORIGINAL
uniformizing chart, and its logarithmic derivative is computed there. This
connects the already constructed global admitted weight factor to the actual
local singular multiplier. No comparison between local and global integrals,
original core construction, or nonlinear solution is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.OriginalWeightAxisLocalProfile
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarBumps
open KnotHolonomy.ContractRevision20261029.OriginalWeightAxisFactor

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The same global factor, evaluated in the same actual ambient chart. -/
theorem globalAxisFactor_inner_chart
    (C : ASDGeometry.AdaptedNormalChart G) (c : Model 4)
    {innerSq outerSq : ℝ} (hio : innerSq < outerSq) (z : Model 4)
    (hz : z ∈ C.chart.source) (hinner : actualAxisSquaredDistance c z ≤ innerSq) :
    globalAxisFactor G C c innerSq outerSq (C.chart z) =
      ‖ASDGeometry.normalProjection z‖^2 / (1 + ‖ASDGeometry.normalProjection z‖^2) := by
  unfold globalAxisFactor
  rw [chartZeroExtension_in_chart G C _ hz]
  unfold axisCutoffProfile
  rw [actualAxisBump_eq_one c hio hinner]
  have hden : (1 + ‖ASDGeometry.normalProjection z‖^2) ≠ 0 := by positivity
  field_simp
  ring

/-- The original cover preserves exactly the radius entering the formula. -/
theorem globalAxisFactor_inner_uniformizing
    (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (c : Model 4)
    {innerSq outerSq : ℝ} (hio : innerSq < outerSq) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource G nu C)
    (hinner : actualAxisSquaredDistance c z ≤ innerSq) :
    globalAxisFactor G C c innerSq outerSq (ASDGeometry.uniformizingMap G nu C z) =
      ‖ASDGeometry.normalProjection z‖^2 / (1 + ‖ASDGeometry.normalProjection z‖^2) := by
  have hb := globalAxisFactor_inner_chart G C c hio
    (ASDGeometry.normalUniformizingCoordinates nu z) hz
    (by simpa only [actualAxisSquaredDistance_uniformizing] using hinner)
  simpa only [ASDGeometry.uniformizingMap,Function.comp_def,actualNormalProjection_uniformizing,
    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_norm] using hb

/-- Genuine derivative of the radial logarithm, on the original Euclidean
normal projection. Its singular coefficient is computed, not postulated. -/
theorem axisRadialLog_hasFDerivAt (z : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    HasFDerivAt
      (fun w : Model 4 => Real.log
        (‖ASDGeometry.normalProjection w‖^2 / (1 + ‖ASDGeometry.normalProjection w‖^2)))
      ((2 / (‖ASDGeometry.normalProjection z‖^2 *
        (1 + ‖ASDGeometry.normalProjection z‖^2))) •
        (innerSL ℝ (ASDGeometry.normalProjection z)).comp ASDGeometry.normalProjection) z := by
  have hn : 0 < ‖ASDGeometry.normalProjection z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hd : (1 + ‖ASDGeometry.normalProjection z‖^2) ≠ 0 := by positivity
  have hN := (ASDGeometry.normalProjection.hasFDerivAt (x := z)).norm_sq
  have hquot := (hasDerivAt_id (‖ASDGeometry.normalProjection z‖^2)).div
    ((hasDerivAt_const (‖ASDGeometry.normalProjection z‖^2) (1 : ℝ)).add
      (hasDerivAt_id (‖ASDGeometry.normalProjection z‖^2))) hd
  have hlog := (hquot.log (div_ne_zero hn.ne' hd)).comp_hasFDerivAt z hN
  dsimp only [Function.comp_def,Pi.div_apply,Pi.add_apply,id_eq] at hlog
  simp only [one_mul,zero_add,mul_one] at hlog
  have hc :
      ((1 + ‖ASDGeometry.normalProjection z‖^2 - ‖ASDGeometry.normalProjection z‖^2) /
        (1 + ‖ASDGeometry.normalProjection z‖^2)^2 /
        (‖ASDGeometry.normalProjection z‖^2 / (1 + ‖ASDGeometry.normalProjection z‖^2))) * 2 =
      2 / (‖ASDGeometry.normalProjection z‖^2 *
        (1 + ‖ASDGeometry.normalProjection z‖^2)) := by
    field_simp [hn.ne',hd]
    <;> ring
  convert hlog using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    two_smul,ContinuousLinearMap.add_apply,smul_eq_mul]
  rw [← hc]
  ring

/-- This differentiates the SAME global factor after the SAME original
uniformizing map, using equality on an actual neighborhood of z. -/
theorem globalAxisFactor_log_uniformizing_fderiv
    (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (c : Model 4)
    {innerSq outerSq : ℝ} (hio : innerSq < outerSq) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource G nu C)
    (hinner : actualAxisSquaredDistance c z < innerSq)
    (hoff : ASDGeometry.normalProjection z ≠ 0) :
    fderiv ℝ
      (fun w : Model 4 => Real.log
        (globalAxisFactor G C c innerSq outerSq (ASDGeometry.uniformizingMap G nu C w))) z =
      (2 / (‖ASDGeometry.normalProjection z‖^2 *
        (1 + ‖ASDGeometry.normalProjection z‖^2))) •
        (innerSL ℝ (ASDGeometry.normalProjection z)).comp ASDGeometry.normalProjection := by
  have he : (fun w : Model 4 => Real.log
      (globalAxisFactor G C c innerSq outerSq (ASDGeometry.uniformizingMap G nu C w))) =ᶠ[𝓝 z]
      (fun w : Model 4 => Real.log
        (‖ASDGeometry.normalProjection w‖^2 / (1 + ‖ASDGeometry.normalProjection w‖^2))) := by
    have hi : {w : Model 4 | actualAxisSquaredDistance c w < innerSq} ∈ 𝓝 z :=
      (isOpen_lt (actualAxisSquaredDistance_contDiff c).continuous continuous_const).mem_nhds hinner
    filter_upwards [(ASDGeometry.uniformizingSource_isOpen G nu C).mem_nhds hz,hi] with w hw hwi
    rw [globalAxisFactor_inner_uniformizing G nu C c hio w hw hwi.le]
  rw [he.fderiv_eq]
  exact (axisRadialLog_hasFDerivAt z hoff).fderiv

#print axioms globalAxisFactor_inner_chart
#print axioms globalAxisFactor_inner_uniformizing
#print axioms axisRadialLog_hasFDerivAt
#print axioms globalAxisFactor_log_uniformizing_fderiv
end KnotHolonomy.ContractRevision20261029.OriginalWeightAxisLocalProfile
