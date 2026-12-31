import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceAxisEnergy
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceRows
import KnotHolonomy.Dots.Development.SingularAnalysis.SpatialClifford

/-! The literal full-source cutoff differential in the actual true-speed
Cartesian frame, with its exact physical norm, including the normal origin. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry
open SphereIntegration ReferenceConnection DiagonalCutoff NormalCone

/-- True scalar native derivative through the unchanged normal projection. -/
theorem regularSourceCutoff_mvfderiv {L : ℝ} (hL : 0 < L) (x : Source)
    (v : TangentSpace sourceModel x) :
    mvfderiv sourceModel (regularSourceCutoff L) x v = fderiv ℝ (planeCutoff L) x.2 v.2 := by
  change mvfderiv sourceModel (planeCutoff L ∘ Prod.snd) x v = _
  rw [mvfderiv_comp x ((planeCutoff_contDiff hL).differentiable (by simp) _).mdifferentiableAt
    mdifferentiableAt_snd,mvfderiv_eq_fderiv,mfderiv_snd]
  rfl

/-- The actual three directional derivatives in the proved full Cartesian
source frame, whose longitude retains its true inverse speed. -/
def regularSourceCutoffGradient (K : Representative) (L : ℝ) (x : Source) : SpatialHessian.Spatial :=
  WithLp.toLp 2 (fun i => mvfderiv sourceModel (regularSourceCutoff L) x (tubeCartesianSourceFrame K x i))

/-- Every actual derivative component is smooth through the axis by the genuine
native tangent-map regularity and the proved full-source Cartesian frame. -/
theorem regularSourceCutoffGradient_contMDiff (K : Representative) {L : ℝ} (hL : 0 < L) :
    ContMDiff sourceModel 𝓘(ℝ,SpatialHessian.Spatial) ∞ (regularSourceCutoffGradient K L) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro i
  change ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞
    (fun x : Source => mvfderiv sourceModel (regularSourceCutoff L) x (tubeCartesianSourceFrame K x i))
  exact contMDiffOn_univ.mp (source_frame_derivative_contMDiffOn K Set.univ isOpen_univ
    (regularSourceCutoff L) (regularSourceCutoff_contMDiff hL).contMDiffOn i)

/-- The longitudinal derivative is proved zero; the two normal components are
the literal Euclidean cutoff differential. -/
theorem regularSourceCutoffGradient_eq (K : Representative) {L : ℝ} (hL : 0 < L) (x : Source) :
    regularSourceCutoffGradient K L x = WithLp.toLp 2
      ![0,cutoffSlope L ‖x.2‖ * radialUnit x.2 0,cutoffSlope L ‖x.2‖ * radialUnit x.2 1] := by
  ext i
  fin_cases i <;>
    simp [regularSourceCutoffGradient,regularSourceCutoff_mvfderiv hL,tubeCartesianSourceFrame,
      planeCutoff_fderiv hL,cutoffDifferential,radialForm_apply,inner_coordinates]

/-- Exact physical squared norm on the full source, including the axis by the
proved cutoff zero germ. No polar metric is extended by declaration at zero. -/
theorem regularSourceCutoffGradient_norm_sq (K : Representative) {L : ℝ} (hL : 0 < L) (x : Source) :
    ‖regularSourceCutoffGradient K L x‖ ^ 2 = regularSourcePlaneEnergy L x := by
  by_cases hz : x.2 = 0
  · rw [regularSourceCutoffGradient_eq K hL x]
    simp [hz,radialUnit,regularSourcePlaneEnergy,planeEnergy,cutoffSlope]
  · have hs : radialUnit x.2 0 ^ 2 + radialUnit x.2 1 ^ 2 = 1 := by
      have h := congrArg (fun r : ℝ => r^2) (radialUnit_norm hz)
      simpa [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs] using h
    rw [regularSourceCutoffGradient_eq K hL x]
    simp only [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_add,Real.norm_eq_abs,sq_abs,
      regularSourcePlaneEnergy,planeEnergy]
    nlinarith only [congrArg (fun t : ℝ => cutoffSlope L ‖x.2‖ ^ 2 * t) hs]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
