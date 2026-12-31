import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
open private b2898_baseCLM b2898_baseCLM_apply from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAngularReferenceHasItsActualRelativeCurvatureCorrection

namespace KnotHolonomy.ProofExecution20261113.OriginalAngularDerivativeReadsTheNormalCurvatureOnTheUnitCutoffRegion

private def turn (z u v : Model 4) : ℝ :=
  ((u 2 * v 3 - u 3 * v 2) * (z 2 ^ 2 + z 3 ^ 2) -
   (z 2 * v 3 - z 3 * v 2) * (2 * z 2 * u 2 + 2 * z 3 * u 3)) /
   (z 2 ^ 2 + z 3 ^ 2) ^ 2

private theorem turn_symm (z u v : Model 4) : turn z u v = turn z v u := by
  unfold turn
  congr 1
  ring

private theorem along (z u : Model 4) :
    HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z)

private theorem angle_deriv (z u v : Model 4) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    HasDerivAt (fun t : ℝ => ASDGeometry.angularCoefficient (z + t • u) v)
      (turn z u v) 0 := by
  have hp : 0 < z 2 ^ 2 + z 3 ^ 2 := by
    rcases not_and_or.mp hn with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hc (i : Fin 4) : HasDerivAt (fun t : ℝ => (z + t • u) i) (u i) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (along z u)
  have hnum := ((hc 2).mul_const (v 3)).sub ((hc 3).mul_const (v 2))
  have hden := ((hc 2).pow 2).add ((hc 3).pow 2)
  have h := hnum.fun_div hden (by simpa using hp.ne')
  simpa [turn, ASDGeometry.angularCoefficient, Pi.sub_def, Pi.add_def, Pi.pow_def] using h

private theorem eval_along {f : Model 4 → Model 4 →L[ℝ] ℝ} {z : Model 4}
    (hf : DifferentiableAt ℝ f z) (u v : Model 4) :
    HasDerivAt (fun t : ℝ => f (z + t • u) v) ((fderiv ℝ f z u) v) 0 := by
  have h := (hf.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).comp_hasDerivAt_of_eq
    0 (along z u) (by simp)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, _root_.add_apply,
    _root_.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] using h

private theorem base_along {a : Model 2 → Model 2 →L[ℝ] ℝ} {z : Model 4}
    (ha : DifferentiableAt ℝ a (ASDGeometry.baseCoordinates z)) (u v : Model 4) :
    HasDerivAt (fun t : ℝ => a (ASDGeometry.baseCoordinates (z + t • u))
        (ASDGeometry.baseCoordinates v))
      ((fderiv ℝ a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u))
        (ASDGeometry.baseCoordinates v)) 0 := by
  have ha' : DifferentiableAt ℝ a (b2898_baseCLM z) := ha
  have h := ((ha'.hasFDerivAt.comp z b2898_baseCLM.hasFDerivAt).clm_apply
    (hasFDerivAt_const (b2898_baseCLM v) z)).comp_hasDerivAt_of_eq 0 (along z u) (by simp)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, _root_.add_apply,
    _root_.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply,
    b2898_baseCLM_apply] using h

private theorem base_read (v : Model 4) :
    ASDGeometry.baseCoordinates v 0 = v 0 ∧ ASDGeometry.baseCoordinates v 1 = v 1 := by
  norm_num [ASDGeometry.baseCoordinates, EuclideanSpace.basisFun_apply, PiLp.single_apply]

theorem angular_derivative_reads_the_normal_curvature_on_the_unit_cutoff_region :
∀ (a : Model 2 → Model 2 →L[ℝ] ℝ) (η : Model 4 → Model 4 →L[ℝ] ℝ) (z : Model 4),
  ¬ (z 2 = 0 ∧ z 3 = 0) →
  DifferentiableAt ℝ a (ASDGeometry.baseCoordinates z) →
  DifferentiableAt ℝ η z →
  (∀ᶠ y in 𝓝 z, ∀ w : Model 4, η y w = ASDGeometry.angularCoefficient y w +
    a (ASDGeometry.baseCoordinates y) (ASDGeometry.baseCoordinates w)) →
  ∀ u v : Model 4, (fderiv ℝ η z u) v - (fderiv ℝ η z v) u =
    normalCurvatureRead a (ASDGeometry.baseCoordinates z) * (u 0 * v 1 - u 1 * v 0) := by
  intro a η z hn ha hη hloc u v
  have row (p q : Model 4) : (fderiv ℝ η z p) q = turn z p q +
      (fderiv ℝ a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates p))
        (ASDGeometry.baseCoordinates q) := by
    apply (eval_along hη p q).unique
    apply ((angle_deriv z p q hn).add (base_along ha p q)).congr_of_eventuallyEq
    have ht : Tendsto (fun t : ℝ => z + t • p) (𝓝 0) (𝓝 z) := by
      simpa using (along z p).continuousAt.tendsto
    filter_upwards [ht.eventually hloc] with t h
    exact h q
  rw [row u v, row v u, turn_symm z u v, add_sub_add_left_eq_sub]
  have h := the_same_native_normal_curvature_coefficient_reads_the_ordered_horizontal_pair
    a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u) (ASDGeometry.baseCoordinates v)
  rw [(base_read u).1, (base_read u).2, (base_read v).1, (base_read v).2, mul_comm] at h
  exact h

private theorem checkedExpected :
  ∀ (a : Model 2 → Model 2 →L[ℝ] ℝ) (η : Model 4 → Model 4 →L[ℝ] ℝ) (z : Model 4),
  ¬ (z 2 = 0 ∧ z 3 = 0) →
  DifferentiableAt ℝ a (ASDGeometry.baseCoordinates z) →
  DifferentiableAt ℝ η z →
  (∀ᶠ y in 𝓝 z, ∀ w : Model 4, η y w = ASDGeometry.angularCoefficient y w +
    a (ASDGeometry.baseCoordinates y) (ASDGeometry.baseCoordinates w)) →
  ∀ u v : Model 4, (fderiv ℝ η z u) v - (fderiv ℝ η z v) u =
    normalCurvatureRead a (ASDGeometry.baseCoordinates z) * (u 0 * v 1 - u 1 * v 0) := angular_derivative_reads_the_normal_curvature_on_the_unit_cutoff_region

end KnotHolonomy.ProofExecution20261113.OriginalAngularDerivativeReadsTheNormalCurvatureOnTheUnitCutoffRegion
