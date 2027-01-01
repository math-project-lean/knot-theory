import KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialRigidity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Radius differentiation and one-dimensional energy comparison for genuine
curves in the original cone coordinates. All differentiability hypotheses
are on the open parameter interval; no norm derivative at the axis is used.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadiusCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open BoundaryConeRadialRigidity

theorem normalRadius_continuous : Continuous normalRadius :=
  Real.continuous_sqrt.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.pow 2))

theorem normalRadius_nonneg (z : Model 4) : 0 ≤ normalRadius z :=
  Real.sqrt_nonneg _

theorem hasDerivAt_normalRadius {gamma : ℝ → Model 4} {v : Model 4} {t : ℝ}
    (h : HasDerivAt gamma v t) (hz : ¬ (gamma t 2 = 0 ∧ gamma t 3 = 0)) :
    HasDerivAt (fun s => normalRadius (gamma s)) (radialCoefficient (gamma t) v) t := by
  have h2 : HasDerivAt (fun s => gamma s 2) (v 2) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp_hasDerivAt t h
  have h3 : HasDerivAt (fun s => gamma s 3) (v 3) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt t h
  have hp : 0 < (gamma t 2)^2 + (gamma t 3)^2 :=
    Real.sqrt_pos.mp (normalRadius_pos_of_offAxis hz)
  have hs := ((h2.pow 2).add (h3.pow 2)).sqrt hp.ne'
  simp only [Pi.pow_apply, Pi.add_apply] at hs
  convert hs using 1 <;> simp only [radialCoefficient, normalRadius] <;> ring

theorem hasDerivAt_normalNorm {gamma : ℝ → Model 2} {v : Model 2} {t : ℝ}
    (h : HasDerivAt gamma v t) (hz : gamma t ≠ 0) :
    HasDerivAt (fun s => ‖gamma s‖) (NormalCone.radialForm (gamma t) v) t :=
  (NormalCone.norm_hasFDerivAt hz).comp_hasDerivAt t h

/-- Mean-value comparison for a real radius, with derivative control only
in the interior of the actual parameter segment. -/
theorem endpoint_le_of_deriv_sq_le (rho d : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ContinuousOn rho (Icc (0 : ℝ) 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt rho (d t) t)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, d t ^ 2 ≤ C ^ 2)
    (hzero : rho 0 = 0) : rho 1 ≤ C := by
  have hdiff : DifferentiableOn ℝ rho (interior (Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ interior (Icc (0 : ℝ) 1), deriv rho t ≤ C := by
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t ht).deriv]
    nlinarith [hb t ht]
  have he := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le hc hdiff hderiv
    0 (by constructor <;> norm_num) 1 (by constructor <;> norm_num) (by norm_num)
  simpa only [hzero, sub_zero, sub_zero, mul_one] using he

/-- Actual four-dimensional cone energy controls the change in normal radius.
The curve may start on the axis; its endpoint bound does not require any
unproved full-axis chart lift or local-isometry classification. -/
theorem normalRadius_endpoint_le_of_cone_energy (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (gamma velocity : ℝ → Model 4) (C : ℝ) (hC : 0 ≤ C)
    (hc : ContinuousOn gamma (Icc (0 : ℝ) 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt gamma (velocity t) t)
    (hz : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ (gamma t 2 = 0 ∧ gamma t 3 = 0))
    (henergy : ∀ t ∈ Ioo (0 : ℝ) 1,
      coneTensor n b a (gamma t) (velocity t) (velocity t) ≤ C ^ 2)
    (hzero : normalRadius (gamma 0) = 0) : normalRadius (gamma 1) ≤ C := by
  apply endpoint_le_of_deriv_sq_le (fun t => normalRadius (gamma t))
    (fun t => radialCoefficient (gamma t) (velocity t)) C hC
    (normalRadius_continuous.comp_continuousOn hc)
    (fun t ht => hasDerivAt_normalRadius (hd t ht) (hz t ht))
    (fun t ht => (radialCoefficient_sq_le n b a (gamma t) (velocity t)).trans (henergy t ht))
    hzero

theorem normalNorm_endpoint_le_of_radial_energy
    (gamma velocity : ℝ → Model 2) (C : ℝ) (hC : 0 ≤ C)
    (hc : ContinuousOn gamma (Icc (0 : ℝ) 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt gamma (velocity t) t)
    (hz : ∀ t ∈ Ioo (0 : ℝ) 1, gamma t ≠ 0)
    (henergy : ∀ t ∈ Ioo (0 : ℝ) 1,
      NormalCone.radialForm (gamma t) (velocity t) ^ 2 ≤ C ^ 2)
    (hzero : gamma 0 = 0) : ‖gamma 1‖ ≤ C := by
  apply endpoint_le_of_deriv_sq_le (fun t => ‖gamma t‖)
    (fun t => NormalCone.radialForm (gamma t) (velocity t)) C hC
    (continuous_norm.comp_continuousOn hc)
    (fun t ht => hasDerivAt_normalNorm (hd t ht) (hz t ht)) henergy
  simp only [hzero, norm_zero]

end KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadiusCalculus
