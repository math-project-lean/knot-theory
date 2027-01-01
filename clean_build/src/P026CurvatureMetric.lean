import P026SkewRecovery
import P026CurvatureDeck

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG32Metric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261020
open NativeCoverCoefficientCurvature NativeAdjointCurvatureRecovery NativeWeakCurvatureConstruction
open GG32Recovery

local instance endGroup : NormedAddCommGroup ModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance endSpace : NormedSpace ℝ ModelEnd := ContinuousLinearMap.toNormedSpace
local instance coeffGroup : NormedAddCommGroup (Model 4 →L[ℝ] ModelEnd) := ContinuousLinearMap.toNormedAddCommGroup
local instance coeffSpace : NormedSpace ℝ (Model 4 →L[ℝ] ModelEnd) := ContinuousLinearMap.toNormedSpace

/-- Differentiating the actual metric compatibility identity on its open
source keeps the coefficient derivative metric-skew, including at the axis. -/
theorem coefficient_derivative_skew
    (B : CoverCoefficients) (U : Set (Model 4)) (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U)
    (hmetric : ∀ x ∈ U, ∀ w a b, inner ℝ (B x w a) b + inner ℝ a (B x w b) = 0)
    (x : Model 4) (hx : x ∈ U) (v w : Model 4) (a b : AdjointModel) :
    inner ℝ (fderiv ℝ B x v w a) b + inner ℝ a (fderiv ℝ B x v w b) = 0 := by
  let eva : (Model 4 →L[ℝ] ModelEnd) →L[ℝ] AdjointModel :=
    (ContinuousLinearMap.apply ℝ AdjointModel a).comp
      (ContinuousLinearMap.apply ℝ ModelEnd w)
  let evb : (Model 4 →L[ℝ] ModelEnd) →L[ℝ] AdjointModel :=
    (ContinuousLinearMap.apply ℝ AdjointModel b).comp
      (ContinuousLinearMap.apply ℝ ModelEnd w)
  let Q : (Model 4 →L[ℝ] ModelEnd) →L[ℝ] ℝ :=
    (innerSL ℝ b).comp eva + (innerSL ℝ a).comp evb
  have hdx := (hB.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hd := Q.hasFDerivAt.comp x hdx.hasFDerivAt
  have he : (fun y => Q (B y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    change inner ℝ b (B y w a) + inner ℝ a (B y w b) = 0
    rw [real_inner_comm]
    exact hmetric y hy w a b
  have hzero := (hd.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const (0 : ℝ) x)
  have hv := congrArg (fun L : Model 4 →L[ℝ] ℝ => L v) hzero
  change inner ℝ b (fderiv ℝ B x v w a) + inner ℝ a (fderiv ℝ B x v w b) = 0 at hv
  rwa [real_inner_comm] at hv

theorem commutator_skew (R T : ModelEnd)
    (hR : ∀ a b, inner ℝ (R a) b + inner ℝ a (R b) = 0)
    (hT : ∀ a b, inner ℝ (T a) b + inner ℝ a (T b) = 0)
    (a b : AdjointModel) :
    inner ℝ ((R.comp T - T.comp R) a) b +
      inner ℝ a ((R.comp T - T.comp R) b) = 0 := by
  have h1 := hR (T a) b
  have h2 := hT a (R b)
  have h3 := hT (R a) b
  have h4 := hR a (T b)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    inner_sub_left, inner_sub_right]
  linarith

theorem operator_curvature_skew
    (B : CoverCoefficients) (U : Set (Model 4)) (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U)
    (hmetric : ∀ x ∈ U, ∀ w a b, inner ℝ (B x w a) b + inner ℝ a (B x w b) = 0)
    (x : Model 4) (hx : x ∈ U) (v w : Model 4) (a b : AdjointModel) :
    inner ℝ (coverOperatorCurvature B x v w a) b +
      inner ℝ a (coverOperatorCurvature B x v w b) = 0 := by
  have h1 := coefficient_derivative_skew B U hU hB hmetric x hx v w a b
  have h2 := coefficient_derivative_skew B U hU hB hmetric x hx w v a b
  have h3 := commutator_skew (B x v) (B x w) (hmetric x hx v) (hmetric x hx w) a b
  rw [coverOperatorCurvature_apply]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right] at h3 ⊢
  linarith

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

theorem original_operator_skew (p : Completion.Surface d)
    (x : Model 4) (hx : x ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (v w : Model 4) (a b : AdjointModel) :
    inner ℝ (coverOperatorCurvature (referenceCoverCoefficients S hS p) x v w a) b +
      inner ℝ a (coverOperatorCurvature (referenceCoverCoefficients S hS p) x v w b) = 0 :=
  operator_curvature_skew _ _ (S.atlas.charts p).uniformizing_open
    (referenceCoverCoefficients_condition S hS p).1
    (referenceCoverCoefficients_condition S hS p).2.1 x hx v w a b

/-- Unconditional exact identification of the actual adjoint action of the
recovered curvature with dB+[B,B] of the original reference coefficients. -/
theorem original_recovered_curvature_adjoint (p : Completion.Surface d)
    (x : Model 4) (hx : x ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (v w : Model 4) :
    commutatorContinuous SU2Model
      (recoveredCoverBilinear (referenceCoverCoefficients S hS p) x v w) =
      coverOperatorCurvature (referenceCoverCoefficients S hS p) x v w :=
  adjoint_curvatureRecovery_of_skew _ (original_operator_skew S hS p x hx v w)

#print axioms original_recovered_curvature_adjoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG32Metric
