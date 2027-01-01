import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17Data
import P026RetainedCurvatureAlgebra

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG32Deck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261020
open NativeCoverCoefficientCurvature
open GG13 GG17 GG17ConnectionDeck

local instance endGroup : NormedAddCommGroup ModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance endSpace : NormedSpace ℝ ModelEnd := ContinuousLinearMap.toNormedSpace
local instance coeffGroup : NormedAddCommGroup (Model 4 →L[ℝ] ModelEnd) := ContinuousLinearMap.toNormedAddCommGroup
local instance coeffSpace : NormedSpace ℝ (Model 4 →L[ℝ] ModelEnd) := ContinuousLinearMap.toNormedSpace

/-- Differentiating the already proved coefficient transformation law. The
hypotheses here are discharged by original chart data in the theorem below. -/
theorem coefficient_derivative_covariance
    (B : CoverCoefficients) (U : Set (Model 4)) (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (D : Model 4 →L[ℝ] Model 4)
    (rho : AdjointModel ≃ₗᵢ[ℝ] AdjointModel) (hDU : MapsTo D U U)
    (hcov : ∀ x ∈ U, ∀ w a, B (D x) (D w) (rho a) = rho (B x w a))
    (x : Model 4) (hx : x ∈ U) (v w : Model 4) (a : AdjointModel) :
    fderiv ℝ B (D x) (D v) (D w) (rho a) = rho (fderiv ℝ B x v w a) := by
  let evL : (Model 4 →L[ℝ] ModelEnd) →L[ℝ] AdjointModel :=
    (ContinuousLinearMap.apply ℝ AdjointModel (rho a)).comp
      (ContinuousLinearMap.apply ℝ ModelEnd (D w))
  let evR : (Model 4 →L[ℝ] ModelEnd) →L[ℝ] AdjointModel :=
    (ContinuousLinearMap.apply ℝ AdjointModel a).comp
      (ContinuousLinearMap.apply ℝ ModelEnd w)
  have hdx := (hB.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdDx := (hB.contDiffAt (hU.mem_nhds (hDU hx))).differentiableAt (by simp)
  have hleft := evL.hasFDerivAt.comp x (hdDx.hasFDerivAt.comp x D.hasFDerivAt)
  have hright := rho.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
    (evR.hasFDerivAt.comp x hdx.hasFDerivAt)
  have heq : (fun y => evL (B (D y))) =ᶠ[𝓝 x] fun y => rho (evR (B y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hcov y hy w a
  have he := (hleft.congr_of_eventuallyEq heq.symm).unique hright
  exact congrArg (fun L : Model 4 →L[ℝ] AdjointModel => L v) he

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- Both historical native coefficient names designate the very same original
coverConnection witness. This is definitional, with no new coefficient choice. -/
theorem retained_coefficients_eq_actual (p : Completion.Surface d) :
    referenceCoverCoefficients S hS p = actualReferenceCoverCoefficients S hS p := rfl

/-- Full uniformizing source, including the axis, and the literal native deck
differential in both covariant slots. -/
theorem actual_coefficient_derivative_deck (p : Completion.Surface d) (k : ℤ)
    (x : Model 4) (hx : x ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (v w : Model 4) (a : AdjointModel) :
    fderiv ℝ (referenceCoverCoefficients S hS p) (deckCoordinates nu k x)
      (deckCoordinateCLM nu k v) (deckCoordinateCLM nu k w) ((S.atlas.charts p).isotropy k a) =
    (S.atlas.charts p).isotropy k (fderiv ℝ (referenceCoverCoefficients S hS p) x v w a) := by
  apply coefficient_derivative_covariance (referenceCoverCoefficients S hS p)
    (uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (S.atlas.charts p).uniformizing_open (referenceCoverCoefficients_condition S hS p).1
    (deckCoordinateCLM nu k) ((S.atlas.charts p).isotropy k)
  · intro y hy
    exact (S.atlas.charts p).deck_source k y hy
  · intro y hy b c
    exact actualReferenceCoverCoefficients_deck S hS p k y hy b c
  · exact hx

/-- The Cartan curvature of the SAME original reference connection transforms
in both slots on the full retained chart. No curvature equivariance hypothesis
is accepted: it follows from the established connection law by differentiation. -/
theorem actual_operator_curvature_deck (p : Completion.Surface d) (k : ℤ)
    (x : Model 4) (hx : x ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (v w : Model 4) (a : AdjointModel) :
    coverOperatorCurvature (referenceCoverCoefficients S hS p) (deckCoordinates nu k x)
      (deckCoordinateCLM nu k v) (deckCoordinateCLM nu k w) ((S.atlas.charts p).isotropy k a) =
    (S.atlas.charts p).isotropy k
      (coverOperatorCurvature (referenceCoverCoefficients S hS p) x v w a) := by
  have hcov := actualReferenceCoverCoefficients_deck S hS p k x hx
  change ∀ b c, referenceCoverCoefficients S hS p (deckCoordinates nu k x)
    (deckCoordinateCLM nu k b) ((S.atlas.charts p).isotropy k c) =
    (S.atlas.charts p).isotropy k (referenceCoverCoefficients S hS p x b c) at hcov
  rw [coverOperatorCurvature_apply, coverOperatorCurvature_apply]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub]
  rw [actual_coefficient_derivative_deck S hS p k x hx v w a,
    actual_coefficient_derivative_deck S hS p k x hx w v a,
    hcov w a, hcov v a, hcov v, hcov w]

#print axioms actual_coefficient_derivative_deck
#print axioms actual_operator_curvature_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG32Deck
