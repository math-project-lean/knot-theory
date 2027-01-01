import KnotHolonomy.ContractRevision20261025.NativeConeMetricNormalBounds
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension
import KnotHolonomy.ContractRevision20261025.NativeEuclideanBaseMetric
import KnotHolonomy.FullContracts20261013.BoundaryConeMetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.LinearMap
import KnotHolonomy.ContractRevision20261025.NativeNormalSmoothFrame
import KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
import KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomGlobalRaw

/-!
Exact four-body normal-geometry construction candidate owner.
The positive cone tensor has only the recorded definitional proof delta; the
local cone metric, given-G background metric and same-projection restriction
retain their exact original bodies and every public name. No tangent norm or
topology is installed. No global compatible cone/end metric, updated joint Raw,
eta/reference transport or positive-normal convention is asserted.
Native qualification and adoption remain pending.
-/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeLiteralConePositiveTensor -/
section

/-!
The literal original cone tensor as a symmetric positive continuous bilinear
form at each off-axis coordinate point.  The original base metric, normal
connection, geodesic radius and squared cone denominator are retained.

This is a construction of the local tensor, before any global Raw is assumed.
Its positivity supplies the local SmoothMetric.positive obligation for this
literal tensor.  It does not choose a chart atlas, prove overlap invariance,
construct a global metric, prescribe an end metric, or construct a joint Raw.
The remaining coefficient-smoothness and transport/gluing obligations are
separate. No normal orientation, frame convention or desired connection law
is assumed. Native validation and adoption remain pending.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeLiteralConePositiveTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
open KnotHolonomy.ContractRevision20261025.NativeConeMetricNormalBounds

section FiniteDimensionalPullback
variable {V W : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [Module ℝ V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [Module ℝ W] [ContinuousSMul ℝ W]

/-- Pull back a continuous bilinear form without installing any tangent norm.
Continuity follows from the existing finite-dimensional topological module,
the same construction used by the original BoundaryConeMetric tensor. -/
def finiteDimensionalBilinearPullback (T : W →L[ℝ] W →L[ℝ] ℝ)
    (P : V →L[ℝ] W) : V →L[ℝ] V →L[ℝ] ℝ :=
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => T (P u) (P v))
    (by intro u v w; simp only [map_add, add_apply])
    (by intro c u v; simp only [map_smul, smul_apply])
    (by intro u v w; simp only [map_add])
    (by intro c u v; simp only [map_smul])
  (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap

theorem finiteDimensionalBilinearPullback_apply (T : W →L[ℝ] W →L[ℝ] ℝ)
    (P : V →L[ℝ] W) (u v : V) :
    finiteDimensionalBilinearPullback T P u v = T (P u) (P v) := rfl

end FiniteDimensionalPullback

/-- The actual radial covector of the original geodesic-radius coordinates. -/
def literalRadialCovector (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  (normalRadius z)⁻¹ •
    (z 2 • coordinateProjection 2 + z 3 • coordinateProjection 3)

theorem literalRadialCovector_apply (z v : Model 4) :
    literalRadialCovector z v = radialCoefficient z v := by
  change literalRadialCovector z v = (z 2 * v 2 + z 3 * v 3) / normalRadius z
  simp only [literalRadialCovector, smul_apply, add_apply,
    coordinateProjection_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The same supplied connection is added to the original angular covector. -/
def literalConnectionAngularCovector
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  ((z 2)^2 + (z 3)^2)⁻¹ •
    (z 2 • coordinateProjection 3 - z 3 • coordinateProjection 2) +
      (a (baseCoordinates z)).comp baseProjection

theorem literalConnectionAngularCovector_apply
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z v : Model 4) :
    literalConnectionAngularCovector a z v =
      angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v) := by
  change literalConnectionAngularCovector a z v =
    (z 2 * v 3 - z 3 * v 2) / ((z 2)^2 + (z 3)^2) +
      a (baseCoordinates z) (baseCoordinates v)
  simp only [literalConnectionAngularCovector, smul_apply, add_apply, sub_apply,
    coordinateProjection_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    baseProjection_apply, div_eq_mul_inv]
  ring

/-- The radial and angular covectors detect both original normal components.
The sign in the determinant is the original positive angular convention. -/
theorem literal_normal_coframe_detects_zero (z v : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0))
    (hr : radialCoefficient z v = 0) (ha : angularCoefficient z v = 0) :
    v 2 = 0 ∧ v 3 = 0 := by
  have hd : z 2 * v 2 + z 3 * v 3 = 0 :=
    (div_eq_zero_iff.mp hr).resolve_right (normal_radius_pos z hz).ne'
  have he : z 2 * v 3 - z 3 * v 2 = 0 :=
    (div_eq_zero_iff.mp ha).resolve_right (normal_square_ne_zero z hz)
  have hp : ((z 2)^2 + (z 3)^2) * ((v 2)^2 + (v 3)^2) = 0 := by
    calc
      ((z 2)^2 + (z 3)^2) * ((v 2)^2 + (v 3)^2) =
          (z 2 * v 2 + z 3 * v 3)^2 + (z 2 * v 3 - z 3 * v 2)^2 := by ring
      _ = 0 := by rw [hd, he]; norm_num
  have hv : (v 2)^2 + (v 3)^2 = 0 :=
    (mul_eq_zero.mp hp).resolve_left (normal_square_ne_zero z hz)
  constructor <;> nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]

/-- Full detection includes the same connection term.  When the base vector
is zero, linearity removes that term; no flatness or gauge choice is used. -/
theorem literal_cone_coframe_detects_zero
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z v : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) (hb : baseCoordinates v = 0)
    (hr : radialCoefficient z v = 0)
    (ha : angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v) = 0) :
    v = 0 := by
  have hang : angularCoefficient z v = 0 := by simpa only [hb, map_zero, add_zero] using ha
  obtain ⟨h2, h3⟩ := literal_normal_coframe_detects_zero z v hz hr hang
  have h0 : v 0 = 0 := by
    have h := congrArg (fun x : Model 2 => x 0) hb
    change (v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = (0 : Model 2) 0 at h
    simpa [EuclideanSpace.basisFun_apply] using h
  have h1 : v 1 = 0 := by
    have h := congrArg (fun x : Model 2 => x 1) hb
    change (v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = (0 : Model 2) 1 at h
    simpa [EuclideanSpace.basisFun_apply] using h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem literal_cone_base_nonneg (b : SmoothMetric (n := 2) (Model 2))
    (z v : Model 4) : 0 ≤ coneBaseTensor b z v v := by
  let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm
    (baseCoordinates v)
  change 0 ≤ b.tensor (baseCoordinates z) w w
  by_cases hw : w = 0
  · simp only [hw, map_zero, ContinuousLinearMap.zero_apply, le_refl]
  · exact (b.positive (baseCoordinates z) w hw).le

theorem literal_cone_base_positive (b : SmoothMetric (n := 2) (Model 2))
    (z v : Model 4) (hv : baseCoordinates v ≠ 0) :
    0 < coneBaseTensor b z v v := by
  apply b.positive
  intro hzero
  apply hv
  have h := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)) hzero
  simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using h

theorem literal_cone_diagonal (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z v : Model 4) :
    coneTensor nu b a z v v = coneBaseTensor b z v v +
      (radialCoefficient z v)^2 +
      (normalRadius z)^2 / (nu : ℝ)^2 *
        (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v))^2 := by
  unfold coneTensor coneBaseTensor
  ring

/-- Actual positivity of the literal cone formula.  The natural-number
positivity is exactly the original cone-parameter requirement. -/
theorem literal_coneTensor_positive (nu : ℕ) (hnu : 0 < nu)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z v : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) (hv : v ≠ 0) :
    0 < coneTensor nu b a z v v := by
  have hnuR : 0 < (nu : ℝ) := by exact_mod_cast hnu
  have hc : 0 < (normalRadius z)^2 / (nu : ℝ)^2 :=
    div_pos (sq_pos_of_pos (normal_radius_pos z hz)) (sq_pos_of_pos hnuR)
  have hb0 := literal_cone_base_nonneg b z v
  have hr0 := sq_nonneg (radialCoefficient z v)
  have ha0 := mul_nonneg hc.le
    (sq_nonneg (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v)))
  rw [literal_cone_diagonal]
  by_cases hb : baseCoordinates v = 0
  · by_cases hr : radialCoefficient z v = 0
    · have ha : angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v) ≠ 0 := by
        intro h
        exact hv (literal_cone_coframe_detects_zero a z v hz hb hr h)
      have hap := mul_pos hc (sq_pos_of_ne_zero ha)
      linarith
    · have hrp := sq_pos_of_ne_zero hr
      linarith
  · have hbp := literal_cone_base_positive b z v hb
    linarith

/-- A genuine continuous bilinear tensor, not merely a scalar formula.  Its
three terms are precisely the original base, radial and connection-angular
terms with the original squared cone denominator. -/
def literalConeTensorCLM (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
  let P := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm.toContinuousLinearMap.comp
    baseProjection
  finiteDimensionalBilinearPullback (b.tensor (baseCoordinates z)) P +
    finiteDimensionalBilinearPullback (ContinuousLinearMap.mul ℝ ℝ) (literalRadialCovector z) +
    ((normalRadius z)^2 / (nu : ℝ)^2) •
      finiteDimensionalBilinearPullback (ContinuousLinearMap.mul ℝ ℝ)
        (literalConnectionAngularCovector a z)

theorem literalConeTensorCLM_apply (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) :
    literalConeTensorCLM nu b a z u v = coneTensor nu b a z u v := by
  simp only [literalConeTensorCLM, add_apply, smul_apply, smul_eq_mul,
    finiteDimensionalBilinearPullback_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.comp_apply, baseProjection_apply, literalRadialCovector_apply,
    literalConnectionAngularCovector_apply]
  change coneBaseTensor b z u v + radialCoefficient z u * radialCoefficient z v +
    (normalRadius z)^2 / (nu : ℝ)^2 *
      ((angularCoefficient z u + a (baseCoordinates z) (baseCoordinates u)) *
        (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v))) = _
  unfold coneTensor coneBaseTensor
  ring

theorem literalConeTensorCLM_symmetric (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) :
    literalConeTensorCLM nu b a z u v = literalConeTensorCLM nu b a z v u := by
  rw [literalConeTensorCLM_apply, literalConeTensorCLM_apply]
  unfold coneTensor
  rw [b.symmetric (baseCoordinates z)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates u))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates v))]
  ring

theorem literalConeTensorCLM_positive (nu : ℕ) (hnu : 0 < nu)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z v : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) (hv : v ≠ 0) :
    0 < literalConeTensorCLM nu b a z v v := by
  rw [literalConeTensorCLM_apply]
  exact literal_coneTensor_positive nu hnu b a z v hz hv

/-- The corresponding actual tangent-space tensor in the Euclidean normal
chart. This uses the original tangent identification, not a new metric. -/
def literalConeTangentTensor (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    TangentSpace (𝓡 4) z →L[ℝ] TangentSpace (𝓡 4) z →L[ℝ] ℝ :=
  finiteDimensionalBilinearPullback (literalConeTensorCLM nu b a z)
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap

/-- Exactly the local positivity obligation required by SmoothMetric.positive,
for the constructed literal tangent tensor on the off-axis coordinate locus. -/
theorem literalConeTangentTensor_positive (nu : ℕ) (hnu : 0 < nu)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0))
    (v : TangentSpace (𝓡 4) z) (hv : v ≠ 0) :
    0 < literalConeTangentTensor nu b a z v v := by
  let P : TangentSpace (𝓡 4) z ≃L[ℝ] Model 4 :=
    NormedSpace.fromTangentSpace (𝕜 := ℝ) z
  change 0 < literalConeTensorCLM nu b a z (P v) (P v)
  apply literalConeTensorCLM_positive nu hnu b a z (P v) hz
  intro hzero
  apply hv
  apply P.injective
  simpa only [map_zero] using hzero

end KnotHolonomy.ContractRevision20261025.NativeLiteralConePositiveTensor

end -- close original EOF noncomputable section

end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeLiteralConePositiveTensor -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeLiteralConeLocalMetric -/
section

/-!
A genuine SmoothMetric for the literal original cone formula on its actual
punctured coordinate domain.  Smoothness of the supplied base metric is read
from its original coefficients_smooth field, and smoothness of the supplied
normal connection is the same local condition in ConeNormalForm.

The carrier is precisely the original off-axis open subset of Model 4.
Tangents are transported by the actual derivative of its open inclusion.
Every SmoothMetric field is constructed, with the original cone integer and
connection.  No global chart-overlap, prescribed end agreement, reduction,
angular-form gluing, or joint Raw is asserted.  Those global obligations
remain open. This source and its new positivity import are candidates.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeLiteralConeLocalMetric
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
open KnotHolonomy.ContractRevision20261025.NativeConeMetricNormalBounds
open KnotHolonomy.ContractRevision20261025.NativeEuclideanBaseMetric
open KnotHolonomy.ContractRevision20261025.NativeLiteralConePositiveTensor

local notation "e2" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Full smoothness of the original base coefficient, not an added assumption. -/
theorem original_base_coefficient_contDiff
    (b : SmoothMetric (n := 2) (Model 2)) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun x : Model 2 => b.tensor x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e2 i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e2 j))) := by
  apply contDiffOn_univ.mp
  simpa [chartFrame] using b.coefficients_smooth (0 : Model 2) i j

/-- The actual original base tensor is smooth on moving coordinate vectors. -/
theorem literal_cone_base_quadratic_contDiff
    (b : SmoothMetric (n := 2) (Model 2)) :
    ContDiff ℝ ∞ (fun p : Model 4 × Model 4 => coneBaseTensor b p.1 p.2 p.2) := by
  have hX : ContDiff ℝ ∞ (fun p : Model 4 × Model 4 => baseCoordinates p.1) := by
    simpa only [Function.comp_def, baseProjection_apply] using
      baseProjection.contDiff.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Model 4 × Model 4 → Model 4))
  have hV : ContDiff ℝ ∞ (fun p : Model 4 × Model 4 => baseCoordinates p.2) := by
    simpa only [Function.comp_def, baseProjection_apply] using
      baseProjection.contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Model 4 × Model 4 → Model 4))
  have hv (i : Fin 2) : ContDiff ℝ ∞ (fun p : Model 4 × Model 4 => baseCoordinates p.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hV
  have hb (i j : Fin 2) : ContDiff ℝ ∞ (fun p : Model 4 × Model 4 =>
      b.tensor (baseCoordinates p.1)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates p.1)).symm (e2 i))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates p.1)).symm (e2 j))) :=
    (original_base_coefficient_contDiff b i j).comp hX
  have hsum := (((((hv 0).mul (hv 0)).mul (hb 0 0)).add
    (((hv 0).mul (hv 1)).mul (hb 0 1))).add
    (((hv 1).mul (hv 0)).mul (hb 1 0))).add
    (((hv 1).mul (hv 1)).mul (hb 1 1))
  convert hsum using 1
  funext p
  exact euclideanMetric_tensor_coordinates b (baseCoordinates p.1)
    (baseCoordinates p.2) (baseCoordinates p.2)

/-- Smoothness of the literal quadratic formula at every off-axis point.
The connection hypothesis is exactly the original ConeNormalForm smoothness. -/
theorem literal_cone_quadratic_contDiffAt (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (z v : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 => coneTensor nu b a p.1 p.2 p.2) (z, v) := by
  have hzc (i : Fin 4) : ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 => p.1 i) (z, v) :=
    ((coordinateProjection i).contDiff.comp contDiff_fst).contDiffAt
  have hvc (i : Fin 4) : ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 => p.2 i) (z, v) :=
    ((coordinateProjection i).contDiff.comp contDiff_snd).contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 => (p.1 2)^2 + (p.1 3)^2) (z, v) :=
    ((hzc 2).pow 2).add ((hzc 3).pow 2)
  have hR : ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 => normalRadius p.1) (z, v) :=
    hd.sqrt (normal_square_ne_zero z hz)
  have hr : ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 => radialCoefficient p.1 p.2) (z, v) :=
    (((hzc 2).mul (hvc 2)).add ((hzc 3).mul (hvc 3))).div hR
      (normal_radius_pos z hz).ne'
  have ht : ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 => angularCoefficient p.1 p.2) (z, v) :=
    (((hzc 2).mul (hvc 3)).sub ((hzc 3).mul (hvc 2))).div hd
      (normal_square_ne_zero z hz)
  have hX : ContDiff ℝ ∞ (fun p : Model 4 × Model 4 => baseCoordinates p.1) := by
    simpa only [Function.comp_def, baseProjection_apply] using
      baseProjection.contDiff.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Model 4 × Model 4 → Model 4))
  have hV : ContDiff ℝ ∞ (fun p : Model 4 × Model 4 => baseCoordinates p.2) := by
    simpa only [Function.comp_def, baseProjection_apply] using
      baseProjection.contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Model 4 × Model 4 → Model 4))
  have hc : ContDiffAt ℝ ∞ (fun p : Model 4 × Model 4 =>
      a (baseCoordinates p.1) (baseCoordinates p.2)) (z, v) :=
    ((ha.comp hX).clm_apply hV).contDiffAt
  have hA := ht.add hc
  have h := (((literal_cone_base_quadratic_contDiff b).contDiffAt.add (hr.mul hr)).add
    ((((hR.pow 2).div_const ((nu : ℝ)^2)).mul hA).mul hA))
  simpa only [coneTensor, coneBaseTensor] using h

/-- The carrier is the actual original off-axis locus, with its inherited
open-manifold structure. -/
def literalConeOpen : TopologicalSpace.Opens (Model 4) :=
  ⟨{z | ¬ (z 2 = 0 ∧ z 3 = 0)}, by
    change IsOpen (({z : Model 4 | z 2 = 0} ∩ {z : Model 4 | z 3 = 0})ᶜ)
    exact ((isClosed_eq (coordinateProjection 2).continuous continuous_const).inter
      (isClosed_eq (coordinateProjection 3).continuous continuous_const)).isOpen_compl⟩

abbrev LiteralConeDomain := literalConeOpen

/-- The inverse-germ argument for the actual open inclusion.  This is the
same native derivative argument used for the original completed complement,
now applied to this newly constructed local domain. -/
theorem literalCone_inclusion_mfderiv_invertible (q : LiteralConeDomain) :
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : LiteralConeDomain → Model 4) q).IsInvertible := by
  classical
  let inc : LiteralConeDomain → Model 4 := Subtype.val
  let inv : Model 4 → LiteralConeDomain := fun p =>
    if hp : p ∈ literalConeOpen then ⟨p, hp⟩ else q
  have hv (p : LiteralConeDomain) : inv (inc p) = p := by
    have h : inv (inc p) = (⟨p.val, p.property⟩ : LiteralConeDomain) := dite_eq_left p.property
    exact h.trans (Subtype.ext rfl)
  have hg : inc ∘ inv =ᶠ[𝓝 q.val] id := by
    filter_upwards [literalConeOpen.isOpen.mem_nhds q.property] with p hp
    have h : inv p = (⟨p, hp⟩ : LiteralConeDomain) := dite_eq_left hp
    exact congrArg (fun z : LiteralConeDomain => z.val) h
  have hi : ContMDiffAt (𝓡 4) (𝓡 4) ∞ inv q.val := by
    apply (ContMDiffAt.subtypeVal_comp_iff literalConeOpen inv q.val).mp
    exact contMDiffAt_id.congr_of_eventuallyEq hg
  have hc : ContMDiff (𝓡 4) (𝓡 4) ∞ inc := contMDiff_subtype_val
  have he : inv ∘ inc = id := funext hv
  have hleft := mfderiv_comp q (hi.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))
  rw [he, mfderiv_id] at hleft
  have hright := mfderiv_comp q.val
    ((hc (inv q.val)).mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have hd := hg.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [hd, mfderiv_id] at hright
  rw [show inv q.val = q from hv q] at hright
  exact ContinuousLinearMap.IsInvertible.of_inverse hright.symm hleft.symm

/-- Only the genuine derivative of the actual open inclusion identifies the
local manifold tangent with the original coordinate vector. -/
def literalConeCoordinateDerivative (q : LiteralConeDomain) :
    TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.val).toContinuousLinearMap.comp
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : LiteralConeDomain → Model 4) q)

theorem literalConeCoordinateDerivative_injective (q : LiteralConeDomain) :
    Function.Injective (literalConeCoordinateDerivative q) := by
  intro u v h
  apply (literalCone_inclusion_mfderiv_invertible q).injective
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.val).injective
  exact h

def literalConeLocalTensor (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (q : LiteralConeDomain) :
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
  finiteDimensionalBilinearPullback (literalConeTensorCLM nu b a q.val)
    (literalConeCoordinateDerivative q)

theorem literalConeLocalTensor_apply (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (q : LiteralConeDomain)
    (u v : TangentSpace (𝓡 4) q) :
    literalConeLocalTensor nu b a q u v =
      coneTensor nu b a q.val (literalConeCoordinateDerivative q u)
        (literalConeCoordinateDerivative q v) :=
  literalConeTensorCLM_apply nu b a q.val _ _

theorem literalConeLocalTensor_symmetric (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (q : LiteralConeDomain)
    (u v : TangentSpace (𝓡 4) q) :
    literalConeLocalTensor nu b a q u v = literalConeLocalTensor nu b a q v u :=
  literalConeTensorCLM_symmetric nu b a q.val _ _

theorem literalConeLocalTensor_positive (nu : ℕ) (hnu : 0 < nu)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (q : LiteralConeDomain)
    (u : TangentSpace (𝓡 4) q) (hu : u ≠ 0) :
    0 < literalConeLocalTensor nu b a q u u := by
  apply literalConeTensorCLM_positive nu hnu b a q.val _ q.property
  intro hzero
  apply hu
  apply literalConeCoordinateDerivative_injective q
  simpa only [map_zero] using hzero

/-- Smoothness on the genuine local tangent bundle is obtained from the
actual tangent map of the inclusion and the literal coordinate calculation. -/
theorem literalConeLocalTensor_quadratic_contMDiff (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 4) LiteralConeDomain =>
        literalConeLocalTensor nu b a q.proj q.2 q.2) := by
  have hinc : ContMDiff (𝓡 4) (𝓡 4) ∞
      (Subtype.val : LiteralConeDomain → Model 4) := contMDiff_subtype_val
  have hx : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun q : TangentBundle (𝓡 4) LiteralConeDomain => q.proj.val) :=
    hinc.comp (contMDiff_proj _)
  have hv : ContMDiff (𝓡 4).tangent 𝓘(ℝ, Model 4) ∞
      (fun q : TangentBundle (𝓡 4) LiteralConeDomain => literalConeCoordinateDerivative q.proj q.2) :=
    (contMDiff_snd_tangentBundle_modelSpace (Model 4) (𝓡 4) (n := ∞)).comp
      (hinc.contMDiff_tangentMap (by simp))
  have hp := hx.prodMk_space hv
  have h : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 4) LiteralConeDomain =>
        coneTensor nu b a q.proj.val (literalConeCoordinateDerivative q.proj q.2)
          (literalConeCoordinateDerivative q.proj q.2)) := by
    intro q
    exact (literal_cone_quadratic_contDiffAt nu b a ha q.proj.val
      (literalConeCoordinateDerivative q.proj q.2) q.proj.property).contMDiffAt.comp q (hp q)
  simpa only [literalConeLocalTensor_apply] using h

theorem literalConeLocalTensor_polarization (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (q : LiteralConeDomain)
    (u v : TangentSpace (𝓡 4) q) :
    literalConeLocalTensor nu b a q u v =
      (literalConeLocalTensor nu b a q (u + v) (u + v) -
        literalConeLocalTensor nu b a q u u - literalConeLocalTensor nu b a q v v) / 2 := by
  simp only [map_add, add_apply]
  rw [literalConeLocalTensor_symmetric nu b a q v u]
  ring

/-- Every actual original chart coefficient of the local metric is smooth. -/
theorem literalConeLocalTensor_coefficients_smooth (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (q : LiteralConeDomain) (i j : Fin 4) :
    ContDiffOn ℝ ∞
      (fun x : Model 4 => literalConeLocalTensor nu b a ((extChartAt (𝓡 4) q).symm x)
        (chartFrame q x i) (chartFrame q x j))
      (extChartAt (𝓡 4) q).target := by
  have hc (w : Model 4) : ContDiffOn ℝ ∞
      (fun x : Model 4 => literalConeLocalTensor nu b a ((extChartAt (𝓡 4) q).symm x)
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) q).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) q).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)))
      (extChartAt (𝓡 4) q).target :=
    ((literalConeLocalTensor_quadratic_contMDiff nu b a ha).comp_contMDiffOn
      (BoundaryConeMetric.chartPushVector_contMDiffOn q w)).contDiffOn
  have h := (((hc (EuclideanSpace.basisFun (Fin 4) ℝ i +
    EuclideanSpace.basisFun (Fin 4) ℝ j)).sub
    (hc (EuclideanSpace.basisFun (Fin 4) ℝ i))).sub
    (hc (EuclideanSpace.basisFun (Fin 4) ℝ j))).div_const 2
  apply h.congr
  intro x _
  simpa only [chartFrame, map_add, add_apply] using
    (literalConeLocalTensor_polarization nu b a _ (chartFrame q x i) (chartFrame q x j))

/-- A constructed original SmoothMetric on the actual punctured coordinate
model. The datum is local and cannot replace the required global MetricData. -/
def literalConeLocalMetric (nu : ℕ) (hnu : 0 < nu)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :
    SmoothMetric (n := 4) LiteralConeDomain where
  tensor := literalConeLocalTensor nu b a
  symmetric := literalConeLocalTensor_symmetric nu b a
  positive := literalConeLocalTensor_positive nu hnu b a
  coefficients_smooth := literalConeLocalTensor_coefficients_smooth nu b a ha

theorem literalConeLocalMetric_tensor_apply (nu : ℕ) (hnu : 0 < nu)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (q : LiteralConeDomain) (u v : TangentSpace (𝓡 4) q) :
    (literalConeLocalMetric nu hnu b a ha).tensor q u v =
      coneTensor nu b a q.val (literalConeCoordinateDerivative q u)
        (literalConeCoordinateDerivative q v) :=
  literalConeLocalTensor_apply nu b a q u v

end KnotHolonomy.ContractRevision20261025.NativeLiteralConeLocalMetric

end -- close original EOF noncomputable section

end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeLiteralConeLocalMetric -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeGivenGeometryBackgroundMetric -/
section

/-!
An actual smooth positive background metric on the same given completed
manifold, its surface and its complement.  It is built from genuine chart
derivatives and a smooth locally finite partition of unity.  A metric or
geometric compatibility certificate is not an input.

This supplies a genuine background SmoothMetric needed for a later joint
construction.  The cone and prescribed end conditions are not claimed for
this background metric; changing its name to MetricData would not supply
those obligations. No orientation form, bundle, boundary connection, cone
parameter, normal chart family or future reference connection is changed.
The source remains a candidate pending native qualification and adoption.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261025.NativeGivenGeometryBackgroundMetric
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261025.NativeLiteralConePositiveTensor

section Background
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The real derivative of the actual chart, followed by the canonical
normed-space tangent identification in its actual target. -/
def chartCoordinateDerivative (a p : M) : TangentSpace (𝓡 n) p →L[ℝ] Model n :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 n) a p)).toContinuousLinearMap.comp
    (mfderiv (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) a) p)

theorem chartCoordinateDerivative_injective (a p : M)
    (hp : p ∈ (extChartAt (𝓡 n) a).source) :
    Function.Injective (chartCoordinateDerivative (n := n) a p) := by
  intro u v h
  apply (isInvertible_mfderiv_extChartAt (I := 𝓡 n) hp).injective
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 n) a p)).injective
  exact h

/-- Each coordinate pairing is a genuine bilinear tensor.  Outside its chart
source it is only a total auxiliary function and receives zero local weight. -/
def chartCoordinateTensor (a p : M) :
    TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ :=
  finiteDimensionalBilinearPullback (innerSL ℝ (E := Model n)) (chartCoordinateDerivative a p)

theorem chartCoordinateTensor_apply (a p : M) (u v : TangentSpace (𝓡 n) p) :
    chartCoordinateTensor a p u v =
      inner ℝ (chartCoordinateDerivative a p u) (chartCoordinateDerivative a p v) := rfl

/-- Actual chart velocity is smooth wherever that original chart is defined. -/
theorem chartCoordinateVelocity_contMDiffAt (a : M)
    (q : TangentBundle (𝓡 n) M) (hq : q.proj ∈ (extChartAt (𝓡 n) a).source) :
    ContMDiffAt (𝓡 n).tangent 𝓘(ℝ, Model n) ∞
      (fun v : TangentBundle (𝓡 n) M => chartCoordinateDerivative a v.proj v.2) q := by
  let U := (extChartAt (𝓡 n) a).source
  let f := extChartAt (𝓡 n) a
  have hU : IsOpen U := isOpen_extChartAt_source a
  have hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, Model n) ∞ f U := by
    simpa only [f, U, extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := a))
  have hproj : ContMDiff (𝓡 n).tangent (𝓡 n) ∞
      (fun v : TangentBundle (𝓡 n) M => v.proj) := contMDiff_proj _
  have hTU : IsOpen {v : TangentBundle (𝓡 n) M | v.proj ∈ U} :=
    hU.preimage hproj.continuous
  have hT : ContMDiffAt (𝓡 n).tangent (𝓘(ℝ, Model n)).tangent ∞
      (tangentMap (𝓡 n) 𝓘(ℝ, Model n) f) q := by
    have hTW := ((hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn)
      q hq).contMDiffAt (hTU.mem_nhds hq)
    apply hTW.congr_of_eventuallyEq
    filter_upwards [hTU.mem_nhds hq] with v hv
    have hfv : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Model n) f v.proj :=
      ((hf v.proj hv).mdifferentiableWithinAt (by simp)).mdifferentiableAt (hU.mem_nhds hv)
    exact (tangentMapWithin_eq_tangentMap (I := 𝓡 n) (I' := 𝓘(ℝ, Model n))
      (f := f) (s := U) (p := v) (hU.uniqueMDiffOn v.proj hv) hfv).symm
  exact (contMDiff_snd_tangentBundle_modelSpace (Model n) 𝓘(ℝ, Model n) (n := ∞)).contMDiffAt.comp q hT

variable (rho : SmoothPartitionOfUnity M (𝓡 n) M univ)

/-- The actual locally finite weighted sum of coordinate tensors. -/
def partitionMetricTensor (p : M) :
    TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ :=
  ∑ᶠ a : M, rho a p • chartCoordinateTensor a p

theorem weighted_tensor_hasFiniteSupport (p : M) :
    HasFiniteSupport (fun a : M => rho a p • chartCoordinateTensor (n := n) a p) := by
  apply (rho.locallyFinite.point_finite p).subset
  intro a ha
  change rho a p • chartCoordinateTensor (n := n) a p ≠ 0 at ha
  change rho a p ≠ 0
  intro hzero
  apply ha
  ext u v
  simp only [ContinuousLinearMap.smul_apply, hzero, ContinuousLinearMap.zero_apply,
    zero_smul]

theorem weighted_scalar_hasFiniteSupport (p : M) (g : M → ℝ) :
    HasFiniteSupport (fun a : M => rho a p * g a) := by
  apply (rho.locallyFinite.point_finite p).subset
  intro a ha
  exact left_ne_zero_of_mul ha

theorem partitionMetricTensor_apply (p : M) (u v : TangentSpace (𝓡 n) p) :
    partitionMetricTensor rho p u v =
      ∑ᶠ a : M, rho a p *
        inner ℝ (chartCoordinateDerivative a p u) (chartCoordinateDerivative a p v) := by
  letI : AddCommMonoid (TangentSpace (𝓡 n) p →L[ℝ]
      TangentSpace (𝓡 n) p →L[ℝ] ℝ) := ContinuousLinearMap.addCommMonoid
  let L : (TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun T => T u v
      map_add' := by intro T U; simp only [add_apply]
      map_smul' := by intro c T; simp only [smul_apply, RingHom.id_apply] }
  let f : M → TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ :=
    fun a => rho a p • chartCoordinateTensor (n := n) a p
  have hf : HasFiniteSupport f := weighted_tensor_hasFiniteSupport rho p
  have h : L (∑ᶠ a : M, f a) = ∑ᶠ a : M, L (f a) :=
    L.toAddMonoidHom.map_finsum hf
  change L (∑ᶠ a : M, f a) = _
  rw [h]
  apply finsum_congr
  intro a
  change (rho a p • chartCoordinateTensor a p) u v = _
  simp only [smul_apply, smul_eq_mul, chartCoordinateTensor_apply]

theorem partitionMetricTensor_symmetric (p : M) (u v : TangentSpace (𝓡 n) p) :
    partitionMetricTensor rho p u v = partitionMetricTensor rho p v u := by
  rw [partitionMetricTensor_apply, partitionMetricTensor_apply]
  apply finsum_congr
  intro a
  rw [real_inner_comm]

variable (hrho : rho.IsSubordinate (fun a : M => (extChartAt (𝓡 n) a).source))

include hrho in
theorem partitionMetricTensor_positive (p : M) (u : TangentSpace (𝓡 n) p) (hu : u ≠ 0) :
    0 < partitionMetricTensor rho p u u := by
  rw [partitionMetricTensor_apply]
  apply finsum_pos
  · intro a
    exact mul_nonneg (rho.nonneg a p) real_inner_self_nonneg
  · obtain ⟨a, ha⟩ := rho.exists_pos_of_mem (mem_univ p)
    have hp : p ∈ (extChartAt (𝓡 n) a).source :=
      hrho a (subset_closure (mem_support.mpr ha.ne'))
    have hv : chartCoordinateDerivative a p u ≠ 0 := by
      intro hzero
      apply hu
      apply chartCoordinateDerivative_injective a p hp
      simpa only [map_zero] using hzero
    exact ⟨a, mul_pos ha (real_inner_self_pos.mpr hv)⟩
  · exact weighted_scalar_hasFiniteSupport rho p _

include hrho in
/-- Smoothness of the actual scalar quadratic form follows from local
finiteness and the actual chart-derivative computation on each support. -/
theorem partitionMetricTensor_quadratic_contMDiff :
    ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 n) M => partitionMetricTensor rho q.proj q.2 q.2) := by
  have hproj : ContMDiff (𝓡 n).tangent (𝓡 n) ∞
      (fun q : TangentBundle (𝓡 n) M => q.proj) := contMDiff_proj _
  have hterm (a : M) : ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 n) M => rho a q.proj *
        inner ℝ (chartCoordinateDerivative a q.proj q.2) (chartCoordinateDerivative a q.proj q.2)) := by
    intro q
    by_cases hq : q.proj ∈ tsupport (rho a)
    · have hv := chartCoordinateVelocity_contMDiffAt a q (hrho a hq)
      have hi := (contDiff_inner (𝕜 := ℝ) (E := Model n)).contMDiff.contMDiffAt.comp q
        (hv.prodMk_space hv)
      exact ((rho a).contMDiff.comp hproj).contMDiffAt.mul hi
    · have hzero : (fun v : TangentBundle (𝓡 n) M => rho a v.proj) =ᶠ[𝓝 q] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hq).comp_tendsto (hproj.continuous.tendsto q)
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero] with v hv
      simp only [hv, zero_mul, Pi.zero_apply]
  have hfin : LocallyFinite (fun a : M => support (fun q : TangentBundle (𝓡 n) M =>
      rho a q.proj * inner ℝ (chartCoordinateDerivative a q.proj q.2)
        (chartCoordinateDerivative a q.proj q.2))) :=
    (rho.locallyFinite.preimage_continuous hproj.continuous).subset (by
      intro a q hq
      exact left_ne_zero_of_mul hq)
  have h := contMDiff_finsum hterm hfin
  simpa only [partitionMetricTensor_apply] using h

theorem partitionMetricTensor_polarization (p : M) (u v : TangentSpace (𝓡 n) p) :
    partitionMetricTensor rho p u v =
      (partitionMetricTensor rho p (u + v) (u + v) -
        partitionMetricTensor rho p u u - partitionMetricTensor rho p v v) / 2 := by
  simp only [map_add, add_apply]
  rw [partitionMetricTensor_symmetric rho p v u]
  ring

include hrho in
theorem partitionMetricTensor_coefficients_smooth (a : M) (i j : Fin n) :
    ContDiffOn ℝ ∞
      (fun x : Model n => partitionMetricTensor rho ((extChartAt (𝓡 n) a).symm x)
        (chartFrame a x i) (chartFrame a x j)) (extChartAt (𝓡 n) a).target := by
  have hc (w : Model n) : ContDiffOn ℝ ∞
      (fun x : Model n => partitionMetricTensor rho ((extChartAt (𝓡 n) a).symm x)
        (mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
        (mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)))
      (extChartAt (𝓡 n) a).target :=
    ((partitionMetricTensor_quadratic_contMDiff rho hrho).comp_contMDiffOn
      (BoundaryConeMetric.chartPushVector_contMDiffOn a w)).contDiffOn
  have h := (((hc (EuclideanSpace.basisFun (Fin n) ℝ i +
    EuclideanSpace.basisFun (Fin n) ℝ j)).sub
    (hc (EuclideanSpace.basisFun (Fin n) ℝ i))).sub
    (hc (EuclideanSpace.basisFun (Fin n) ℝ j))).div_const 2
  apply h.congr
  intro x _
  simpa only [chartFrame, map_add, add_apply] using
    (partitionMetricTensor_polarization rho _ (chartFrame a x i) (chartFrame a x j))

/-- A complete SmoothMetric from this actual subordinate smooth partition. -/
def partitionSmoothMetric : SmoothMetric (n := n) M where
  tensor := partitionMetricTensor rho
  symmetric := partitionMetricTensor_symmetric rho
  positive := partitionMetricTensor_positive rho hrho
  coefficients_smooth := partitionMetricTensor_coefficients_smooth rho hrho

variable [T2Space M] [SigmaCompactSpace M]

/-- The partition and metric are constructed, with no input metric certificate. -/
theorem exists_background_smoothMetric : Nonempty (SmoothMetric (n := n) M) := by
  obtain ⟨rho, hrho⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ
    (fun a : M => (extChartAt (𝓡 n) a).source) (fun a => isOpen_extChartAt_source a)
    (show (univ : Set M) ⊆ ⋃ a : M, (extChartAt (𝓡 n) a).source from by
      intro p _
      exact mem_iUnion_of_mem p (mem_extChartAt_source p))
  exact ⟨partitionSmoothMetric rho hrho⟩

end Background

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable {K : Representative} {d : ImmersedDisk K}

/-- Background metric on the same original completed ambient manifold. -/
def givenAmbientBackgroundMetric (G : Completion.Geometry d) :
    letI := G.ambientCharts
    SmoothMetric (n := 4) (Completion.Ambient d) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Completion.Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient d)
  exact Classical.choice (exists_background_smoothMetric (n := 4) (M := Completion.Ambient d))

/-- Background metric on the same original completed surface. -/
def givenSurfaceBackgroundMetric (G : Completion.Geometry d) :
    letI := G.surfaceCharts
    SmoothMetric (n := 2) (Completion.Surface d) := by
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : LocallyCompactSpace (Completion.Surface d) :=
    ChartedSpace.locallyCompactSpace (Model 2) (Completion.Surface d)
  exact Classical.choice (exists_background_smoothMetric (n := 2) (M := Completion.Surface d))

/-- A complete background metric on the actual complement carrier required
by MetricData.metric. ConeNormalForm and ProductEndNormalForm are still open. -/
def givenComplementBackgroundMetric (G : Completion.Geometry d) : ASDGeometry.Metric G := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (ASDGeometry.Complement G) :=
    ChartedSpace.locallyCompactSpace (Model 4) (ASDGeometry.Complement G)
  exact Classical.choice (exists_background_smoothMetric (n := 4) (M := ASDGeometry.Complement G))

end KnotHolonomy.ContractRevision20261025.NativeGivenGeometryBackgroundMetric

end -- close original EOF noncomputable section

end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeGivenGeometryBackgroundMetric -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeRestrictedNormalReduction -/
section

/-!
Restrict the same Hermitian rank-one projection to a smaller genuine open
neighborhood of the actual surface. The full total-space smoothness field of
NormalReduction is proved, not replaced by pointwise coefficient assumptions.

This constructs a new reduction on the same original bundle. It does not modify
the Raw S, assert closure containment for its old neighborhood, or carry its
angular form/reference equation through shrinking. Those require the same
cutoff/angular/reference construction and remain separate obligations.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ContractRevision20261025.NativeRestrictedNormalReduction

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomGlobalRaw

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Restriction retains all original algebraic and full smooth bundle fields. -/
def restrictNormalReduction (E : ASDSectors.FramedSU2Bundle.{u} d G)
    (R : ASDReference.NormalReduction E)
    (V : TopologicalSpace.Opens (Completion.Ambient d))
    (hV : V ≤ R.neighborhood)
    (hSurface : range (Completion.surfaceMap d) ⊆ V) :
    ASDReference.NormalReduction E := by
  refine {
    neighborhood := V
    contains_surface := hSurface
    projection := fun q => R.projection (TopologicalSpace.Opens.inclusion hV q)
    idempotent := fun q => R.idempotent (TopologicalSpace.Opens.inclusion hV q)
    hermitian := fun q => R.hermitian (TopologicalSpace.Opens.inclusion hV q)
    rank_one := fun q => R.rank_one (TopologicalSpace.Opens.inclusion hV q)
    smooth := ?_
  }
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle ASDSectors.SU2Model E.AmbientFiber := E.bundle.fiberBundle
  let incV : C(V, Completion.Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
  let incR : C(R.neighborhood, Completion.Ambient d) := ⟨Subtype.val, continuous_subtype_val⟩
  let EV := (incV : V → Completion.Ambient d) *ᵖ E.AmbientFiber
  let ER := (incR : R.neighborhood → Completion.Ambient d) *ᵖ E.AmbientFiber
  letI := FiberBundle.pullback (F := ASDSectors.SU2Model) (E := E.AmbientFiber) incV
  letI := FiberBundle.chartedSpace (B := V) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := EV)
  letI := FiberBundle.pullback (F := ASDSectors.SU2Model) (E := E.AmbientFiber) incR
  letI := FiberBundle.chartedSpace (B := R.neighborhood) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := ER)
  let j : V → R.neighborhood := TopologicalSpace.Opens.inclusion hV
  have hj : ContMDiff (𝓡 4) (𝓡 4) ∞ j := contMDiff_inclusion hV
  let J : TotalSpace ASDSectors.SU2Model EV → TotalSpace ASDSectors.SU2Model ER :=
    fun z => ⟨j z.proj, z.snd⟩
  have hJ : ContMDiff ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ J := by
    intro z
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨hj.contMDiffAt.comp z (Bundle.contMDiffAt_proj EV), ?_⟩
    have hi : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model))
        ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
        (id : TotalSpace ASDSectors.SU2Model EV → TotalSpace ASDSectors.SU2Model EV) z :=
      contMDiffAt_id
    exact (Bundle.contMDiffAt_totalSpace.mp hi).2
  have hOld : ContMDiff ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model))
      ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
      (fun z : TotalSpace ASDSectors.SU2Model EV =>
        (⟨j z.proj, R.projection (j z.proj) z.snd⟩ : TotalSpace ASDSectors.SU2Model ER)) :=
    R.smooth.comp hJ
  change ContMDiff ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model))
    ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞
    (fun z : TotalSpace ASDSectors.SU2Model EV =>
      (⟨z.proj, R.projection (j z.proj) z.snd⟩ : TotalSpace ASDSectors.SU2Model EV))
  intro z
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨Bundle.contMDiffAt_proj EV, ?_⟩
  exact (Bundle.contMDiffAt_totalSpace.mp (hOld z)).2

theorem restrictNormalReduction_projection (E : ASDSectors.FramedSU2Bundle.{u} d G)
    (R : ASDReference.NormalReduction E)
    (V : TopologicalSpace.Opens (Completion.Ambient d))
    (hV : V ≤ R.neighborhood) (hSurface : range (Completion.surfaceMap d) ⊆ V)
    (q : V) :
    (restrictNormalReduction E R V hV hSurface).projection q =
      R.projection (TopologicalSpace.Opens.inclusion hV q) := rfl

/-- A smaller actual reduction exists with closure inside the old neighborhood.
The projector is literally the old one at each retained point. -/
theorem exists_shrunk_normal_reduction (E : ASDSectors.FramedSU2Bundle.{u} d G)
    (R : ASDReference.NormalReduction E) :
    ∃ R' : ASDReference.NormalReduction E,
      closure (R'.neighborhood : Set (Completion.Ambient d)) ⊆ R.neighborhood ∧
      ∀ q : R'.neighborhood, ∃ hq : q.val ∈ R.neighborhood,
        R'.projection q = R.projection ⟨q.val,hq⟩ := by
  obtain ⟨V,hSurface,hClosure⟩ :=
    exists_open_surface_neighborhood_closure_subset G R.neighborhood R.contains_surface
  have hV : V ≤ R.neighborhood := fun _ h => hClosure (subset_closure h)
  refine ⟨restrictNormalReduction E R V hV hSurface, hClosure, ?_⟩
  intro q
  exact ⟨hV q.property, rfl⟩

variable {nu : ℕ} {omega : ℝ}

/-- The new reduction's closure lies in the original chart union. This is not
the closed-neighborhood condition for the unchanged Raw's old reduction. -/
theorem exists_shrunk_normal_reduction_in_original_charts
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) :
    ∃ R' : ASDReference.NormalReduction S.bundle,
      closure (R'.neighborhood : Set (Completion.Ambient d)) ⊆
        (S.normalReduction.neighborhood : Set (Completion.Ambient d)) ∩ normalChartRegion S ∧
      ∀ q : R'.neighborhood, ∃ hq : q.val ∈ S.normalReduction.neighborhood,
        R'.projection q = S.normalReduction.projection ⟨q.val,hq⟩ := by
  obtain ⟨R',hClosure,hProjection⟩ := exists_shrunk_normal_reduction S.bundle S.normalReduction
  refine ⟨R', ?_, hProjection⟩
  intro q hq
  have hR := hClosure hq
  exact ⟨hR, normalReduction_subset_normalChartRegion S hS hR⟩

end KnotHolonomy.ContractRevision20261025.NativeRestrictedNormalReduction

end -- close original EOF noncomputable section

end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeRestrictedNormalReduction -/
