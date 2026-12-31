import KnotHolonomy.Dots.Development.GaugeGeometry.PointwiseCalculus
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldNativeGauge

/-!
# The actual native connection's point-local coordinate curvature action

The derivative is an evaluation of the already constructed native connection
on the canonical vector-space tangent. Its matrix commutator is identified
with the existing matrixFormCurvature under genuine C¹/C² point regularity.
Only constant coordinate directions occur here; general manifold vector fields
require the Lie-bracket correction and are not silently substituted for them.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology
open Manifold Function Filter
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Point-local regularity of an actual su2 function follows from its fixed
matrix inclusion via the proved bounded left inverse. -/
theorem su2_contDiffAt_of_inclusion {σ : E → su2} {p : E} {n : WithTop ℕ∞}
    (hσ : ContDiffAt ℝ n (fun q => (σ q : Matrix2)) p) : ContDiffAt ℝ n σ p := by
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    SU2Coordinates.inclusion_injective
  have h := P.contDiff.contDiffAt.comp p hσ
  convert h using 1
  funext q
  exact (hP (σ q)).symm

/-- Evaluate the actual native connection associated with an existing
coordinate form, using the explicit canonical tangent conversion. -/
def coordinateNativeDerivative (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ p u, A p u ∈ su2) (σ : E → su2) (p u : E) : su2 :=
  nativeAdjointConnection 𝓘(ℝ, E)
    (fun q => (A q).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toContinuousLinearMap)
    (fun q v => hA q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q) v)) σ p
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u)

/-- The actual native coordinate evaluation has exactly the original matrix
adjoint derivative, when the actual section is differentiable. -/
theorem coordinateNativeDerivative_matrix_apply (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ p u, A p u ∈ su2) (σ : E → su2) (p u : E)
    (hσ : DifferentiableAt ℝ σ p) :
    (coordinateNativeDerivative A hA σ p u : Matrix2) =
      adjointCovariantDerivative A (fun q => (σ q : Matrix2)) p u := by
  unfold coordinateNativeDerivative
  rw [nativeAdjointConnection_matrix_apply 𝓘(ℝ, E) _ _ σ p _ hσ.mdifferentiableAt,
    mvfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- A genuine local C¹ section gives the exact native/matrix identity as a
germ, so values outside a chart domain cannot affect the next derivative. -/
theorem coordinateNativeDerivative_matrix_eventuallyEq (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ p u, A p u ∈ su2) (σ : E → su2) {p : E}
    (hσ : ContDiffAt ℝ 1 σ p) (u : E) :
    (fun q => (coordinateNativeDerivative A hA σ q u : Matrix2)) =ᶠ[𝓝 p]
      (fun q => adjointCovariantDerivative A (fun r => (σ r : Matrix2)) q u) := by
  filter_upwards [hσ.eventually (by norm_num)] with q hq
  exact coordinateNativeDerivative_matrix_apply A hA σ q u (hq.differentiableAt (by norm_num))

/-- Genuine point-local regularity of the native coordinate derivative is
proved through the exact germ and bounded inclusion, not assumed on outputs. -/
theorem coordinateNativeDerivative_contDiffAt_one (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ p u, A p u ∈ su2) (σ : E → su2) {p : E}
    (hreg : ContDiffAt ℝ 1 A p) (hσ : ContDiffAt ℝ 2 σ p) (u : E) :
    ContDiffAt ℝ 1 (fun q => coordinateNativeDerivative A hA σ q u) p := by
  have hs := SU2Coordinates.inclusion.contDiff.contDiffAt.comp p hσ
  have hg := coordinateNativeDerivative_matrix_eventuallyEq A hA σ
    (hσ.of_le (by norm_num)) u
  apply su2_contDiffAt_of_inclusion
  exact (adjointCovariantDerivative_contDiffAt_one A _ hreg hs u).congr_of_eventuallyEq hg

/-- The actual native second-derivative commutator is exactly the adjoint
action of the existing curvature in constant coordinate directions. -/
theorem coordinateNativeDerivative_curvature_commutator (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ p u, A p u ∈ su2) (σ : E → su2) (p u w : E)
    (hreg : ContDiffAt ℝ 1 A p) (hσ : ContDiffAt ℝ 2 σ p) :
    (coordinateNativeDerivative A hA (fun q => coordinateNativeDerivative A hA σ q w) p u : Matrix2) -
      (coordinateNativeDerivative A hA (fun q => coordinateNativeDerivative A hA σ q u) p w : Matrix2) =
      matrixFormCurvature A p u w * (σ p : Matrix2) - (σ p : Matrix2) * matrixFormCurvature A p u w := by
  have hs : ContDiffAt ℝ 2 (fun q => (σ q : Matrix2)) p :=
    SU2Coordinates.inclusion.contDiff.contDiffAt.comp p hσ
  have hdu := (coordinateNativeDerivative_contDiffAt_one A hA σ hreg hσ u).differentiableAt (by norm_num)
  have hdw := (coordinateNativeDerivative_contDiffAt_one A hA σ hreg hσ w).differentiableAt (by norm_num)
  have hgu := coordinateNativeDerivative_matrix_eventuallyEq A hA σ (hσ.of_le (by norm_num)) u
  have hgw := coordinateNativeDerivative_matrix_eventuallyEq A hA σ (hσ.of_le (by norm_num)) w
  have hcong {f k : E → Matrix2} (h : f =ᶠ[𝓝 p] k) (v : E) :
      adjointCovariantDerivative A f p v = adjointCovariantDerivative A k p v := by
    unfold adjointCovariantDerivative
    rw [h.fderiv_eq, h.eq_of_nhds]
  rw [coordinateNativeDerivative_matrix_apply A hA _ p u hdw,
    coordinateNativeDerivative_matrix_apply A hA _ p w hdu, hcong hgw u, hcong hgu w]
  exact adjointCovariantDerivative_commutator_at A _ p u w (hreg.differentiableAt (by norm_num)) hs

/-- Zero actual coordinate curvature makes the genuine native coordinate
derivatives commute, with all local regularity obligations retained. -/
theorem coordinateNativeDerivative_commute_of_flat (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ p u, A p u ∈ su2) (σ : E → su2) (p u w : E)
    (hreg : ContDiffAt ℝ 1 A p) (hσ : ContDiffAt ℝ 2 σ p)
    (hflat : matrixFormCurvature A p u w = 0) :
    coordinateNativeDerivative A hA (fun q => coordinateNativeDerivative A hA σ q w) p u =
      coordinateNativeDerivative A hA (fun q => coordinateNativeDerivative A hA σ q u) p w := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  rw [coordinateNativeDerivative_curvature_commutator A hA σ p u w hreg hσ,
    hflat, zero_mul, mul_zero, sub_self]

end KnotHolonomy.Dots.Development.GaugeGeometry
