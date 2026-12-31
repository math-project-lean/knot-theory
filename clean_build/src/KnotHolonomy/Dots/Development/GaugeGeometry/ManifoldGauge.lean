import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldMatrixCalculus
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeConcrete
import KnotHolonomy.Dots.Development.RepresentationDeformation.AdjointRepresentation
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Actual global SU2 gauge transformation of the canonical tangent form

The gauge is literally a function into the existing SU2 group. The only form
family is the shared TangentMatrixForm. The transformed derivative is the actual
mvfderiv, with no prescribed logarithmic derivative input. Range and covariance
are proved under explicit boundaryless and differentiability assumptions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Bundle Manifold Function
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Actual SU2 gauge transformation on the one canonical tangent-form family.
The bounded matrix multiplications use finite dimensionality of Matrix2, not
an alternative matrix norm or an assumed bounded gauge derivative. -/
def manifoldGaugeTransform (A : TangentMatrixForm I (M := M)) (g : M → SU2) :
    TangentMatrixForm I (M := M) := fun p =>
  let R := (mulRightLinearMap (Fin 2) ℝ (((g p)⁻¹ : SU2) : Matrix2)).toContinuousLinearMap
  let L := (mulLeftLinearMap (Fin 2) ℝ (g p : Matrix2)).toContinuousLinearMap
  R.comp (L.comp (A p)) - R.comp (mvfderiv I (fun q => (g q : Matrix2)) p)

@[simp] theorem manifoldGaugeTransform_apply (A : TangentMatrixForm I (M := M))
    (g : M → SU2) (p : M) (u : TangentSpace I p) :
    manifoldGaugeTransform I A g p u =
      (g p : Matrix2) * A p u * ((g p)⁻¹ : SU2) -
        mvfderiv I (fun q => (g q : Matrix2)) p u * ((g p)⁻¹ : SU2) := rfl

/-- The identity SU2 gauge fixes the actual tangent form. -/
theorem manifoldGaugeTransform_one (A : TangentMatrixForm I (M := M)) :
    manifoldGaugeTransform I A (fun _ => 1) = A := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  simp [manifoldGaugeTransform_apply, mvfderiv_const]

section Boundaryless
variable [I.Boundaryless]

/-- The actual transformed form has su2 range. Logarithmic derivative
membership is derived from genuine manifold differentiability. -/
theorem manifoldGaugeTransform_mem_su2 (A : TangentMatrixForm I (M := M))
    (g : M → SU2) (p : M) (u : TangentSpace I p) (hA : A p u ∈ su2)
    (hg : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)) p) :
    manifoldGaugeTransform I A g p u ∈ su2 :=
  su2.sub_mem (su2_conjugation_mem (g p) hA) (su2_mvfderiv_logDerivative_mem I g u hg)

/-- The actual SU2 multiplication gives the correct left gauge action on
forms, with the product derivative proved rather than postulated. -/
theorem manifoldGaugeTransform_mul (A : TangentMatrixForm I (M := M))
    (g h : M → SU2)
    (hg : MDifferentiable I 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)))
    (hh : MDifferentiable I 𝓘(ℝ, Matrix2) (fun q => (h q : Matrix2))) :
    manifoldGaugeTransform I A (fun p => g p * h p) =
      manifoldGaugeTransform I (manifoldGaugeTransform I A h) g := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  have hc (X : Matrix2) : (h p : Matrix2) * (((h p)⁻¹ : SU2) * X) = X := by
    rw [← mul_assoc]
    have hi : (h p : Matrix2) * ((h p)⁻¹ : SU2) = 1 := by
      change ((h p * (h p)⁻¹ : SU2) : Matrix2) = 1
      simp
    rw [hi, one_mul]
  simp only [manifoldGaugeTransform_apply, Submonoid.coe_mul, mul_inv_rev,
    matrix_mvfderiv_mul_apply I u (hg p) (hh p), sub_mul, mul_sub, add_mul,
    mul_assoc, hc]
  noncomm_ring

/-- The actual inverse SU2 gauge undoes its action on coefficient forms. -/
theorem manifoldGaugeTransform_inverse (A : TangentMatrixForm I (M := M))
    (g : M → SU2)
    (hg : MDifferentiable I 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2))) :
    manifoldGaugeTransform I (manifoldGaugeTransform I A g) (fun p => (g p)⁻¹) = A := by
  have h := manifoldGaugeTransform_mul I A (fun p => (g p)⁻¹) g
    (fun p => su2Inverse_mdifferentiableAt I g (hg p)) hg
  simpa only [inv_mul_cancel, manifoldGaugeTransform_one] using h.symm

end Boundaryless

/-- Smooth actual coefficient evaluation is preserved by a genuine smooth
SU2 gauge on the existing tangent bundle. -/
theorem manifoldGaugeTransform_contMDiff [IsManifold I ∞ M]
    (A : TangentMatrixForm I (M := M)) (g : M → SU2)
    (hA : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2))
    (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2))) :
    ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => manifoldGaugeTransform I A g z.proj z.2) := by
  have hb : ContMDiff I.tangent I ∞ (fun z : TangentBundle I M => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace I)
  have hg' := hg.comp hb
  have hi := (su2Inverse_contMDiff I g hg).comp hb
  have hd := mvfderiv_evaluation_contMDiff I (fun p => (g p : Matrix2)) hg
  simp only [manifoldGaugeTransform_apply]
  convert (matrix_contMDiff_mul I.tangent (matrix_contMDiff_mul I.tangent hg' hA) hi).sub
    (matrix_contMDiff_mul I.tangent hd hi) using 1
  funext z
  rfl

/-- Pointwise manifold differentiability into actual su2 follows from that
of its fixed bounded matrix inclusion. -/
theorem su2_mdifferentiableAt_of_inclusion {σ : M → su2} {p : M}
    (hσ : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => (σ q : Matrix2)) p) :
    MDifferentiableAt I 𝓘(ℝ, su2) σ p := by
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    SU2Coordinates.inclusion_injective
  have h := P.differentiable.comp_mdifferentiableAt hσ
  convert h using 1
  funext q
  exact (hP (σ q)).symm

/-- Actual SU2 conjugation preserves pointwise differentiability of a su2
section, without demanding global smoothness of that section. -/
theorem adjointLinear_mdifferentiableAt (g : M → SU2) (σ : M → su2) {p : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)) p)
    (hσ : MDifferentiableAt I 𝓘(ℝ, su2) σ p) :
    MDifferentiableAt I 𝓘(ℝ, su2) (fun q => adjointLinear (g q) (σ q)) p := by
  apply su2_mdifferentiableAt_of_inclusion I
  have hs := SU2Coordinates.inclusion.differentiable.comp_mdifferentiableAt hσ
  exact matrix_mdifferentiableAt_mul I (matrix_mdifferentiableAt_mul I hg hs)
    (su2Inverse_mdifferentiableAt I g hg)

end KnotHolonomy.Dots.Development.GaugeGeometry
