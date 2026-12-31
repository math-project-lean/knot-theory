import KnotHolonomy.Dots.Development.GaugeGeometry.PointwiseCalculus

/-! Genuine point-local flatness from an actual full-SU2 parallel frame germ.
The existing coordinate curvature is used on an arbitrary real model space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- C1 coefficients and a C2 actual parallel frame germ force the literal
coordinate curvature to vanish; no extension outside the germ is assumed. -/
theorem matrixFormCurvature_zero_of_parallelFrame_germ
    (A : E → E →L[ℝ] Matrix2) (F : E → SU2) {x : E}
    (hA : DifferentiableAt ℝ A x)
    (hF : ContDiffAt ℝ 2 (fun y => (F y : Matrix2)) x)
    (hPDE : ∀ᶠ y in 𝓝 x, ∀ v : E,
      fderiv ℝ (fun z => (F z : Matrix2)) y v = -(A y v * (F y : Matrix2)))
    (u v : E) : matrixFormCurvature A x u v = 0 := by
  let f : E → Matrix2 := fun y => (F y : Matrix2)
  have hf : DifferentiableAt ℝ f x := hF.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hp : ∀ w : E, fderiv ℝ f x w = -(A x w * f x) := hPDE.self_of_nhds
  have hsecond (w z : E) :
      (fderiv ℝ (fderiv ℝ f) x w) z =
        -((fderiv ℝ A x w) z * f x + A x z * (-(A x w * f x))) := by
    have he : (fun y => fderiv ℝ f y z) =ᶠ[𝓝 x] (fun y => -(A y z * f y)) :=
      hPDE.mono (fun y hy => hy z)
    have hh := congrArg (fun L : E →L[ℝ] Matrix2 => L w) (he.fderiv_eq (𝕜 := ℝ))
    rw [form_coefficient_fderiv_apply (fderiv ℝ f) hdf] at hh
    rw [fderiv_fun_neg, neg_apply, matrix_fderiv_mul_apply (hA.clm_apply (differentiableAt_const z)) hf,
      form_coefficient_fderiv_apply A hA, hp] at hh
    exact hh
  have hs := (hF.isSymmSndFDerivAt (by norm_num)).eq u v
  rw [hsecond u v, hsecond v u] at hs
  have hm : matrixFormCurvature A x u v * f x = 0 := by
    change (((fderiv ℝ A x u) v - (fderiv ℝ A x v) u) +
      (A x u * A x v - A x v * A x u)) * f x = 0
    calc
      _ = -((fderiv ℝ A x v) u * f x + A x u * (-(A x v * f x))) -
        (-((fderiv ℝ A x u) v * f x + A x v * (-(A x u * f x)))) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hs.symm
  have hi : f x * (((F x)⁻¹ : SU2) : Matrix2) = 1 := by
    change ((F x * (F x)⁻¹ : SU2) : Matrix2) = 1
    simp
  have hc := congrArg (fun N : Matrix2 => N * (((F x)⁻¹ : SU2) : Matrix2)) hm
  simpa only [mul_assoc, hi, mul_one, zero_mul] using hc

end KnotHolonomy.Dots.Development.FlatCorrespondence
