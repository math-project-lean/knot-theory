import KnotHolonomy.Dots.Development.GaugeGeometry.NativeRegularity
import KnotHolonomy.Dots.Development.GaugeGeometry.AdjointDerivative

/-!
# Genuine matrix calculus on the existing manifold tangent spaces

Smooth matrix multiplication and actual SU2 inversion use the fixed Elementwise
norm. On a boundaryless model the genuine manifold derivative is identified
with its preferred-chart Frechet derivative, allowing reuse of the established
coordinate product and su2 tangency theorems. No new manifold is constructed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Manifold Set
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Actual matrix multiplication is smooth for manifold-valued source points. -/
theorem matrix_contMDiff_mul {f h : M → Matrix2} {n : WithTop ℕ∞}
    (hf : ContMDiff I 𝓘(ℝ, Matrix2) n f) (hh : ContMDiff I 𝓘(ℝ, Matrix2) n h) :
    ContMDiff I 𝓘(ℝ, Matrix2) n (fun p => f p * h p) :=
  (matrix_contDiff_mul_coordinates contDiff_fst contDiff_snd).comp_contMDiff (hf.prodMk_space hh)

/-- Pointwise differentiability of actual matrix multiplication. -/
theorem matrix_mdifferentiableAt_mul {f h : M → Matrix2} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, Matrix2) f p)
    (hh : MDifferentiableAt I 𝓘(ℝ, Matrix2) h p) :
    MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => f q * h q) p := by
  have hm : DifferentiableAt ℝ (fun z : Matrix2 × Matrix2 => z.1 * z.2) (f p, h p) :=
    matrix_differentiableAt_mul differentiableAt_fst differentiableAt_snd
  exact hm.comp_mdifferentiableAt (f := fun q : M => (f q, h q)) (x := p) (hf.prodMk_space hh)

/-- Conjugate transpose is genuinely smooth in the unchanged matrix norm. -/
theorem matrix_conjTranspose_contDiff : ContDiff ℝ ∞ (fun A : Matrix2 => Aᴴ) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact Complex.conjCLE.contDiff.comp
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_id (E := Matrix2)) j)) i)

/-- The actual SU2 inverse is smooth as a matrix function on a manifold. -/
theorem su2Inverse_contMDiff (g : M → SU2)
    (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2))) :
    ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun p => (((g p)⁻¹ : SU2) : Matrix2)) :=
  matrix_conjTranspose_contDiff.comp_contMDiff hg

/-- Only actual pointwise differentiability is needed for SU2 inversion. -/
theorem su2Inverse_mdifferentiableAt (g : M → SU2) {p : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)) p) :
    MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => (((g q)⁻¹ : SU2) : Matrix2)) p :=
  (matrix_conjTranspose_contDiff.differentiable (by simp)).comp_mdifferentiableAt hg

section Boundaryless
variable [I.Boundaryless]

/-- Genuine manifold differentiability gives ordinary differentiability in
the actual preferred chart for a boundaryless model. -/
theorem differentiableAt_chart_of_mdifferentiableAt {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p) :
    DifferentiableAt ℝ (fun x => f ((extChartAt I p).symm x)) (extChartAt I p p) := by
  simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, Function.comp_def, id_eq, I.range_eq_univ, differentiableWithinAt_univ] using
    hf.differentiableWithinAt_writtenInExtChartAt

/-- The preferred-chart identity for the actual vector-valued derivative,
with all differentiability and boundaryless hypotheses retained. -/
theorem mvfderiv_eq_chart_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {p : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f p) :
    mvfderiv I f p =
      fderiv ℝ (fun x => f ((extChartAt I p).symm x)) (extChartAt I p p) := by
  simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, Function.comp_def, id_eq, I.range_eq_univ, fderivWithin_univ] using hf.mvfderiv

/-- Actual matrix product differentiation on the existing tangent space. -/
theorem matrix_mvfderiv_mul_apply {f h : M → Matrix2} {p : M} (u : TangentSpace I p)
    (hf : MDifferentiableAt I 𝓘(ℝ, Matrix2) f p)
    (hh : MDifferentiableAt I 𝓘(ℝ, Matrix2) h p) :
    mvfderiv I (fun q => f q * h q) p u =
      mvfderiv I f p u * h p + f p * mvfderiv I h p u := by
  rw [mvfderiv_eq_chart_fderiv I (matrix_mdifferentiableAt_mul I hf hh),
    mvfderiv_eq_chart_fderiv I hf, mvfderiv_eq_chart_fderiv I hh]
  have hc := matrix_fderiv_mul_apply (E := V) (u := u)
    (differentiableAt_chart_of_mdifferentiableAt I hf)
    (differentiableAt_chart_of_mdifferentiableAt I hh)
  simp only [extChartAt_to_inv] at hc
  convert hc using 1

/-- Actual right logarithmic gauge derivatives have su2 range on the
existing manifold, derived from the earlier coordinate tangency theorem. -/
theorem su2_mvfderiv_logDerivative_mem (g : M → SU2) {p : M} (u : TangentSpace I p)
    (hg : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)) p) :
    mvfderiv I (fun q => (g q : Matrix2)) p u * ((g p)⁻¹ : SU2) ∈ su2 := by
  rw [mvfderiv_eq_chart_fderiv I hg]
  have hc := su2_logDerivative_mem_coordinates (E := V)
    (fun x => g ((extChartAt I p).symm x)) (u := u)
    (differentiableAt_chart_of_mdifferentiableAt I hg)
  simp only [extChartAt_to_inv] at hc
  convert hc using 1

/-- The genuine inverse derivative follows from the actual SU2 group
identity and the proved manifold product rule. -/
theorem su2Inverse_mvfderiv_apply (g : M → SU2) {p : M} (u : TangentSpace I p)
    (hg : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun q => (g q : Matrix2)) p) :
    mvfderiv I (fun q => (((g q)⁻¹ : SU2) : Matrix2)) p u =
      -(((g p)⁻¹ : SU2) * mvfderiv I (fun q => (g q : Matrix2)) p u * ((g p)⁻¹ : SU2)) := by
  have hprod := matrix_mvfderiv_mul_apply I u hg (su2Inverse_mdifferentiableAt I g hg)
  have heq : (fun q => (g q : Matrix2) * ((g q)⁻¹ : SU2)) = fun _ => (1 : Matrix2) := by
    funext q
    change ((g q * (g q)⁻¹ : SU2) : Matrix2) = 1
    simp
  rw [heq, mvfderiv_const] at hprod
  have hi : (((g p)⁻¹ : SU2) : Matrix2) * (g p : Matrix2) = 1 := by
    change (((g p)⁻¹ * g p : SU2) : Matrix2) = 1
    simp
  have hm := congrArg (fun N : Matrix2 => (((g p)⁻¹ : SU2) : Matrix2) * N) hprod.symm
  have hz : (((g p)⁻¹ : SU2) : Matrix2) * mvfderiv I (fun q => (g q : Matrix2)) p u *
      ((g p)⁻¹ : SU2) + mvfderiv I (fun q => (((g q)⁻¹ : SU2) : Matrix2)) p u = 0 := by
    simpa only [mul_add, ← mul_assoc, hi, one_mul, map_zero, zero_apply, mul_zero] using hm
  exact eq_neg_of_add_eq_zero_right hz

end Boundaryless
end KnotHolonomy.Dots.Development.GaugeGeometry
