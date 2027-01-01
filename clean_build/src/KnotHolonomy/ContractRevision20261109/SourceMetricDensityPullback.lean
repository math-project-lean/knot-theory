import KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram

/-! The exact finite-basis density law for the actual pullback of a positive
metric. No coordinate-transition or orientation condition is taken as an
input to this algebraic identity. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Matrix
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceMetricDensityPullback
open SourcePositiveMetricGram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def metricLinearPullback (L : E →L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ := (L.precomp ℝ).comp (A.comp L)

def metricBasisMatrix (b : Module.Basis ι ℝ E) (L : E →L[ℝ] E) : Matrix ι ι ℝ :=
  fun i j => b.repr (L (b j)) i

theorem metricBasisMatrix_expand (b : Module.Basis ι ℝ E) (L : E →L[ℝ] E) (j : ι) :
    (∑ i, metricBasisMatrix b L i j • b i)=L (b j) := b.sum_repr _

theorem metricGram_linearPullback (b : Module.Basis ι ℝ E) (L : E →L[ℝ] E)
    (A : E →L[ℝ] E →L[ℝ] ℝ) :
    metricGram b (metricLinearPullback L A)=
      (metricBasisMatrix b L)ᵀ * metricGram b A * metricBasisMatrix b L := by
  ext i j
  change A (L (b i)) (L (b j)) = _
  rw [← metricBasisMatrix_expand b L i, ← metricBasisMatrix_expand b L j]
  simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,
    ContinuousLinearMap.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    metricGram,Finset.sum_mul,Finset.mul_sum]
  congr 1
  ext k
  congr 1
  ext l
  ring

theorem metricGram_linearPullback_det (b : Module.Basis ι ℝ E) (L : E →L[ℝ] E)
    (A : E →L[ℝ] E →L[ℝ] ℝ) :
    (metricGram b (metricLinearPullback L A)).det=
      (metricBasisMatrix b L).det^2 * (metricGram b A).det := by
  rw [metricGram_linearPullback,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

theorem metricDensity_linearPullback (b : Module.Basis ι ℝ E) (L : E →L[ℝ] E)
    (A : E →L[ℝ] E →L[ℝ] ℝ) :
    metricDensity b (metricLinearPullback L A)=
      |(metricBasisMatrix b L).det| * metricDensity b A := by
  unfold metricDensity
  rw [metricGram_linearPullback_det,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

#print axioms metricDensity_linearPullback
end KnotHolonomy.ContractRevision20261109.SourceMetricDensityPullback
