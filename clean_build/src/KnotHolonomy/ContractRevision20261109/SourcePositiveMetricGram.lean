import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The positive determinant and density of a genuine positive bilinear
metric in an actual finite basis. No orientation is selected here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Matrix
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def metricGram (b : Module.Basis ι ℝ E) (A : E →L[ℝ] E →L[ℝ] ℝ) : Matrix ι ι ℝ :=
  fun i j => A (b i) (b j)

theorem metricGram_isHermitian (b : Module.Basis ι ℝ E) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, A u v=A v u) : (metricGram b A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,metricGram]
  exact hs (b j) (b i)

theorem metricGram_quadratic (b : Module.Basis ι ℝ E) (A : E →L[ℝ] E →L[ℝ] ℝ) (c : ι→ℝ) :
    c ⬝ᵥ (metricGram b A).mulVec c = A (∑ i,c i • b i) (∑ j,c j • b j) := by
  simp only [dotProduct,Matrix.mulVec,metricGram,map_sum,ContinuousLinearMap.sum_apply,
    map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  ext i
  congr 1
  ext j
  ring

theorem metricGram_posDef (b : Module.Basis ι ℝ E) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, A u v=A v u) (hp : ∀ u:E,u≠0→0<A u u) : (metricGram b A).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (metricGram_isHermitian b A hs)
  intro c hc
  have hv : (∑ i,c i • b i)≠0 := by
    intro he
    apply hc
    funext j
    have h := congrArg (fun w:E => b.repr w j) he
    simpa [Finsupp.single_apply] using h
  simpa only [star_trivial,metricGram_quadratic] using hp _ hv

theorem metricGram_det_pos (b : Module.Basis ι ℝ E) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, A u v=A v u) (hp : ∀ u:E,u≠0→0<A u u) : 0<(metricGram b A).det :=
  (metricGram_posDef b A hs hp).det_pos

def metricDensity (b : Module.Basis ι ℝ E) (A : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  Real.sqrt (metricGram b A).det

theorem metricDensity_pos (b : Module.Basis ι ℝ E) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, A u v=A v u) (hp : ∀ u:E,u≠0→0<A u u) : 0<metricDensity b A :=
  Real.sqrt_pos.2 (metricGram_det_pos b A hs hp)

theorem metricDensity_sq (b : Module.Basis ι ℝ E) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, A u v=A v u) (hp : ∀ u:E,u≠0→0<A u u) :
    (metricDensity b A)^2=(metricGram b A).det :=
  Real.sq_sqrt (le_of_lt (metricGram_det_pos b A hs hp))

#print axioms metricGram_det_pos
#print axioms metricDensity_pos
end KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
