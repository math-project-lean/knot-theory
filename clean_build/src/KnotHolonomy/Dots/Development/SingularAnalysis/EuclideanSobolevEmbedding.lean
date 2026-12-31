import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSobolevEstimate
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The actual H1(E4) to L4 embedding

The map is constructed by extending the genuine Schwartz-to-L4 realization along
the proved dense Schwartz H1 core. Its bound is derived from actual cutoffs and the
pinned GNS theorem, retaining the Fourier normalization 2 pi in every derivative.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory
open scoped SchwartzMap LineDeriv ENNReal NNReal

namespace KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local instance embeddingRealInner : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
local instance embeddingFourFact : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A defined finite sufficient constant, including the actual cutoff and 2 pi derivative normalization. -/
def embeddingConstant : ℝ := (gnsConstant : ℝ) * (8 * Real.pi + cutoffDerivativeConstant)

theorem embeddingConstant_nonneg : 0 ≤ embeddingConstant := by unfold embeddingConstant; positivity

/-- Exact conversion of a Schwartz Lp seminorm to its actual Lp realization norm. -/
theorem eLpNorm_schwartz_eq_ofReal (f : 𝓢(Base, F)) (p : ℝ≥0∞) :
    eLpNorm f p (volume : Measure Base) = ENNReal.ofReal ‖f.toLp p volume‖ := by
  rw [SchwartzMap.norm_toLp, ENNReal.ofReal_toReal (f.memLp p volume).eLpNorm_ne_top]

/-- Real norm version of the four-block bound for the actual Frechet derivative. -/
theorem norm_schwartz_fderiv_le_sum (f : 𝓢(Base, F)) :
    ‖(SchwartzMap.fderivCLM ℝ Base F f).toLp 2 volume‖ ≤
      ∑ j : Fin 4, ‖(∂_{EuclideanSpace.basisFun (Fin 4) ℝ j} f).toLp 2 volume‖ := by
  have h := eLpNorm_fderiv_le_sum f
  have hfinite : (∑ j : Fin 4,
      eLpNorm (fun x : Base => (∂_{EuclideanSpace.basisFun (Fin 4) ℝ j} f) x) 2 volume) ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro j hj
    exact (∂_{EuclideanSpace.basisFun (Fin 4) ℝ j} f).memLp 2 volume |>.eLpNorm_ne_top
  have ht := ENNReal.toReal_mono hfinite h
  rw [ENNReal.toReal_sum (fun j hj =>
    (∂_{EuclideanSpace.basisFun (Fin 4) ℝ j} f).memLp 2 volume |>.eLpNorm_ne_top)] at ht
  have hfun : (SchwartzMap.fderivCLM ℝ Base F f : Base → Base →L[ℝ] F) = fderiv ℝ f := rfl
  simpa only [SchwartzMap.norm_toLp, hfun] using ht

/-- The full Frechet derivative is controlled by the proved Bessel H1 blocks. -/
theorem norm_schwartz_fderiv_le_h1 (f : 𝓢(Base, F)) :
    ‖(SchwartzMap.fderivCLM ℝ Base F f).toLp 2 volume‖ ≤
      (8 * Real.pi) * ‖EuclideanSchwartzCore.lift f‖ := by
  calc
    _ ≤ ∑ j : Fin 4, ‖(∂_{EuclideanSpace.basisFun (Fin 4) ℝ j} f).toLp 2 volume‖ :=
      norm_schwartz_fderiv_le_sum f
    _ ≤ ∑ _j : Fin 4, (2 * Real.pi) * ‖EuclideanSchwartzCore.lift f‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← EuclideanSchwartzCore.derivative_lift]
      have h := EuclideanDerivatives.norm_derivative_apply_le
        (EuclideanSpace.basisFun (Fin 4) ℝ j) (EuclideanSchwartzCore.lift f)
      simpa only [OrthonormalBasis.norm_eq_one, mul_one] using h
    _ = _ := by simp; ring

/-- The actual Schwartz-to-L4 map has a bound in the Bessel norm. -/
theorem norm_schwartz_L4_le_h1 (f : 𝓢(Base, F)) :
    ‖f.toLp 4 volume‖ ≤ embeddingConstant * ‖EuclideanSchwartzCore.lift f‖ := by
  have hfD : MemLp (fderiv ℝ f) 2 (volume : Measure Base) :=
    (SchwartzMap.fderivCLM ℝ Base F f).memLp 2 volume
  have h := eLpNorm_critical_le (f.smooth 1)
  have hfin : gnsConstant *
      (eLpNorm (fderiv ℝ f) 2 volume + cutoffDerivativeConstant * eLpNorm f 2 volume) ≠ ∞ := by
    have h1 := hfD.eLpNorm_ne_top
    have h2 := (f.memLp 2 volume).eLpNorm_ne_top
    finiteness
  have ht := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_add hfD.eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (f.memLp 2 volume).eLpNorm_ne_top),
    ENNReal.toReal_mul, ENNReal.coe_toReal] at ht
  have ht' : ‖f.toLp 4 volume‖ ≤ (gnsConstant : ℝ) *
      (‖(SchwartzMap.fderivCLM ℝ Base F f).toLp 2 volume‖ +
        (cutoffDerivativeConstant : ℝ) * ‖f.toLp 2 volume‖) := by
    have hfun : (SchwartzMap.fderivCLM ℝ Base F f : Base → Base →L[ℝ] F) = fderiv ℝ f := rfl
    simpa only [SchwartzMap.norm_toLp, hfun] using ht
  have hv : ‖f.toLp 2 volume‖ ≤ ‖EuclideanSchwartzCore.lift f‖ := by
    rw [← EuclideanSchwartzCore.value_lift]
    exact EuclideanDerivatives.norm_value_apply_le _
  calc
    _ ≤ _ := ht'
    _ ≤ (gnsConstant : ℝ) * ((8 * Real.pi) * ‖EuclideanSchwartzCore.lift f‖ +
        cutoffDerivativeConstant * ‖EuclideanSchwartzCore.lift f‖) := by
      gcongr
      · exact norm_schwartz_fderiv_le_h1 f
    _ = _ := by unfold embeddingConstant; ring

/-- Constructed bounded embedding into actual L4 by density, not an existence certificate. -/
def embedding : EuclideanDerivatives.H1 Base F →L[ℂ] Lp F 4 (volume : Measure Base) :=
  (SchwartzMap.toLpCLM ℂ F 4 volume).toLinearMap.extendOfNorm
    EuclideanSchwartzCore.lift.toLinearMap

@[simp] theorem embedding_lift (f : 𝓢(Base, F)) :
    embedding (EuclideanSchwartzCore.lift f) = f.toLp 4 volume :=
  LinearMap.extendOfNorm_eq EuclideanSchwartzCore.lift_denseRange
    ⟨embeddingConstant, norm_schwartz_L4_le_h1⟩ f

theorem norm_embedding_apply_le (u : EuclideanDerivatives.H1 Base F) :
    ‖embedding u‖ ≤ embeddingConstant * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le EuclideanSchwartzCore.lift_denseRange embeddingConstant
    norm_schwartz_L4_le_h1 u

theorem norm_embedding_le : ‖embedding (F := F)‖ ≤ embeddingConstant :=
  LinearMap.opNorm_extendOfNorm_le EuclideanSchwartzCore.lift_denseRange
    embeddingConstant_nonneg norm_schwartz_L4_le_h1

/-- The L4 extension represents the original actual distribution, fixing its analytic meaning. -/
theorem embedding_toDistribution (u : EuclideanDerivatives.H1 Base F) :
    (embedding u : 𝓢'(Base, F)) = (u : 𝓢'(Base, F)) := by
  refine EuclideanSchwartzCore.lift_denseRange.induction_on u ?_ ?_
  · apply isClosed_eq
      ((Lp.toTemperedDistributionCLM F volume 4).continuous.comp embedding.continuous)
    have h := (Lp.toTemperedDistributionCLM F (volume : Measure Base) 2).continuous.comp
      (EuclideanDerivatives.value (E := Base) (F := F)).continuous
    simpa only [Function.comp_def, Lp.toTemperedDistributionCLM_apply,
      EuclideanDerivatives.value_toDistribution] using h
  · intro f
    rw [embedding_lift, EuclideanSchwartzCore.lift_toDistribution,
      Lp.toTemperedDistribution_toLp_eq]

end KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSobolev
