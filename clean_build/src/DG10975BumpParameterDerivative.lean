import DG10975Joint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10975
open DG09965
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Actual finite coefficient-weighted parameter map. Each parameter is
an independent native coordinate translation, not a hypothetical derivative. -/
def parameterLinear (b:ι→ℝ) : (ι→E)→L[ℝ]E :=
  ∑i, (b i) • ContinuousLinearMap.proj i
/-- The finite bump translation in a fixed target coordinate chart. -/
def bumpTranslation (f:E) (b:ι→ℝ) (v:ι→E) : E :=
  f + ∑i,b i • v i
omit [DecidableEq ι] in
lemma parameterLinear_apply (b:ι→ℝ) (v:ι→E) :
    parameterLinear b v = ∑i,b i • v i := by
  simp [parameterLinear]
omit [DecidableEq ι] in
theorem bumpTranslation_parameter_derivative (f:E) (b:ι→ℝ) (v:ι→E) :
    HasFDerivAt (bumpTranslation f b) (parameterLinear b) v := by
  have he : bumpTranslation f b = fun w=> f + parameterLinear b w := by
    funext w
    simp only [bumpTranslation,parameterLinear_apply]
  rw [he]
  exact ((parameterLinear b).hasFDerivAt (x:=v)).const_add f
/-- A nonzero bump coefficient gives an explicit right inverse of the
actual parameter derivative. In particular the normal derivative is onto. -/
theorem bumpParameter_onto (b:ι→ℝ) (j:ι) (hj:b j≠0) :
    Function.Surjective (parameterLinear (E:=E) b) := by
  intro w
  refine ⟨Pi.single j ((b j)⁻¹ • w),?_⟩
  rw [parameterLinear_apply, Finset.sum_eq_single j]
  · simp [smul_smul,hj]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp
/-- Core of a genuine unit bump: choose only this local translation.
No condition is imposed on any other patch coefficient. -/
theorem unit_bump_rightInverse (b:ι→ℝ) (j:ι) (hj:b j=1) (w:E) :
    parameterLinear b (Pi.single j w)=w := by
  rw [parameterLinear_apply,Finset.sum_eq_single j]
  · simp [hj]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10975
