import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

noncomputable section
open Set Function MeasureTheory
open scoped Topology BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000

namespace Pro002V004.OriginalEndMeasuredNativeInverse

/-- A family of finite-dimensional linear maps is measurable on every
measurable input once its values on constant inputs are measurable. The
proof uses an actual finite orthonormal expansion, not pointwise norm data. -/
theorem measurable_linear_family_apply_of_constant_apply
    {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (R : A → E →L[ℝ] F)
    (hConstant : ∀ x : E, Measurable (fun q => R q x))
    (z : A → E) (hz : Measurable z) :
    Measurable (fun q => R q (z q)) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have hExpansion (q : A) : R q (z q) =
      ∑ i, inner ℝ (b i) (z q) • R q (b i) := by
    calc
      R q (z q) = R q (∑ i, (b.repr (z q) i) • b i) :=
        congrArg (R q) (b.sum_repr (z q)).symm
      _ = ∑ i, inner ℝ (b i) (z q) • R q (b i) := by
        simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply]
  have hSum : Measurable (fun q => ∑ i, inner ℝ (b i) (z q) • R q (b i)) := by
    apply Finset.measurable_sum
    intro i _
    exact ((continuous_inner (𝕜 := ℝ)).measurable2 measurable_const hz).smul
      (hConstant (b i))
  have hFunction : (fun q => R q (z q)) =
      (fun q => ∑ i, inner ℝ (b i) (z q) • R q (b i)) := funext hExpansion
  rw [hFunction]
  exact hSum

/-- For finite-dimensional Hilbert fibers the original isometric read is
measurable once the same inverse columns are measurable. The identity is
proved from the actual preserved inner product. -/
theorem measurable_isometric_read_from_the_same_inverse_columns
    {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (R : A → E ≃ₗᵢ[ℝ] F)
    (hInverse : ∀ y : F, Measurable (fun q => (R q).symm y))
    (z : A → E) (hz : Measurable z) :
    Measurable (fun q => R q (z q)) := by
  classical
  let b := stdOrthonormalBasis ℝ F
  have hInner (q : A) (i : Fin (Module.finrank ℝ F)) :
      inner ℝ (b i) (R q (z q)) = inner ℝ ((R q).symm (b i)) (z q) := by
    have h := (R q).inner_map_map ((R q).symm (b i)) (z q)
    simpa only [(R q).apply_symm_apply] using h
  have hExpansion (q : A) : R q (z q) =
      ∑ i, inner ℝ ((R q).symm (b i)) (z q) • b i := by
    simpa only [OrthonormalBasis.repr_apply_apply,hInner] using
      (b.sum_repr (R q (z q))).symm
  have hSum : Measurable (fun q =>
      ∑ i, inner ℝ ((R q).symm (b i)) (z q) • b i) := by
    apply Finset.measurable_sum
    intro i _
    exact ((continuous_inner (𝕜 := ℝ)).measurable2 (hInverse (b i)) hz).smul
      measurable_const
  have hFunction : (fun q => R q (z q)) =
      (fun q => ∑ i, inner ℝ ((R q).symm (b i)) (z q) • b i) := funext hExpansion
  rw [hFunction]
  exact hSum

end Pro002V004.OriginalEndMeasuredNativeInverse

end
