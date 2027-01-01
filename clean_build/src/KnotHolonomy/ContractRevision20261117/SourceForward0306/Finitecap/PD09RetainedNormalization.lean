import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD08
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09PositiveBallPoint

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open DG01 DG01.RationalCap
open KnotHolonomy.ContractRevision20261109 SourceCapSmallConePair
local notation "E4" => KnotHolonomy.Dots.SharedGeometry.E4

/-- The cap uses the literal normalized retained AD08 cocycle and its
original cube chain in the actual ambient punctured pair. -/
def retainedOriginalTopCap : (awQChains ambientFourPuncturedPair.right).homology 0 :=
  pointH0Class ambientFourPuncturedPair.right
    ((relativeAWChains ambientFourPuncturedPair 4 0
      (AD08.normalizedCochain AD08.retainedCocycle)).hom AD08.OriginalCube.chain)

theorem retained_original_top_cap_count :
    (rationalH0Count ambientFourPuncturedPair.right).hom retainedOriginalTopCap = ⟨1⟩ :=
  (top_cap_normalized_value ambientFourPuncturedPair 4
    (AD08.normalizedCochain AD08.retainedCocycle) AD08.OriginalCube.chain).trans
      AD08.actual_cube_value

/-- The scalar contraction on the actual original ambient vector space. -/
def originalE4Contraction : TopCat.Homotopy
    (constantEnd (TopCat.of E4) (0 : E4)) (𝟙 (TopCat.of E4)) where
  toFun z := (z.1 : ℝ) • z.2
  continuous_toFun := by fun_prop
  map_zero_left z := by simp [constantEnd]
  map_one_left z := by simp

/-- This is the same homotopy on the original ambient pair, by reduction. -/
def originalAmbientContraction : TopCat.Homotopy
    (constantEnd ambientFourPuncturedPair.right (0 : E4))
    (𝟙 ambientFourPuncturedPair.right) := originalE4Contraction

theorem retained_original_top_cap_positive_point :
    retainedOriginalTopCap = pointH0Class ambientFourPuncturedPair.right
      ((includePoint ambientFourPuncturedPair.right (0 : E4)).hom ⟨1⟩) := by
  let z := (relativeAWChains ambientFourPuncturedPair 4 0
      (AD08.normalizedCochain AD08.retainedCocycle)).hom AD08.OriginalCube.chain
  have h := contracted_actual_point ambientFourPuncturedPair.right (0 : E4) originalAmbientContraction z
  have value : (pointCount ambientFourPuncturedPair.right).hom z = ⟨1⟩ := by
    have hv := ConcreteCategory.congr_hom
      (pointCount_relative_top_cap ambientFourPuncturedPair 4
        (AD08.normalizedCochain AD08.retainedCocycle)) AD08.OriginalCube.chain
    exact hv.trans AD08.actual_cube_value
  change retainedOriginalTopCap = _ at h
  rw [value] at h
  exact h

/-- This records the actual class comparison used in the normalization:
the class is AD08's retained original one, with no new generator choice. -/
theorem retained_normalized_class_is_original :
    AD08.normalizedClass AD08.retainedCocycle =
      SourceOriginalCubeModelClass001.originalCubeModelClass :=
  AD08.actual_class_eq_original

#print axioms retained_original_top_cap_count
#print axioms retained_original_top_cap_positive_point
#print axioms retained_normalized_class_is_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
