import SC25ThreeSuspensionNull
import SC25ThreeSuspensionCubeEquality
import SC25OriginalFourNonTorsion

/-! The retained original three-cube is nonzero after the original
integer-to-rational coefficient map. Its genuine suspension is minus the retained
literal four-cube, whose primitive calibration is already part of PD04. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

theorem originalThree_suspension_cycle :
    ((integralRelativeChains ({0}ᶜ : Set (PD04.V 4))).iCycles 4).hom (-originalFourCycles) =
      (threeSuspensionRelativeH.hom 3 4).hom
        (((integralRelativeChains ({0}ᶜ : Set (PD04.V 3))).iCycles 3).hom originalThreeCycle) := by
  rw [map_neg,originalFourCycles_chain,originalThreeCycle_chain]
  have h := ConcreteCategory.congr_hom (threeSuspensionRelativeH_readback 3 4)
    (cubeChain 3 PD06.threeOriginal)
  change (threeSuspensionRelativeH.hom 3 4).hom originalThreeChain =
    ((integralRelativeChainSequence ({0}ᶜ : Set (PD04.V 4))).g.f 4).hom
      (((threeSuspensionH.singularChainComplexFunctorObjMap integralSingularCoefficients).hom 3 4).hom
        (cubeChain 3 PD06.threeOriginal)) at h
  rw [threeSuspensionH_cube,map_neg] at h
  exact h.symm

theorem originalThreeClass_nsmul_ne_zero (m : ℕ) (hm : 0 < m) :
    m • originalThreeClass ≠ 0 := by
  intro hz
  have h := integral_nullPrism_zero
    (integralRelativeChains ({0}ᶜ : Set (PD04.V 3)))
    (integralRelativeChains ({0}ᶜ : Set (PD04.V 4)))
    threeSuspensionRelativeH (m • originalThreeCycle) (m • (-originalFourCycles))
    (by simp only [map_nsmul,originalThree_suspension_cycle])
    (by simpa only [map_nsmul,originalThreeClass] using hz)
  have h4 : m • PD04.literalFourClass = 0 := by
    simpa only [map_nsmul,map_neg,originalFourCycles_class,smul_neg,neg_eq_zero] using h
  exact originalFourClass_nsmul_ne_zero m hm h4

/-- Nonzero in the exact original rational local homology, with the
original coefficient map. No finite-dimensionality or torsion hypothesis
is introduced. -/
theorem originalThreeClass_rational_ne_zero :
    (DG01.RationalCap.integerToRationalRelativeH ({0}ᶜ : Set (PD04.V 3)) 3).hom
      originalThreeClass ≠ 0 := by
  intro hz
  obtain ⟨m,hm,hz'⟩ := (PD04.actual_relative_integer_to_rational
    ({0}ᶜ : Set (PD04.V 3)) 3).2 originalThreeClass hz
  exact originalThreeClass_nsmul_ne_zero m hm hz'

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
