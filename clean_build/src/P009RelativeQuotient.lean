import P009RelativeNaturality
import P009Augmentation
import Mathlib.Algebra.Homology.HomologySequenceLemmas

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059

variable {Y : Type} [TopologicalSpace Y]
variable {K L : (Singular (Y:=Y)).Subcomplex}
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)

abbrev smallPair (h : K ≤ L) : SSetPair :=
  SSetPair.of (SSet.Subcomplex.homOfLE (smallLE U h))

abbrev relativeTotal (h : K ≤ L) : ChainComplex (ModuleCat ℚ) ℕ :=
  cokernel (totalInclusion U h)

def relativeTotalπ (h : K ≤ L) : actualTotalChain L U ⟶ relativeTotal U h :=
  cokernel.π (totalInclusion U h)

def relativeAugmentation (h : K ≤ L) :
    relativeTotal U h ⟶ (smallPair U h).chainComplex rationalCoeff :=
  cokernel.desc (totalInclusion U h)
    (actualTotalToSmall L U ≫ (smallPair U h).chainComplexπ rationalCoeff) (by
      rw [← Category.assoc, total_augmentation_natural, Category.assoc]
      exact (congrArg (fun t => actualTotalToSmall K U ≫ t)
        ((smallPair U h).chainComplex_condition rationalCoeff)).trans (comp_zero))

theorem relative_augmentation_desc (h : K ≤ L) :
    relativeTotalπ U h ≫ relativeAugmentation U h =
      actualTotalToSmall L U ≫ (smallPair U h).chainComplexπ rationalCoeff :=
  cokernel.π_desc _ _ _

def totalShortComplex (h : K ≤ L) : ShortComplex (ChainComplex (ModuleCat ℚ) ℕ) :=
  ShortComplex.mk (totalInclusion U h) (relativeTotalπ U h) (cokernel.condition _)

theorem totalShortExact (h : K ≤ L) : (totalShortComplex U h).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := totalInclusion_mono U h
  epi_g := coequalizer.π_epi

def augmentationShortComplexMap (h : K ≤ L) :
    totalShortComplex U h ⟶ (smallPair U h).chainComplexShortComplex rationalCoeff where
  τ₁ := actualTotalToSmall K U
  τ₂ := actualTotalToSmall L U
  τ₃ := relativeAugmentation U h
  comm₁₂ := (total_augmentation_natural U h).symm
  comm₂₃ := (relative_augmentation_desc U h).symm

variable [WellFoundedLT ι]

theorem relativeAugmentation_quasiIso (h : K ≤ L) : QuasiIso (relativeAugmentation U h) := by
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃
    (augmentationShortComplexMap U h) (totalShortExact U h)
    ((smallPair U h).shortExact_chainComplexShortComplex rationalCoeff)
    (P009Augmentation.actualTotalToSmall_quasiIso K U)
    (P009Augmentation.actualTotalToSmall_quasiIso L U)

def relativeAugmentationHomologyIso (h : K ≤ L) (q : ℕ) :
    (relativeTotal U h).homology q ≅ ((smallPair U h).chainComplex rationalCoeff).homology q := by
  letI := relativeAugmentation_quasiIso U h
  exact isoOfQuasiIsoAt (relativeAugmentation U h) q

#print axioms relativeAugmentation_quasiIso
#print axioms relativeAugmentationHomologyIso

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
